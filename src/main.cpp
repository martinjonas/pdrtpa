#include <cstdlib>
#include "aiger.hpp"
#include "logic.hpp"
#include "transition_system.hpp"
#include "logger.hpp"
#include "aiger_builder.hpp"
#include "verifier.hpp"
#include "simplifier.hpp"
#include "preprocess.hpp"
#include <print>
#include <string>
#include <optional>
#include <memory>
#include <concepts>
#include <random>
#include <charconv>

namespace
{

constexpr const char* help_content =
    "Usage: pdrtpa [-v | --verbose] [-d | --debug] [-s<seed>] [--no-lift] [--no-cache] [--no-slice]\n"
    "              [--slice-min=<clauses>] [--signals] [--diff-signals] [--bit-pairs] [--lazy-pairs[=<n>]]\n"
    "              [--families] [--bmc=<levels>] [--init-steps=<steps>] [--rel-ind] [--root-slack]\n"
    "              [--partial-target] [--preprocess] [--debug-families] <input.aig>";

std::string format_witness( const transition_system& sys, const verifier::result_t& counterexample,
                            const std::vector< literal >& initial_state )
{
    auto row = []< typename T >( const std::vector< T >& literals )
    {
        auto res = std::string{};

        for ( const auto lit : literals )
        {
            if constexpr ( std::same_as< T, literal > )
                res += lit.positive() ? '1' : '0';
            else
                res += lit ? '1' : '0';
        }

        res += "\n";

        return res;
    };

    if ( !counterexample.has_value() )
        return "0\nb0\n.\n";

    auto witness = std::string( "1\nb0\n" );

    // The initial state has a value for every latch: its reset value, or the
    // value chosen in the counterexample for uninitialized latches (0 if the
    // latch was removed from the system and its value thus does not matter).
    auto initial = std::vector< bool >{};

    for ( std::size_t i = 0; i < sys.latch_resets().size(); ++i )
    {
        if ( sys.latch_resets()[ i ].has_value() )
        {
            initial.push_back( *sys.latch_resets()[ i ] );
            continue;
        }

        auto value = false;

        if ( const auto var = sys.latch_vars()[ i ]; var.has_value() )
            for ( const auto lit : initial_state )
                if ( lit.var() == *var )
                    value = lit.positive();

        initial.push_back( value );
    }

    witness += row( sys.latch_resets().empty() ? sys.initial_cube() : initial );

    for ( const auto& in : *counterexample )
        witness += row( in );

    witness += ".\n";

    return witness;
}

unsigned int get_seed( const std::optional< std::string >& seed_string )
{
    if ( seed_string.has_value() )
    {
        auto view = std::string_view{ *seed_string };
        constexpr auto prefix = std::string_view{ "-s" };

        assert( view.starts_with( prefix ) );
        view.remove_prefix( prefix.size() );

        const auto last = view.data() + view.size(); // NOLINT: Pointer arithmetic needed by the API.
        unsigned int result = 0;

        // NOLINTNEXTLINE: We do not care about null termination here at all.
        const auto [ ptr, ec ] = std::from_chars( view.data(), last, result );

        if ( ec == std::errc{} && ptr == last ) // NOLINT: errc can be value-initialized.
            return result;
    }

    return std::random_device{}();
}

}

int main( int argc, char** argv ) // NOLINT: Don't care about bad_alloc's here.
{
    auto verbosity = verbosity_level::silent;
    auto input_path = std::optional< std::string >{};
    auto seed_string = std::optional< std::string >{};
    auto options = verifier_options{};
    auto preprocessing = false;
    auto preprocess_opts = preprocess_options{};

    for ( int i = 1; i < argc; ++i )
    {
        const auto arg = std::string{ argv[i] }; // NOLINT: Unavoidable

        if ( arg.starts_with( '-' ) )
        {
            if ( arg == "-v" || arg == "--verbose" )
            {
                verbosity = verbosity_level::loud;
            }
            else if ( arg == "-d" || arg == "--debug" )
            {
                verbosity = verbosity_level::debug;
            }
            else if ( arg == "--no-lift" )
            {
                options.lift_middle_points = false;
            }
            else if ( arg == "--no-cache" )
            {
                options.cache = false;
            }
            else if ( arg == "--signals" )
            {
                options.signals = true;
            }
            else if ( arg == "--lazy-pairs" )
            {
                options.lazy_pairs = true;
            }
            else if ( arg.starts_with( "--lazy-pairs=" ) )
            {
                options.lazy_pairs = true;
                options.lazy_pairs_threshold = std::stoi( arg.substr( 13 ) );
            }
            else if ( arg == "--bit-pairs" )
            {
                options.signals = true;
                options.bit_pairs = true;
            }
            else if ( arg == "--diff-signals" )
            {
                options.signals = true;
                options.difference_signals = true;
            }
            else if ( arg == "--families" )
            {
                options.signals = true;
                options.difference_signals = true;
                options.families = true;
            }
            else if ( arg == "--no-slice" )
            {
                options.slice = false;
            }
            else if ( arg == "--debug-families" )
            {
                options.debug_families = true;
            }
            else if ( arg == "--root-slack" )
            {
                options.root_slack = true;
            }
            else if ( arg == "--rel-ind" )
            {
                options.relative_induction = true;
            }
            else if ( arg == "--preprocess" || arg.starts_with( "--preprocess=" ) )
            {
                preprocessing = true;
                // --preprocess=scorr or --preprocess=frts: only that pass.
                if ( arg == "--preprocess=scorr" )
                    preprocess_opts.frts = false;
                if ( arg == "--preprocess=frts" )
                    preprocess_opts.scorr = false;
            }
            else if ( arg == "--partial-target" )
            {
                options.partial_target = true;
            }
            else if ( arg.starts_with( "--init-steps=" ) )
            {
                options.init_steps = std::stoi( arg.substr( 13 ) );
            }
            else if ( arg.starts_with( "--bmc=" ) )
            {
                options.bmc_levels = std::stoi( arg.substr( 6 ) );
            }
            else if ( arg.starts_with( "--slice-min=" ) )
            {
                options.slice_min_clauses = std::stoul( arg.substr( 12 ) );
            }
            else if ( arg.starts_with( "-s" ) )
            {
                seed_string = arg;
            }
            else if ( arg == "-h" || arg == "--help" )
            {
                std::println( help_content );
                return 0;
            }
            else
            {
                std::println( "Error: unsupported option: {}", arg );
                std::println( help_content );
                return 1;
            }
        }
        else
        {
            input_path = arg;
        }
    }

    if ( !input_path )
    {
        std::println( "Error: no input file specified" );
        std::println( help_content );
        return 1;
    }

    logger::set_verbosity( verbosity );

    const auto seed = get_seed( seed_string );

    logger::log_line_loud( "Randomness seed: {}", seed );
    logger::log_loud( "Loading aig from file... " );

    auto aig = make_aiger();
    const char* msg = aiger_open_and_read_from_file( aig.get(), input_path->c_str() );

    if ( msg != nullptr )
    {
        std::println( "\nError: {}", msg );
        return 1;
    }

    logger::log_line_loud( "OK" );

    if ( preprocessing )
    {
        logger::log_loud( "Preprocessing (scorr, frts)... " );
        const auto stats = preprocess( *aig, preprocess_opts );
        logger::log_line_loud( "OK ({})", stats.to_string() );
    }

    logger::log_loud( "Building the transition system... " );

    auto store = variable_store{};
    auto system = builder::build_from_aiger( store, *aig );

    if ( !system.has_value() )
    {
        std::println( "\nError: {}", system.error() );
        return 1;
    }

    logger::log_line_loud( "OK" );
    logger::log_line_debug( "\tAiger latches:   {}", aig->num_latches );
    logger::log_line_debug( "\tState variables: {}", system->state_vars().size() );

    logger::log_loud( "Simplifying... " );

    auto simplified_system = simplify( *system );

    logger::log_line_loud( "OK" );
    logger::log_line_loud( "Running..." );
    logger::log_debug( "\n" );

    options.structured_trans = &system->trans();

    auto engine = verifier{ store, simplified_system, seed, options };
    const auto result = engine.run();

    engine.log_stats();

    logger::log_debug( "\n" );
    logger::log_line_loud( "Finished" );
    logger::log_line_loud( "Printing the witness to stdout...\n" );

    if ( std::getenv( "PDRTPA_CHECK_INVARIANT" ) != nullptr )
    {
        logger::log_line_loud( "Invariant check: {} failing clauses", engine.check_invariant() );

        if ( !result.has_value() )
            ( void ) engine.check_certificate();
    }

    std::print( "{}", format_witness( *system, result, engine.counterexample_initial_state() ) );

    return 0;
}
