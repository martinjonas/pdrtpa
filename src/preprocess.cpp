#include "preprocess.hpp"
#include "cadical.hpp"
#include <chrono>
#include <cstdint>
#include <format>
#include <optional>
#include <random>
#include <unordered_map>
#include <vector>

// NOLINTBEGIN(cppcoreguidelines-pro-bounds-pointer-arithmetic)
// Pointer arithmetic is unavoidable when working with the C API of Aiger.

namespace
{

using clock_type = std::chrono::steady_clock;

double seconds_since( clock_type::time_point start )
{
    return std::chrono::duration< double >( clock_type::now() - start ).count();
}

// Aiger literals in CaDiCaL: variable v is v + 1, so that the constant
// (variable 0) gets a variable of its own, fixed to false.
int sat_lit( unsigned lit )
{
    const auto v = static_cast< int >( lit >> 1U ) + 1;
    return ( lit & 1U ) != 0 ? -v : v;
}

std::vector< bool > cone_of_influence( const aiger& aig );

// The gates of the cone of influence (and the constant) as clauses.
void add_gates( CaDiCaL::Solver& slv, const aiger& aig, const std::vector< bool >& cone )
{
    // Many small incremental queries: avoid the per-call work of lucky
    // phases, local search and preprocessing.
    slv.configure( "plain" );
    for ( const auto* option : { "lucky", "walk" } )
        slv.set( option, 0 );

    slv.add( -1 );
    slv.add( 0 );

    for ( auto i = 0U; i < aig.num_ands; ++i )
    {
        const auto& a = aig.ands[ i ];

        if ( !cone[ a.lhs >> 1U ] )
            continue;

        const auto g = sat_lit( a.lhs );
        const auto x = sat_lit( a.rhs0 );
        const auto y = sat_lit( a.rhs1 );

        slv.add( -g ); slv.add( x ); slv.add( 0 );
        slv.add( -g ); slv.add( y ); slv.add( 0 );
        slv.add( g ); slv.add( -x ); slv.add( -y ); slv.add( 0 );
    }
}

// The cone of influence of the property and the constraints, by variable
// (as rIC3, the passes only look at it).
std::vector< bool > cone_of_influence( const aiger& aig )
{
    auto in = std::vector< bool >( aig.maxvar + 1, false );
    auto work = std::vector< unsigned >{};
    const auto add = [ & ]( unsigned lit )
    {
        if ( const auto v = lit >> 1U; !in[ v ] )
        {
            in[ v ] = true;
            work.push_back( v );
        }
    };

    for ( auto i = 0U; i < aig.num_outputs; ++i )
        add( aig.outputs[ i ].lit );
    for ( auto i = 0U; i < aig.num_bad; ++i )
        add( aig.bad[ i ].lit );
    for ( auto i = 0U; i < aig.num_constraints; ++i )
        add( aig.constraints[ i ].lit );

    while ( !work.empty() )
    {
        const auto v = work.back();
        work.pop_back();

        if ( const auto* a = aiger_is_and( const_cast< aiger* >( &aig ), 2 * v ) )
        {
            add( a->rhs0 );
            add( a->rhs1 );
        }
        else if ( const auto* l = aiger_is_latch( const_cast< aiger* >( &aig ), 2 * v ) )
            add( l->next );
    }

    return in;
}

// Does the conjunction of the assumptions have no model (within the limit)?
// Returns nothing if the limit was reached.
std::optional< bool > unsat_under( CaDiCaL::Solver& slv, std::initializer_list< int > assumptions, int conflicts )
{
    for ( const auto a : assumptions )
        slv.assume( a );

    slv.limit( "conflicts", conflicts );
    const auto res = slv.solve();

    if ( res == CaDiCaL::UNKNOWN )
        return {};

    return res == CaDiCaL::UNSATISFIABLE;
}

// Replacement of signals by earlier ones: a map from variables to literals,
// resolved transitively.
class replacement
{
    std::vector< unsigned > _rep; // By variable: the literal it is replaced by

public:
    explicit replacement( unsigned maxvar ) : _rep( maxvar + 1 )
    {
        for ( auto v = 0U; v <= maxvar; ++v )
            _rep[ v ] = 2 * v;
    }

    [[nodiscard]] unsigned resolve( unsigned lit )
    {
        const auto v = lit >> 1U;
        auto r = _rep[ v ];

        if ( r != 2 * v )
        {
            r = resolve( r );
            _rep[ v ] = r;
        }

        return r ^ ( lit & 1U );
    }

    void replace( unsigned var, unsigned lit ) { _rep[ var ] = lit; }

    [[nodiscard]] bool replaced( unsigned var ) const { return _rep[ var ] != 2 * var; }

    // Redirect all uses in the AIG.
    void apply( aiger& aig )
    {
        for ( auto i = 0U; i < aig.num_ands; ++i )
        {
            aig.ands[ i ].rhs0 = resolve( aig.ands[ i ].rhs0 );
            aig.ands[ i ].rhs1 = resolve( aig.ands[ i ].rhs1 );
        }

        for ( auto i = 0U; i < aig.num_latches; ++i )
            aig.latches[ i ].next = resolve( aig.latches[ i ].next );
        for ( auto i = 0U; i < aig.num_outputs; ++i )
            aig.outputs[ i ].lit = resolve( aig.outputs[ i ].lit );
        for ( auto i = 0U; i < aig.num_bad; ++i )
            aig.bad[ i ].lit = resolve( aig.bad[ i ].lit );
        for ( auto i = 0U; i < aig.num_constraints; ++i )
            aig.constraints[ i ].lit = resolve( aig.constraints[ i ].lit );
    }
};

// Signatures of simulation, 64 patterns per word, by variable.
using signature = std::vector< std::uint64_t >;

std::uint64_t value_of( const std::vector< signature >& sim, unsigned lit, std::size_t word )
{
    const auto v = sim[ lit >> 1U ][ word ];
    return ( lit & 1U ) != 0 ? ~v : v;
}

// Normalized so that the first pattern is 0; returns whether it was negated.
bool normalize( signature& s )
{
    if ( s.empty() || ( s[ 0 ] & 1U ) == 0 )
        return false;

    for ( auto& w : s )
        w = ~w;

    return true;
}

struct signature_hash
{
    std::size_t operator()( const signature& s ) const
    {
        auto h = std::size_t{ 0 };

        for ( const auto w : s )
            h = h * 0x9E3779B97F4A7C15ULL ^ w;

        return h;
    }
};

// Latch correspondence (scorr), see the header.
void scorr( aiger& aig, replacement& rep, const preprocess_options& options, preprocess_stats& stats )
{
    const auto start = clock_type::now();
    const auto cone = cone_of_influence( aig );
    const auto first_latch = aig.num_inputs + 1;
    constexpr std::size_t steps = 10;
    auto rng = std::mt19937_64{ 0 };

    // Simulation from the initial states: values of the latches in the
    // initial state and after each of the steps (random inputs).
    auto sim = std::vector< signature >( aig.maxvar + 1, signature( 1 ) );
    auto trace = std::vector< signature >( aig.maxvar + 1 );

    for ( auto i = 0U; i < aig.num_latches; ++i )
    {
        const auto& l = aig.latches[ i ];
        sim[ l.lit >> 1U ][ 0 ] = l.reset == aiger_false ? 0 : l.reset == aiger_true ? ~std::uint64_t{ 0 } : rng();
    }

    for ( std::size_t step = 0;; ++step )
    {
        for ( auto i = 0U; i < aig.num_latches; ++i )
            trace[ aig.latches[ i ].lit >> 1U ].push_back( sim[ aig.latches[ i ].lit >> 1U ][ 0 ] );

        if ( step == steps )
            break;

        for ( auto i = 0U; i < aig.num_inputs; ++i )
            sim[ aig.inputs[ i ].lit >> 1U ][ 0 ] = rng();
        for ( auto i = 0U; i < aig.num_ands; ++i )
            sim[ aig.ands[ i ].lhs >> 1U ][ 0 ] = value_of( sim, aig.ands[ i ].rhs0, 0 ) & value_of( sim, aig.ands[ i ].rhs1, 0 );

        auto next = std::vector< std::uint64_t >( aig.num_latches );
        for ( auto i = 0U; i < aig.num_latches; ++i )
            next[ i ] = value_of( sim, aig.latches[ i ].next, 0 );
        for ( auto i = 0U; i < aig.num_latches; ++i )
            sim[ aig.latches[ i ].lit >> 1U ][ 0 ] = next[ i ];
    }

    // Candidate classes of latches with a constant reset, with the constant
    // false as the first member of its class.
    auto classes = std::unordered_map< signature, std::vector< unsigned >, signature_hash >{};
    classes[ signature( steps + 1, 0 ) ].push_back( aiger_false );

    auto candidates = std::vector< std::pair< unsigned, unsigned > >{}; // (latch literal, normalized literal)

    for ( auto i = 0U; i < aig.num_latches; ++i )
    {
        const auto& l = aig.latches[ i ];

        if ( !aiger_is_constant( l.reset ) || !cone[ l.lit >> 1U ] )
            continue;

        auto s = trace[ l.lit >> 1U ];
        const auto lit = l.lit ^ ( normalize( s ) ? 1U : 0U );
        candidates.emplace_back( l.lit, lit );
        classes[ s ].push_back( lit );
    }

    for ( auto i = 0U; i < aig.num_latches; ++i )
        stats.latches += cone[ aig.latches[ i ].lit >> 1U ] ? 1 : 0;

    // Induction checks: x = y now, x' != y' next.
    auto slv = CaDiCaL::Solver{};
    add_gates( slv, aig, cone );

    for ( auto i = 0U; i < aig.num_constraints; ++i )
    {
        slv.add( sat_lit( aig.constraints[ i ].lit ) );
        slv.add( 0 );
    }

    auto next_of = std::unordered_map< unsigned, unsigned >{};
    for ( auto i = 0U; i < aig.num_latches; ++i )
        next_of[ aig.latches[ i ].lit >> 1U ] = aig.latches[ i ].next;

    const auto reset_of = [ & ]( unsigned var ) { return aig.latches[ var - first_latch ].reset; };

    // Cheap refutation before SAT: one step from random states (64 lanes)
    // with x set equal to y; a lane where the constraints hold and x' != y'
    // shows that the pair is not inductive.
    auto base = std::vector< std::uint64_t >( aig.maxvar + 1, 0 );
    for ( auto i = 0U; i < aig.num_inputs; ++i )
        base[ aig.inputs[ i ].lit >> 1U ] = rng();
    for ( auto i = 0U; i < aig.num_latches; ++i )
        base[ aig.latches[ i ].lit >> 1U ] = rng();

    auto cone_ands = std::vector< unsigned >{};
    for ( auto i = 0U; i < aig.num_ands; ++i )
        if ( cone[ aig.ands[ i ].lhs >> 1U ] )
            cone_ands.push_back( i );

    auto val = base;
    const auto lit_val = [ & ]( unsigned lit ) { return ( lit & 1U ) != 0 ? ~val[ lit >> 1U ] : val[ lit >> 1U ]; };
    const auto refuted_by_simulation = [ & ]( unsigned x, unsigned y, unsigned xn, unsigned yn )
    {
        val[ x >> 1U ] = base[ x >> 1U ];
        val[ x >> 1U ] = ( y <= 1 ? ( y == 1 ? ~std::uint64_t{ 0 } : 0 ) : lit_val( y ) ) ^ ( ( x & 1U ) != 0 ? ~std::uint64_t{ 0 } : 0 );

        for ( const auto i : cone_ands )
            val[ aig.ands[ i ].lhs >> 1U ] = lit_val( aig.ands[ i ].rhs0 ) & lit_val( aig.ands[ i ].rhs1 );

        auto lanes = ~std::uint64_t{ 0 };
        for ( auto i = 0U; i < aig.num_constraints; ++i )
            lanes &= lit_val( aig.constraints[ i ].lit );

        const auto differ = ( lit_val( xn ) ^ lit_val( yn ) ) & lanes;
        val[ x >> 1U ] = base[ x >> 1U ];
        return differ != 0;
    };

    for ( const auto& [ latch, x ] : candidates )
    {
        if ( seconds_since( start ) > options.scorr_time_limit )
            break;

        auto s = trace[ latch >> 1U ];
        normalize( s );
        auto& members = classes[ s ];
        const auto limit = std::max< std::size_t >( 1, 10000 / members.size() );

        for ( std::size_t k = 0; k < members.size() && k <= limit; ++k )
        {
            const auto y = members[ k ];

            if ( ( y >> 1U ) >= ( x >> 1U ) )
                break;

            // Initial states: the resets agree (both are constant).
            const auto reset_x = reset_of( x >> 1U ) ^ ( x & 1U );
            const auto reset_y = y <= 1 ? y : reset_of( y >> 1U ) ^ ( y & 1U );

            if ( reset_x != reset_y )
                continue;

            // One step: under x = y, x' and y' cannot differ. Four queries
            // by assumptions only: both values of x = y, both of x' != y'.
            const auto xn = next_of.at( x >> 1U ) ^ ( x & 1U );
            const auto yn = y <= 1 ? y : next_of.at( y >> 1U ) ^ ( y & 1U );
            if ( refuted_by_simulation( x, y, xn, yn ) )
            {
                ++stats.scorr_simulated;
                continue;
            }

            const auto lx = sat_lit( x ), ly = sat_lit( y ), lxn = sat_lit( xn ), lyn = sat_lit( yn );
            auto res = std::optional< bool >{ true };

            for ( const auto now : { 1, -1 } )
            {
                for ( const auto next : { 1, -1 } )
                {
                    ++stats.scorr_checks;
                    const auto r = unsat_under( slv, { now * lx, now * ly, next * lxn, -next * lyn },
                                                options.scorr_conflicts );

                    if ( r != true )
                    {
                        ( r.has_value() ? stats.scorr_sat : stats.scorr_unknown )++;
                        res = r;
                        break;
                    }
                }

                if ( res != true )
                    break;
            }

            if ( res == true )
            {
                rep.replace( x >> 1U, y ^ ( x & 1U ) );
                ++stats.latches_merged;
                std::erase( members, x );
                break;
            }
        }
    }

    stats.scorr_seconds = seconds_since( start );
}

// Functional reduction of gates (frts), see the header.
void frts( aiger& aig, replacement& rep, const preprocess_options& options, preprocess_stats& stats )
{
    const auto start = clock_type::now();
    const auto cone = cone_of_influence( aig );
    constexpr std::size_t words = 16; // 1024 patterns
    auto rng = std::mt19937_64{ 0 };

    auto sim = std::vector< signature >( aig.maxvar + 1, signature( words, 0 ) );

    for ( auto i = 0U; i < aig.num_inputs; ++i )
        for ( auto& w : sim[ aig.inputs[ i ].lit >> 1U ] )
            w = rng();
    for ( auto i = 0U; i < aig.num_latches; ++i )
        for ( auto& w : sim[ aig.latches[ i ].lit >> 1U ] )
            w = rng();
    for ( auto i = 0U; i < aig.num_ands; ++i )
        for ( std::size_t k = 0; k < words; ++k )
            sim[ aig.ands[ i ].lhs >> 1U ][ k ] = value_of( sim, aig.ands[ i ].rhs0, k ) & value_of( sim, aig.ands[ i ].rhs1, k );

    // The first signal (in order) of every class of signatures.
    auto first = std::unordered_map< signature, unsigned, signature_hash >{};
    const auto add_leaf = [ & ]( unsigned lit )
    {
        auto s = sim[ lit >> 1U ];
        const auto l = lit ^ ( normalize( s ) ? 1U : 0U );
        first.emplace( std::move( s ), l );
    };

    add_leaf( aiger_false );
    for ( auto i = 0U; i < aig.num_inputs; ++i )
        add_leaf( aig.inputs[ i ].lit );
    for ( auto i = 0U; i < aig.num_latches; ++i )
        add_leaf( aig.latches[ i ].lit );

    auto slv = CaDiCaL::Solver{};
    add_gates( slv, aig, cone );

    for ( auto i = 0U; i < aig.num_ands; ++i )
    {
        if ( seconds_since( start ) > options.frts_time_limit )
            break;

        const auto g = aig.ands[ i ].lhs;

        if ( !cone[ g >> 1U ] )
            continue;

        ++stats.gates;
        auto s = sim[ g >> 1U ];
        const auto gl = g ^ ( normalize( s ) ? 1U : 0U );
        const auto [ it, inserted ] = first.emplace( std::move( s ), gl );

        if ( inserted )
            continue;

        // Same signature as m: equivalent unless g and m can differ.
        const auto m = rep.resolve( it->second );
        const auto a = unsat_under( slv, { sat_lit( gl ), -sat_lit( m ) }, options.frts_conflicts );

        if ( a != true )
            continue;

        const auto b = unsat_under( slv, { -sat_lit( gl ), sat_lit( m ) }, options.frts_conflicts );

        if ( b != true )
            continue;

        rep.replace( g >> 1U, m ^ ( gl & 1U ) );
        ++stats.gates_merged;

        // The equivalence helps later checks.
        slv.add( -sat_lit( gl ) ); slv.add( sat_lit( m ) ); slv.add( 0 );
        slv.add( sat_lit( gl ) ); slv.add( -sat_lit( m ) ); slv.add( 0 );
    }

    stats.frts_seconds = seconds_since( start );
}

}

std::string preprocess_stats::to_string() const
{
    return std::format( "scorr: {} of {} latches merged in {:.2f}s ({} pairs refuted by simulation, {} SAT checks, {} refuted, {} unknown), frts: {} of {} gates merged in {:.2f}s",
                        latches_merged, latches, scorr_seconds, scorr_simulated, scorr_checks, scorr_sat, scorr_unknown, gates_merged, gates, frts_seconds );
}

preprocess_stats preprocess( aiger& aig, const preprocess_options& options )
{
    if ( aiger_is_reencoded( &aig ) == 0 )
        aiger_reencode( &aig );

    auto stats = preprocess_stats{};
    auto rep = replacement{ aig.maxvar };

    // As rIC3: signal correspondence of latches first, then functional
    // reduction of the gates of the result.
    if ( options.scorr )
    {
        scorr( aig, rep, options, stats );
        rep.apply( aig );
    }

    if ( options.frts )
    {
        frts( aig, rep, options, stats );
        rep.apply( aig );
    }

    return stats;
}

// NOLINTEND(cppcoreguidelines-pro-bounds-pointer-arithmetic)
