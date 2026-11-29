#include "verifier.hpp"
#include <numeric>
#include <unordered_set>
#include <cstdio>
#include <cstdlib>
#include "logger.hpp"
#include <functional>
#include <queue>
#include <algorithm>

namespace
{

void sort_literals( std::span< literal > c )
{
    std::ranges::sort( c, cube_literal_lt );
}

// Simple = no repeating variables
[[maybe_unused]] bool is_sorted_and_simple( std::span< const literal > c )
{
    if ( !std::ranges::is_sorted( c, cube_literal_lt ) )
        return false;

    if ( c.empty() )
        return true;

    for ( auto i = 0uz; i < c.size() - 1; ++i )
    {
        if ( c[ i ].var() == c[ i + 1 ].var() )
            return false;
    }

    return true;
}

std::optional< literal > find_conflict_sorted( std::span< const literal > c, std::span< const literal > d )
{
    assert( is_sorted_and_simple( c ) );
    assert( is_sorted_and_simple( d ) );

    auto i = 0uz;
    auto j = 0uz;

    while ( i < c.size() && j < d.size() )
    {
        const auto x = c[ i ];
        const auto y = d[ j ];

        if ( x == !y )
            return x;

        if ( cube_literal_lt( x, !y ) )
            ++i;
        else // cube_literal_lt( !y, x ) holds
            ++j;
    }

    return {};
}

bool intersects_sorted( std::span< const literal > c, std::span< const literal > d )
{
    return !find_conflict_sorted( c, d ).has_value();
}

cube union_sorted( std::span< const literal > a, std::span< const literal > b )
{
    assert( std::ranges::is_sorted( a, cube_literal_lt ) );
    assert( std::ranges::is_sorted( b, cube_literal_lt ) );
    assert( a.empty() || b.empty() || cube_literal_lt( a.back(), b.front() ) );

    auto lits = std::vector( a.begin(), a.end() );
    lits.append_range( b );

    return cube{ std::move( lits ), is_sorted };
}

void insert_sorted( std::vector< literal >& lits, literal lit )
{
    assert( std::ranges::is_sorted( lits, cube_literal_lt ) );

    const auto it = std::ranges::lower_bound( lits, lit, cube_literal_lt );

    if ( it != lits.end() && *it == lit )
        return;

    lits.insert( it, lit );
}

}

auto verifier::run() -> result_t
{
    initialize();
    return check();
}

void verifier::initialize()
{
    push_frame();

    const auto next_state_error = _system->error().map( [ & ]( literal lit )
    {
        const auto [ type, pos ] = _system->get_var_info( lit.var() );

        if ( type == var_type::state )
            return prime( lit );
        else
            return lit;
    } );

    if ( _options.init_steps == 0 )
        _error_solver.assert_formula( _system->init() );
    else
    {
        // I( X_0 ) /\ T( X_0, X_1 ) /\ ... /\ T( X_{r-1}, X )
        const auto n_state = static_cast< int >( _system->state_vars().size() );
        _prefix_states.push_back( _store->make_range( n_state ) );

        _error_solver.assert_formula( _system->init().map( [ & ]( literal lit )
        {
            return lit.substitute( _prefix_states.front().nth( _system->state_vars().offset( lit.var() ) ) );
        } ) );

        for ( int i = 0; i < _options.init_steps; ++i )
        {
            const auto from = _prefix_states.back();
            const auto to = i + 1 == _options.init_steps ? _system->state_vars() : _store->make_range( n_state );
            const auto in = _store->make_range( static_cast< int >( _system->input_vars().size() ) );
            const auto aux = _store->make_range( static_cast< int >( _system->aux_vars().size() ) );

            _error_solver.assert_formula( _system->trans().map( [ & ]( literal lit )
            {
                const auto [ type, pos ] = _system->get_var_info( lit.var() );

                switch ( type )
                {
                    case var_type::state: return lit.substitute( from.nth( pos ) );
                    case var_type::next_state: return lit.substitute( to.nth( pos ) );
                    case var_type::input: return lit.substitute( in.nth( pos ) );
                    case var_type::auxiliary: return lit.substitute( aux.nth( pos ) );
                }

                return lit;
            } ) );

            _prefix_states.push_back( to );
            _prefix_inputs.push_back( in );
        }
    }

    _error_solver.assert_formula( next_state_error );

    for ( const auto lit : _system->error().literals() )
        if ( lit != literal::separator && _system->state_vars().contains( lit.var() ) )
            _error_support.insert( lit.var().id() );

    // A word is kept whole in the cone if any of its bits is in it. The
    // relational signals compare words of the two ends of an obligation by
    // subtraction, and an unknown low bit (e.g. the least significant bit
    // of x for the property x >= 758) leaves the borrow, and thus every
    // difference bit above it, undetermined.
    for ( const auto& w : _system->words() )
        if ( !_options.partial_target && std::ranges::any_of( w.bits, [ & ]( variable v ){ return _error_support.contains( v.id() ); } ) )
            for ( const auto v : w.bits )
                _error_support.insert( v.id() );

    logger::log_line_loud( "Error cone: {} of {} state variables", _error_support.size(), _system->state_vars().size() );

    _one_step_solver.assert_formula( _system->trans() );

    _two_steps_solver.assert_formula( _left_trans );
    _two_steps_solver.assert_formula( _right_trans );

    _answering[ 0 ] = &_one_step_solver;
    _answering[ 1 ] = &_two_steps_solver;

    auto signal_defs = cnf_formula{}; // Of the pair ( X, X' )

    auto words = _system->words();

    if ( _options.signals && _options.bit_signals )
    {
        auto in_word = std::unordered_set< int >{};

        for ( const auto& w : words )
            for ( const auto bit : w.bits )
                in_word.insert( bit.id() );

        for ( const auto var : _system->state_vars() )
            if ( !in_word.contains( var.id() ) )
                words.push_back( word{ std::format( "v{}", var.id() ), { var } } );
    }

    if ( _options.signals && ( !words.empty() || ( _options.bit_pairs && !_system->bit_pairs().empty() ) ) )
    {
        _signals = _options.filter_pairs ? filtered_signals( words )
                                         : relational_signals{ words, _options.difference_signals,
                                               _options.bit_pairs ? _system->bit_pairs() : std::vector< bit_pair >{} };
        _sig_xx = _store->make_range( _signals.size() );
        _sig_xm = _store->make_range( _signals.size() );
        _sig_mx = _store->make_range( _signals.size() );

        const auto same = []( variable v ){ return v; };
        const auto next = [ this ]( variable v ){ return _system->next_state_vars().nth( _system->state_vars().offset( v ) ); };
        const auto middle = [ this ]( variable v ){ return _middle_state_vars.nth( _system->state_vars().offset( v ) ); };

        if ( _options.lazy_pairs )
            setup_pair_groups();

        const auto active = [ this ]( int k ){ return signal_active( k ); };
        signal_defs = _signals.define( _sig_xx, same, next, active );

        auto word_bits = std::unordered_set< int >{};

        for ( const auto& w : _signals.words() )
        {
            for ( const auto bit : w.bits )
                word_bits.insert( bit.id() );

            if ( w.bits.size() > 1 )
                logger::log_line_loud( "Word {}: variables {} (msb) .. {} (lsb)", w.name, w.bits.front().id(), w.bits.back().id() );
        }

        logger::log_line_loud( "{} pairs of state variables not disproved by simulation ({} of state variables)",
            _signals.bit_pairs().size(), _system->state_vars().size() );
        logger::log_line_loud( "{} words, {} of them single bits", _signals.words().size(),
            std::ranges::count_if( _signals.words(), []( const word& w ){ return w.bits.size() == 1; } ) );

        for ( const auto var : _system->state_vars() )
            if ( !word_bits.contains( var.id() ) )
                logger::log_line_loud( "Other state variable {}", var.id() );

        for ( const auto& t : _signals.thresholds() )
            logger::log_line_loud( "Threshold {} >= {}", _signals.words()[ t.word ].name, t.value );

        for ( int w = 0; w < static_cast< int >( _signals.words().size() ); ++w )
            for ( int i = 0; i < static_cast< int >( _signals.words()[ w ].bits.size() ); ++i )
                _bit_position.emplace( _signals.words()[ w ].bits[ i ].id(), std::pair{ w, i } );

        _error_solver.assert_formula( signal_defs );
        _one_step_solver.assert_formula( signal_defs );
        _two_steps_solver.assert_formula( signal_defs );
        _consecution_solver.assert_formula( signal_defs );
        _consecution_solver.assert_formula( _signals.define( _sig_xm, same, middle, active ) );
        _consecution_solver.assert_formula( _signals.define( _sig_mx, middle, next, active ) );
    }

    const auto trans_clauses = static_cast< std::size_t >(
        std::ranges::count( _system->trans().literals(), literal::separator ) );

    if ( _options.ternary_lift && _system->get_circuit() && !_system->get_circuit()->empty() )
    {
        const auto& c = *_system->get_circuit();
        auto max_id = 0;

        for ( const auto& g : c.gates )
            max_id = std::max( max_id, g.out.id() );
        for ( const auto var : _system->state_vars() )
            max_id = std::max( max_id, var.id() );
        for ( const auto var : _system->input_vars() )
            max_id = std::max( max_id, var.id() );

        _sim_values.assign( static_cast< std::size_t >( max_id ) + 1, 2 );

        for ( int i = 0; i < static_cast< int >( c.gates.size() ); ++i )
            _gate_of.emplace( c.gates[ static_cast< std::size_t >( i ) ].out.id(), i );
    }
    else
        _options.ternary_lift = false;

    if ( _options.relative_induction )
    {
        _ind_solver.assert_formula( _system->trans() );
        _init_solver.assert_formula( _system->init() );
    }

    // Lemmas of the invariant become constraints of the slices (see
    // add_invariant).
    if ( _options.slice && _options.structured_trans != nullptr &&
         trans_clauses >= _options.slice_min_clauses )
    {
        constexpr std::size_t max_cached = 4096;
        // Signals of ( X, X' ) are defined in terms of X and X', and among
        // themselves in the order of their indices.
        constexpr int top = 1 << 30;
        constexpr int middle = 1 << 29;

        // Gates are numbered so that their inputs come first (the Aiger
        // builder follows the order of the reencoded Aiger file).
        const auto& trans = *_options.structured_trans;

        auto edge = trans;
        edge.append( signal_defs );

        _edge_slicer = std::make_unique< cone_slicer >( edge, [ this ]( variable v )
        {
            if ( _sig_xx.contains( v ) )
                return top + 1 + _sig_xx.offset( v );

            switch ( _system->get_var_info( v ).first )
            {
                case var_type::auxiliary: return v.id();
                case var_type::next_state: return top;
                default: return 0;
            }
        }, _options.slice_max_ratio, max_cached );

        // In T( X, Y1, X° ) /\ T( X°, Y2, X' ), the gates of the left copy
        // are below X°, which is below the gates of the right copy.
        auto two_steps = trans.map( [ & ]( literal l ){ return make_left_trans( l ); } );
        two_steps.append( trans.map( [ & ]( literal l ){ return make_right_trans( l ); } ) );
        two_steps.append( signal_defs );

        _two_step_slicer = std::make_unique< cone_slicer >( std::move( two_steps ), [ this ]( variable v )
        {
            if ( _sig_xx.contains( v ) )
                return top + 1 + _sig_xx.offset( v );
            if ( _middle_state_vars.contains( v ) )
                return middle;
            if ( _right_aux_vars.contains( v ) )
                return middle + 1 + _right_aux_vars.offset( v );
            if ( _right_input_vars.contains( v ) )
                return 0;

            switch ( _system->get_var_info( v ).first )
            {
                case var_type::auxiliary: return v.id();
                case var_type::next_state: return top;
                default: return 0;
            }
        }, _options.slice_max_ratio, max_cached );
    }
}

auto verifier::check() -> result_t
{
    if ( auto res = check_trivial_cases(); res.has_value() )
        return res;

    logger::log_line_debug( "Beginning main loop" );

    push_frame();
    seed_families( depth() );

    while ( true )
    {
        if ( const auto cex = get_error_cex(); cex.has_value() )
        {
            if ( solve_obligation( { *cex, depth() } ) )
                return build_counterexample( *cex );
        }
        else
        {
            // The error is unreachable with the frame of the error query.
            _checked_level = std::max( _checked_level, _options.root_slack ? depth() - 1 : depth() );
            push_frame();

            if ( propagate() )
                return {};

            seed_families( depth() );
        }

        _cexes.clear();
    }
}

// Check that there are no counterexamples of size 0, resp. 1
auto verifier::check_trivial_cases() -> result_t
{
    if ( _options.init_steps > 0 )
    {
        // Counterexamples of at most init_steps + 1 steps, by unrolling.
        const auto n_state = static_cast< int >( _system->state_vars().size() );
        const auto n_input = static_cast< int >( _system->input_vars().size() );
        auto slv = solver{};
        auto states = std::vector< variable_range >{ _store->make_range( n_state ) };
        auto inputs = std::vector< variable_range >{};

        const auto copy = [ & ]( const cnf_formula& f, variable_range from, variable_range to, variable_range in )
        {
            const auto aux = _store->make_range( static_cast< int >( _system->aux_vars().size() ) );

            return f.map( [ & ]( literal lit )
            {
                const auto [ type, pos ] = _system->get_var_info( lit.var() );

                switch ( type )
                {
                    case var_type::state: return lit.substitute( from.nth( pos ) );
                    case var_type::next_state: return lit.substitute( to.nth( pos ) );
                    case var_type::input: return lit.substitute( in.nth( pos ) );
                    case var_type::auxiliary: return lit.substitute( aux.nth( pos ) );
                }

                return lit;
            } );
        };

        slv.assert_formula( copy( _system->init(), states[ 0 ], states[ 0 ], states[ 0 ] ) );

        for ( int length = 0; length <= _options.init_steps + 1; ++length )
        {
            const auto error_inputs = _store->make_range( n_input );
            const auto act = _store->make();
            slv.assert_formula( copy( _system->error(), states.back(), states.back(), error_inputs ).activate( act ) );

            if ( slv.query().assume( literal{ act } ).is_sat() )
            {
                auto rows = std::vector< std::vector< literal > >{};

                for ( const auto in : inputs )
                    rows.push_back( shift_literals( in, _system->input_vars(), slv.get_model( in ) ) );

                rows.push_back( shift_literals( error_inputs, _system->input_vars(), slv.get_model( error_inputs ) ) );
                _cex_initial_state = shift_literals( states[ 0 ], _system->state_vars(), slv.get_model( states[ 0 ] ) );

                return rows;
            }

            slv.assert_formula( cnf_formula::clause( std::vector{ !literal{ act } } ) );

            const auto next = _store->make_range( n_state );
            const auto in = _store->make_range( n_input );
            slv.assert_formula( copy( _system->trans(), states.back(), next, in ) );
            states.push_back( next );
            inputs.push_back( in );
        }

        return {};
    }

    logger::log_line_debug("Checking I(X) ∧ E(X, Y)");

    {
        auto slv = solver{};

        slv.assert_formula( _system->init() );
        slv.assert_formula( _system->error() );

        if ( slv.query().is_sat() )
        {
            _cex_initial_state = slv.get_model( _system->state_vars() );
            return std::vector< std::vector< literal > >{ slv.get_model( _system->input_vars() ) };
        }
    }

    logger::log_line_debug("Checking I(X) ∧ T(X, Y₁, X') ∧ E(X', Y₂)");

    {
        // E(X', Y2)
        const auto shifted_error = _system->error().map( [ & ]( literal lit )
        {
            const auto [ type, pos ] = _system->get_var_info( lit.var() );

            switch ( type )
            {
                case var_type::state:
                    return prime( lit );
                case var_type::input:
                    return lit.substitute( _right_input_vars.nth( pos ) );
                default:
                    return lit;
            }
        } );

        auto slv = solver{};

        slv.assert_formula( _system->init() );
        slv.assert_formula( _system->trans() );
        slv.assert_formula( shifted_error );

        if ( slv.query().is_sat() )
        {
            auto get_inputs = [ & ]( variable_range original_range )
            {
                return shift_literals( original_range, _system->input_vars(),
                    slv.get_model( original_range ) );
            };

            auto left_inputs = get_inputs( _left_input_vars );
            auto right_inputs = get_inputs( _right_input_vars );

            assert( is_input_cube( left_inputs ) );
            assert( is_input_cube( right_inputs ) );

            _cex_initial_state = slv.get_model( _system->state_vars() );

            return std::vector
            {
                std::move( left_inputs ),
                std::move( right_inputs )
            };
        }
    }

    return {};
}

// Make a new proof obligation representing a model of
// I(X) /\ TF[i](X, X') /\ E(X', Y), where i >= 1
std::optional< cex_handle > verifier::get_error_cex()
{
    assert( depth() >= 1 );

    if ( _error_solver.query()
        .assume( activators_from( _options.root_slack ? depth() - 1 : depth() ) )
        .is_sat() )
    {
        if ( _options.init_steps > 0 )
        {
            _prefix_initial = shift_literals( _prefix_states.front(), _system->state_vars(),
                                              _error_solver.get_model( _prefix_states.front() ) );
            _prefix_rows.clear();

            for ( const auto in : _prefix_inputs )
                _prefix_rows.push_back( shift_literals( in, _system->input_vars(), _error_solver.get_model( in ) ) );
        }

        if ( _options.debug_families )
        {
            auto line = std::string{};

            for ( const auto var : _system->state_vars() )
                if ( !_bit_position.contains( var.id() ) )
                    line += std::format( "{}={}/{} ", var.id(), _error_solver.is_true_in_model( var ) ? 1 : 0,
                        _error_solver.is_true_in_model( _system->next_state_vars().nth( _system->state_vars().offset( var ) ) ) ? 1 : 0 );

            for ( const auto& w : _signals.words() )
            {
                auto a = std::uint64_t{ 0 };
                auto b = std::uint64_t{ 0 };

                for ( const auto bit : w.bits )
                {
                    a = 2 * a + ( _error_solver.is_true_in_model( bit ) ? 1 : 0 );
                    b = 2 * b + ( _error_solver.is_true_in_model( _system->next_state_vars().nth( _system->state_vars().offset( bit ) ) ) ? 1 : 0 );
                }

                line += std::format( "{}={}/{} ", w.name, a, b );
            }

            logger::log_line_debug( "root {}: {}", depth(), line );
        }

        // The target is any state that agrees with the model on the cone of
        // the error formula: with the same inputs, all of them are errors.
        auto target = unprime( _error_solver.get_model( _system->next_state_vars() ) );
        std::erase_if( target, [ & ]( literal lit ){ return !_error_support.contains( lit.var().id() ); } );

        return _cexes.make( cube{ _error_solver.get_model( _system->state_vars() ), is_sorted },
                            cube{ std::move( target ), is_sorted },
                            cube{ _error_solver.get_model( _system->input_vars() ), is_sorted } );
    }

    return {};
}

// Returns true if a counterexample is found, i.e. if there is a path of length
// at most 2^level from the concrete state s of the obligation to some state in
// its target cube t. In that case, the entry of the obligation records the
// concrete state reached in t together with the path. Main loop then knows
// that the counterexample is rooted in starting_po.
bool verifier::solve_obligation( const proof_obligation& po )
{
    if ( _options.cache && lookup_reachability( po ) )
        return true;

    if ( !solve_obligation_impl( po ) )
        return false;

    if ( _options.cache )
        record_reachability( po );

    return true;
}

// Try to answer the obligation (s, t, level) by a cached fact "s reaches r in
// <= 2^k steps" with r in t and k <= level.
bool verifier::lookup_reachability( const proof_obligation& po )
{
    const auto it = _reach_cache.find( get_s( po ).literals() );

    if ( it == _reach_cache.end() )
        return _options.ternary_lift && lookup_lifted_fact( po );

    const auto& t = get_t( po );
    const auto found = std::ranges::find_if( it->second, [ & ]( const reach_fact& fact )
    {
        return fact.level <= po.level() && t.subsumes( fact.reached );
    } );

    if ( found == it->second.end() )
        return _options.ternary_lift && lookup_lifted_fact( po );

    ++_stats.cache_hits;

    auto& entry = _cexes.get( po.handle() );
    entry.reached = found->reached;
    entry.path = found->path;

    return true;
}

void verifier::record_reachability( const proof_obligation& po )
{
    const auto& entry = _cexes.get( po.handle() );

    assert( entry.reached.has_value() );
    assert( entry.path );

    if ( *entry.reached == entry.s_state_vars )
        return;

    auto& facts = _reach_cache[ entry.s_state_vars.literals() ];

    for ( auto& fact : facts )
    {
        if ( fact.reached == *entry.reached )
        {
            if ( po.level() < fact.level )
            {
                fact.level = po.level();
                fact.path = entry.path;
            }

            return;
        }
    }

    ++_stats.cache_facts;
    facts.push_back( { *entry.reached, po.level(), entry.path } );

    if ( _options.ternary_lift )
        record_lifted_fact( po );
}

// Simulate the circuit for the inputs, one step each, from the (partial)
// state (unknown values are X). Returns the values of the state variables
// at the end, by offset (0, 1, 2 = X).
std::vector< std::uint8_t > verifier::simulate( std::span< const literal > state, std::span< const cube > inputs )
{
    const auto& c = *_system->get_circuit();
    const auto n = static_cast< std::size_t >( _system->state_vars().size() );
    auto current = std::vector< std::uint8_t >( n, 2 );

    for ( const auto lit : state )
        current[ static_cast< std::size_t >( _system->state_vars().offset( lit.var() ) ) ] = lit.positive() ? 1 : 0;

    const auto value = [ & ]( const circuit::operand& o ) -> std::uint8_t
    {
        if ( o.constant >= 0 )
            return static_cast< std::uint8_t >( o.constant );

        const auto v = _sim_values[ static_cast< std::size_t >( o.lit.var().id() ) ];
        return v == 2 ? 2 : static_cast< std::uint8_t >( o.lit.positive() ? v : 1 - v );
    };

    for ( const auto& in : inputs )
    {
        for ( const auto var : _system->input_vars() )
            _sim_values[ static_cast< std::size_t >( var.id() ) ] = 2;
        for ( const auto lit : in.literals() )
            _sim_values[ static_cast< std::size_t >( lit.var().id() ) ] = lit.positive() ? 1 : 0;
        for ( std::size_t i = 0; i < n; ++i )
            _sim_values[ static_cast< std::size_t >( _system->state_vars().nth( static_cast< int >( i ) ).id() ) ] = current[ i ];

        for ( const auto& g : c.gates )
        {
            const auto a = value( g.a );
            const auto b = value( g.b );
            _sim_values[ static_cast< std::size_t >( g.out.id() ) ] = a == 0 || b == 0 ? 0 : a == 1 && b == 1 ? 1 : 2;
        }

        for ( std::size_t i = 0; i < n; ++i )
            current[ i ] = value( c.next[ i ] );
    }

    return current;
}

// A subcube of the concrete state s whose states all reach the cube t along
// the inputs: literals outside the structural cone of t (over the steps) are
// dropped at once, then single literals as far as ternary simulation keeps t
// determined (within the budget).
std::vector< literal > verifier::lift_source( std::span< const literal > s, std::span< const cube > inputs,
                                              const cube& t )
{
    const auto& c = *_system->get_circuit();
    const auto offset = [ & ]( variable v ){ return _system->state_vars().offset( v ); };

    // Cone: state variables needed at each step, backwards from t.
    auto needed = std::unordered_set< int >{};
    for ( const auto lit : t.literals() )
        needed.insert( offset( lit.var() ) );

    for ( std::size_t step = 0; step < inputs.size(); ++step )
    {
        auto previous = std::unordered_set< int >{};
        auto visited = std::unordered_set< int >{};
        auto stack = std::vector< circuit::operand >{};

        for ( const auto i : needed )
            stack.push_back( c.next[ static_cast< std::size_t >( i ) ] );

        while ( !stack.empty() )
        {
            const auto o = stack.back();
            stack.pop_back();

            if ( o.constant >= 0 || !visited.insert( o.lit.var().id() ).second )
                continue;

            if ( _system->state_vars().contains( o.lit.var() ) )
                previous.insert( offset( o.lit.var() ) );
            else if ( const auto it = _gate_of.find( o.lit.var().id() ); it != _gate_of.end() )
            {
                stack.push_back( c.gates[ static_cast< std::size_t >( it->second ) ].a );
                stack.push_back( c.gates[ static_cast< std::size_t >( it->second ) ].b );
            }
        }

        needed = std::move( previous );
    }

    auto lifted = std::vector< literal >{};
    std::ranges::copy_if( s, std::back_inserter( lifted ), [ & ]( literal l ){ return needed.contains( offset( l.var() ) ); } );

    const auto reaches = [ & ]( std::span< const literal > source )
    {
        const auto end = simulate( source, inputs );

        return std::ranges::all_of( t.literals(), [ & ]( literal l )
        {
            return end[ static_cast< std::size_t >( offset( l.var() ) ) ] == ( l.positive() ? 1 : 0 );
        } );
    };

    // The cone is exact, but check (and keep s) in case of a mismatch.
    if ( !reaches( lifted ) )
        return { s.begin(), s.end() };

    const auto cost = static_cast< double >( inputs.size() ) * static_cast< double >( c.gates.size() + 1 );

    for ( std::size_t i = 0, attempts = 0; i < lifted.size() && static_cast< double >( ++attempts ) * cost <= _options.ternary_budget; )
    {
        auto smaller = lifted;
        smaller.erase( smaller.begin() + static_cast< std::ptrdiff_t >( i ) );

        if ( reaches( smaller ) )
            lifted = std::move( smaller );
        else
            ++i;
    }

    return lifted;
}

void verifier::record_lifted_fact( const proof_obligation& po )
{
    const auto& entry = _cexes.get( po.handle() );
    auto inputs = std::vector< cube >{};

    std::function< void( const witness_node* ) > visit = [ & ]( const witness_node* node )
    {
        if ( node == nullptr || static_cast< int >( inputs.size() ) > _options.ternary_max_steps )
            return;

        visit( node->left.get() );
        visit( node->right.get() );

        if ( node->inputs.has_value() )
            inputs.push_back( *node->inputs );
    };

    visit( entry.path.get() );

    if ( inputs.empty() || static_cast< int >( inputs.size() ) > _options.ternary_max_steps )
        return;

    const auto& s = entry.s_state_vars.literals();
    auto source = lift_source( s, inputs, get_t( po ) );

    // The values determined from the whole lifted cube.
    const auto end = simulate( source, inputs );
    auto result = std::vector< literal >{};

    for ( int i = 0; i < _system->state_vars().size(); ++i )
        if ( end[ static_cast< std::size_t >( i ) ] != 2 )
            result.emplace_back( _system->state_vars().nth( i ), end[ static_cast< std::size_t >( i ) ] == 1 );

    _stats.lifted_literals += static_cast< long >( s.size() - source.size() );
    ++_stats.lifted_facts;
    _lifted_facts.push_back( { cube{ std::move( source ), is_sorted }, cube{ std::move( result ), is_sorted }, po.level(),
                               entry.path, std::move( inputs ) } );
}

// Answer the obligation by a lifted fact whose source contains s and whose
// result lies in t; the state reached is simulated.
bool verifier::lookup_lifted_fact( const proof_obligation& po )
{
    const auto& s = get_s( po );
    const auto& t = get_t( po );

    for ( const auto& fact : _lifted_facts )
    {
        if ( fact.level > po.level() || !fact.source.subsumes( s ) || !t.subsumes( fact.result ) )
            continue;

        const auto end = simulate( s.literals(), fact.inputs );
        auto reached = std::vector< literal >{};

        for ( int i = 0; i < _system->state_vars().size(); ++i )
        {
            if ( end[ static_cast< std::size_t >( i ) ] == 2 )
                return false; // s is not a complete state (should not happen)

            reached.emplace_back( _system->state_vars().nth( i ), end[ static_cast< std::size_t >( i ) ] == 1 );
        }

        ++_stats.lifted_hits;

        auto& entry = _cexes.get( po.handle() );
        entry.reached = cube{ std::move( reached ), is_sorted };
        entry.path = fact.path;

        return true;
    }

    return false;
}

bool verifier::solve_obligation_impl( const proof_obligation& po )
{
    assert( 0 <= po.level() && po.level() <= depth() );

    // We need to first check if s /\ TF[ 0 ] /\ t' is satisfiable,
    // where TF[ 0 ] = id \/ T.

    if ( get_t( po ).subsumes( get_s( po ) ) )
    {
        auto& entry = _cexes.get( po.handle() );
        entry.reached = entry.s_state_vars;
        entry.path = std::make_shared< const witness_node >();
        return true;
    }

    if ( has_concrete_edge( po ) )
        return true;

    if ( po.level() >= 1 && po.level() <= _options.bmc_levels )
        if ( const auto res = solve_by_unrolling( po ); res.has_value() )
            return *res;

    // We know from the previous that s /\ TF[ 0 ] /\ t' is unsatisfiable,
    // hence s does not reach t in <= 2^0 = 1 steps.
    if ( po.level() == 0 )
        return false;

    if ( po.level() == 1 )
    {
        // s /\ TF[ 0 ]( X, X° ) /\ TF[ 0 ]( X°, X' ) /\ t' now reduces to
        // s /\ T( X, Y1, X° ) /\ T( X°, Y2, X' ) /\ t'.

        if ( has_path_of_length_two( po ) )
            return true;
    }
    else if ( has_split_path( po ) )
        return true;

    block_obligation( get_s( po ).literals(), get_t( po ).literals(), po.level() );
    return false;
}

// The obligation (s, t) at the level is blocked (s does not reach t): block
// arrows covering it. Signals compare words of s and t, and a word known
// only partially (e.g. in a target restricted to the cone of the error, or
// in a lifted middle point) leaves some of its signals undetermined even
// with three-valued evaluation: if x' lacks its least significant bit, the
// difference x' - x is one of two values. No single arrow over the values
// of the signals then covers the obligation, so it is covered by one arrow
// per completion of the unknown bits of such words, if there are few.
void verifier::block_obligation( std::span< const literal > s, std::span< const literal > t, int level )
{
    const auto completions = word_completions( s, t );

    if ( !completions.has_value() )
    {
        block_complete_obligation( s, t, level );
        return;
    }

    ++_stats.completion_splits;
    auto covered = std::vector< arrow >{};

    for ( const auto& [ si, ti ] : *completions )
    {
        if ( covers_any( covered, si, ti ) )
            continue;

        if ( auto a = block_complete_obligation( si, ti, level, true ); a.has_value() )
            covered.push_back( std::move( *a ) );
    }
}

// The completions of s and t on the unknown bits of words that are known
// partially in both (a word absent from one of the cubes has no determined
// signal, and its bits stay as they are). Nothing if there is no such bit,
// or more than max_completion_bits of them.
auto verifier::word_completions( std::span< const literal > s, std::span< const literal > t ) const
    -> std::optional< std::vector< std::pair< std::vector< literal >, std::vector< literal > > > >
{
    const auto in = []( std::span< const literal > cube, variable var )
    {
        const auto it = std::ranges::lower_bound( cube, literal{ var, false }, cube_literal_lt );
        return it != cube.end() && it->var() == var;
    };

    // Unknown bits, in s (false) or t (true).
    auto unknown = std::vector< std::pair< bool, variable > >{};

    for ( const auto& w : _signals.words() )
    {
        if ( w.bits.size() == 1 )
            continue;

        const auto known_s = std::ranges::count_if( w.bits, [ & ]( variable v ){ return in( s, v ); } );
        const auto known_t = std::ranges::count_if( w.bits, [ & ]( variable v ){ return in( t, v ); } );
        const auto n = static_cast< long >( w.bits.size() );

        if ( ( known_s == n && known_t == n ) || known_s == 0 || known_t == 0 )
            continue;

        if ( 2 * n - known_s - known_t + static_cast< long >( unknown.size() ) > max_completion_bits )
            return {};

        for ( const auto v : w.bits )
        {
            if ( !in( s, v ) )
                unknown.emplace_back( false, v );
            if ( !in( t, v ) )
                unknown.emplace_back( true, v );
        }
    }

    if ( unknown.empty() )
        return {};

    auto result = std::vector< std::pair< std::vector< literal >, std::vector< literal > > >{};

    for ( std::uint32_t m = 0; m < ( 1u << unknown.size() ); ++m )
    {
        auto si = std::vector< literal >( s.begin(), s.end() );
        auto ti = std::vector< literal >( t.begin(), t.end() );

        for ( std::size_t i = 0; i < unknown.size(); ++i )
            insert_sorted( unknown[ i ].first ? ti : si, literal{ unknown[ i ].second, ( ( m >> i ) & 1u ) != 0 } );

        result.emplace_back( std::move( si ), std::move( ti ) );
    }

    return result;
}

// Does one of the arrows block every pair of the complete cubes s and t?
bool verifier::covers_any( std::span< const arrow > arrows, std::span< const literal > s,
                           std::span< const literal > t ) const
{
    const auto values = signal_values( s, t );
    const auto subset = []( const cube& a, std::span< const literal > b )
    {
        return std::ranges::all_of( a.literals(), [ & ]( literal l ){ return std::ranges::binary_search( b, l, cube_literal_lt ); } );
    };

    return std::ranges::any_of( arrows, [ & ]( const arrow& a )
    {
        return subset( a.c, s ) && subset( a.d, t ) && subset( a.p, values );
    } );
}

// Block the obligation (s, t) at the level, which s does not reach, by a
// generalized arrow, which is returned unless a family arrow blocked it.
std::optional< arrow > verifier::block_complete_obligation( std::span< const literal > s_lits,
                                                            std::span< const literal > t_lits, int level,
                                                            bool requery )
{
    const auto p_full = signal_values( s_lits, t_lits );

    if ( _options.families && family_arrow( s_lits, t_lits, level ) )
        return {};

    // Generalization reads the cores of the last (unsatisfiable) query.
    if ( _options.families || requery )
    {
        [[maybe_unused]] const auto sat = has_middle_point( s_lits, t_lits, level, p_full );
        assert( !sat );
    }

    auto [ c_vec, d_vec, p_vec, block_at ] =
        generalize_blocked_arrow( s_lits, t_lits, p_full, level );

    auto c = cube{ std::move( c_vec ), is_sorted };
    auto d = cube{ std::move( d_vec ), is_sorted };
    auto p = cube{ std::move( p_vec ), is_sorted };

    logger::log_line_debug( "{}: c = {}", level, c.to_string() );
    logger::log_line_debug( "{}  d = {}", std::string( std::to_string( level ).size(), ' '), d.to_string() );

    if ( !p.literals().empty() )
    {
        auto names = std::string{};

        for ( const auto lit : p.literals() )
            names += std::format( "{}{}{}", names.empty() ? "" : " ∧ ", lit.positive() ? "" : "¬",
                                  _signals.name( _sig_xx.offset( lit.var() ) ) );

        logger::log_line_debug( "{}  p = {}", std::string( std::to_string( level ).size(), ' '), names );
    }

    auto result = arrow{ c, d, p };

    if ( !p.literals().empty() )
    {
        const auto tc = c;
        const auto td = d;
        const auto tp = p;

        block_arrow_at( std::move( c ), std::move( d ), std::move( p ), block_at );
        instantiate_templates( tc, td, tp, block_at );
    }
    else
        block_arrow_at( std::move( c ), std::move( d ), std::move( p ), block_at );

    return result;
}

// Shift the bits of the word in the cube by delta positions. Returns nothing
// if a bit would leave the word.
std::optional< std::vector< literal > > verifier::shift_bits( std::span< const literal > lits, int word,
                                                              int delta ) const
{
    auto result = std::vector< literal >{};
    const auto& bits = _signals.words()[ word ].bits;

    for ( const auto lit : lits )
    {
        const auto it = _bit_position.find( lit.var().id() );

        if ( it == _bit_position.end() || it->second.first != word )
        {
            result.push_back( lit );
            continue;
        }

        const auto position = it->second.second + delta;

        if ( position < 0 || position >= static_cast< int >( bits.size() ) )
            return {};

        result.emplace_back( bits[ position ], lit.positive() );
    }

    std::ranges::sort( result, cube_literal_lt );
    return result;
}

// Shift the equality signals of the word by delta positions. Returns nothing
// if a signal would leave the word or the cube contains a prefix signal of
// the word (whose meaning would change).
std::optional< std::vector< literal > > verifier::shift_signals( std::span< const literal > lits, int word,
                                                                 int delta ) const
{
    auto result = std::vector< literal >{};
    const auto size = static_cast< int >( _signals.words()[ word ].bits.size() );

    for ( const auto lit : lits )
    {
        const auto& sig = _signals.get( _sig_xx.offset( lit.var() ) );

        if ( !_signals.mentions( _sig_xx.offset( lit.var() ), word ) )
        {
            result.push_back( lit );
            continue;
        }

        if ( sig.type != relational_signals::kind::equality )
            return {};

        const auto position = sig.position + delta;

        if ( position < 0 || position >= size )
            return {};

        result.emplace_back( _sig_xx.nth( _signals.equality_index( word, position ) ), lit.positive() );
    }

    std::ranges::sort( result, cube_literal_lt );
    return result;
}

// Groups of the signals of pairs (see verifier_options::lazy_pairs): cross
// signals of a pair of words, offset signals of a threshold with another
// word, and the signals of a pair of bits form a group each.
void verifier::setup_pair_groups()
{
    using kind = relational_signals::kind;
    auto index = std::map< std::tuple< int, int, int >, int >{};

    _signal_group.assign( _signals.size(), -1 );

    for ( int k = 0; k < _signals.size(); ++k )
    {
        const auto& sig = _signals.get( k );
        auto key = std::optional< std::tuple< int, int, int > >{};
        auto group = pair_group{};

        if ( sig.pair >= 0 )
        {
            const auto& bp = _signals.bit_pairs()[ sig.pair ];
            key = std::tuple{ 2, sig.pair, 0 };
            group = { true, bp.x.id(), bp.y.id() };
        }
        else if ( sig.type == kind::cross_equality || sig.type == kind::cross_prefix )
        {
            key = std::tuple{ 0, sig.word, sig.other_word };
            group = { false, sig.word, sig.other_word };
        }
        else if ( sig.type == kind::offset_equality || sig.type == kind::offset_prefix )
        {
            key = std::tuple{ 1, sig.threshold, sig.other_word };
            group = { false, sig.word, sig.other_word };
        }

        if ( !key )
            continue;

        auto [ it, inserted ] = index.try_emplace( *key, static_cast< int >( _pair_groups.size() ) );

        if ( inserted )
        {
            _pair_groups.push_back( group );
            auto& of = group.bits ? _groups_of_bit : _groups_of_word;
            of[ group.first ].push_back( it->second );
            of[ group.second ].push_back( it->second );
        }

        _signal_group[ k ] = it->second;
    }

    logger::log_line_loud( "Lazy pairs: {} groups of signals of pairs", _pair_groups.size() );
}

// Count the groups of pairs whose two words (resp. bits) both occur in the
// arrow (by bits in c or d, or by signals in p), and learn (define) those
// that reached the threshold.
void verifier::note_arrow( std::span< const literal > c, std::span< const literal > d, std::span< const literal > p )
{
    auto touched_words = std::unordered_set< int >{};
    auto touched_bits = std::unordered_set< int >{};

    for ( const auto* part : { &c, &d } )
    {
        for ( const auto lit : *part )
        {
            touched_bits.insert( lit.var().id() );

            if ( const auto it = _bit_position.find( lit.var().id() ); it != _bit_position.end() )
                touched_words.insert( it->second.first );
        }
    }

    // Words also occur through their signals (e.g. differences) in p.
    for ( const auto lit : p )
    {
        const auto& sig = _signals.get( _sig_xx.offset( lit.var() ) );

        for ( const auto w : { sig.word, sig.other_word } )
            if ( w >= 0 )
                touched_words.insert( w );

        if ( sig.pair >= 0 )
        {
            touched_bits.insert( _signals.bit_pairs()[ sig.pair ].x.id() );
            touched_bits.insert( _signals.bit_pairs()[ sig.pair ].y.id() );
        }
    }

    auto counted = std::unordered_set< int >{};

    const auto count = [ & ]( const std::unordered_map< int, std::vector< int > >& of,
                              const std::unordered_set< int >& touched )
    {
        for ( const auto x : touched )
        {
            const auto it = of.find( x );

            if ( it == of.end() )
                continue;

            for ( const auto g : it->second )
            {
                auto& group = _pair_groups[ g ];

                if ( group.active || !touched.contains( group.first == x ? group.second : group.first ) ||
                     !counted.insert( g ).second )
                    continue;

                if ( ++group.count >= _options.lazy_pairs_threshold )
                    activate_pair_group( g );
            }
        }
    };

    count( _groups_of_word, touched_words );
    count( _groups_of_bit, touched_bits );
}

// Define the signals of the group in every solver and copy of the state.
void verifier::activate_pair_group( int g )
{
    _pair_groups[ g ].active = true;
    ++_stats.pairs_activated;

    const auto in_group = [ & ]( int k ){ return _signal_group[ k ] == g; };
    const auto same = []( variable v ){ return v; };
    const auto next = [ this ]( variable v ){ return _system->next_state_vars().nth( _system->state_vars().offset( v ) ); };
    const auto middle = [ this ]( variable v ){ return _middle_state_vars.nth( _system->state_vars().offset( v ) ); };

    const auto defs = _signals.define( _sig_xx, same, next, in_group );

    _error_solver.assert_formula( defs );
    _one_step_solver.assert_formula( defs );
    _two_steps_solver.assert_formula( defs );
    _consecution_solver.assert_formula( defs );
    _consecution_solver.assert_formula( _signals.define( _sig_xm, same, middle, in_group ) );
    _consecution_solver.assert_formula( _signals.define( _sig_mx, middle, next, in_group ) );

    const auto& group = _pair_groups[ g ];
    logger::log_line_debug( "Learned pair {} of {} ({} and {})", g, group.bits ? "bits" : "words", group.first, group.second );
}

// The signals with the pairs filtered (see verifier_options::filter_pairs):
// pairs whose relation held non-trivially in simulation are kept, the others
// only if some path of one or two steps (from any state) satisfies it
// non-trivially, which is asked on the unfiltered vocabulary.
relational_signals verifier::filtered_signals( const std::vector< word >& words )
{
    const auto started = std::chrono::steady_clock::now();
    const auto candidates = _options.bit_pairs ? _system->bit_pairs() : std::vector< bit_pair >{};
    const auto full = relational_signals{ words, _options.difference_signals, candidates };

    // Solvers for one and two steps with the signals of ( X, X' ), and for
    // bits of pairs whether they change.
    const auto same = []( variable v ){ return v; };
    const auto next = [ this ]( variable v ){ return _system->next_state_vars().nth( _system->state_vars().offset( v ) ); };

    auto one = solver{};
    auto two = solver{};
    const auto r1 = _store->make_range( std::max( 1, full.size() ) );
    const auto r2 = _store->make_range( std::max( 1, full.size() ) );
    one.assert_formula( _system->trans() );
    two.assert_formula( _left_trans );
    two.assert_formula( _right_trans );

    if ( full.size() > 0 )
    {
        one.assert_formula( full.define( r1, same, next ) );
        two.assert_formula( full.define( r2, same, next ) );
    }

    auto changed = std::unordered_map< int, std::pair< variable, variable > >{};

    for ( const auto& bp : candidates )
    {
        for ( const auto var : { bp.x, bp.y } )
        {
            if ( changed.contains( var.id() ) )
                continue;

            const auto c1 = _store->make();
            const auto c2 = _store->make();

            // c <-> ( x xor x' )
            for ( auto [ slv, c ] : { std::pair{ &one, c1 }, std::pair{ &two, c2 } } )
            {
                const auto x = literal{ var };
                const auto xn = literal{ next( var ) };
                slv->assert_formula( cnf_formula::clause( std::vector{ !literal{ c }, x, xn } ) );
                slv->assert_formula( cnf_formula::clause( std::vector{ !literal{ c }, !x, !xn } ) );
                slv->assert_formula( cnf_formula::clause( std::vector{ literal{ c }, !x, xn } ) );
                slv->assert_formula( cnf_formula::clause( std::vector{ literal{ c }, x, !xn } ) );
            }

            changed.emplace( var.id(), std::pair{ c1, c2 } );
        }
    }

    // Is the conjunction of the signal literals (by index, polarity) and of
    // "these variables change" satisfiable in one or two steps?
    const auto satisfiable = [ & ]( std::span< const std::pair< int, bool > > sigs, std::span< const variable > changing )
    {
        for ( const auto first : { true, false } )
        {
            auto& slv = first ? one : two;
            const auto range = first ? r1 : r2;
            auto query = slv.query();

            for ( const auto [ k, positive ] : sigs )
                query.assume( literal{ range.nth( k ), positive } );
            for ( const auto var : changing )
                query.assume( literal{ first ? changed.at( var.id() ).first : changed.at( var.id() ).second } );

            if ( query.is_sat() )
                return true;
        }

        return false;
    };

    auto sim_kept = 0, sat_kept = 0, dropped = 0;
    auto cross = std::set< std::pair< int, int > >{};
    auto offsets = std::set< std::tuple< int, std::uint64_t, int > >{};

    const auto pairs = full.pairs();

    for ( int k = 0; k < static_cast< int >( pairs.size() ); ++k )
    {
        const auto [ w, v ] = pairs[ k ];
        const auto n = static_cast< int >( words[ w ].bits.size() );

        if ( std::ranges::find( words[ w ].simulated_cross, v ) != words[ w ].simulated_cross.end() )
        {
            ++sim_kept;
            cross.emplace( w, v );
            continue;
        }

        // Equal nonzero differences: Q over all bits, w changes.
        const auto sigs = std::vector< std::pair< int, bool > >{ { full.cross_prefix_index( k, n - 1 ), true },
                                                                 { full.prefix_index( w, n - 1 ), false } };

        if ( satisfiable( sigs, {} ) )
        {
            ++sat_kept;
            cross.emplace( w, v );
        }
        else
            ++dropped;
    }

    for ( int t = 0; t < static_cast< int >( full.thresholds().size() ); ++t )
    {
        const auto& th = full.thresholds()[ t ];
        const auto n = static_cast< int >( words[ th.word ].bits.size() );

        for ( int j = 0; j < static_cast< int >( th.others.size() ); ++j )
        {
            const auto v = th.others[ j ];
            const auto& simulated = words[ th.word ].simulated_offsets;

            if ( std::ranges::find( simulated, std::pair{ th.value, v } ) != simulated.end() )
            {
                ++sim_kept;
                offsets.emplace( th.word, th.value, v );
                continue;
            }

            // Crossing K with v' - v = x' - K != 0.
            const auto sigs = std::vector< std::pair< int, bool > >{ { full.at_least_a_index( t ), false },
                { full.at_least_b_index( t ), true }, { full.offset_prefix_index( t, j, n - 1 ), true },
                { full.prefix_index( v, static_cast< int >( words[ v ].bits.size() ) - 1 ), false } };

            if ( satisfiable( sigs, {} ) )
            {
                ++sat_kept;
                offsets.emplace( th.word, th.value, v );
            }
            else
                ++dropped;
        }
    }

    auto kept_bit_pairs = std::vector< bit_pair >{};

    for ( int k = 0; k < static_cast< int >( candidates.size() ); ++k )
    {
        const auto& bp = candidates[ k ];

        if ( bp.simulated )
        {
            ++sim_kept;
            kept_bit_pairs.push_back( bp );
            continue;
        }

        auto sigs = std::vector< std::pair< int, bool > >{};

        for ( int i = 0; i < full.size(); ++i )
            if ( full.get( i ).pair == k )
                sigs.emplace_back( i, true );

        // Delay 0: equal before and after while x changes; delay 1: y' = x while y changes.
        const auto changing = std::vector< variable >{ bp.delay == 0 ? bp.x : bp.y };

        if ( satisfiable( sigs, changing ) )
        {
            ++sat_kept;
            kept_bit_pairs.push_back( bp );
        }
        else
            ++dropped;
    }

    logger::log_line_loud( "Pair filter: {} kept by simulation, {} by SAT, {} dropped ({:.2f} s)", sim_kept, sat_kept,
                           dropped, std::chrono::duration< double >( std::chrono::steady_clock::now() - started ).count() );

    const auto filter = relational_signals::pair_filter{
        [ & ]( int w, int v ){ return cross.contains( { w, v } ); },
        [ & ]( int w, std::uint64_t value, int v ){ return offsets.contains( { w, value, v } ); } };

    return relational_signals{ words, _options.difference_signals, std::move( kept_bit_pairs ), &filter };
}

// The unrolling of 2^level steps, or nothing if it would be too large.
auto verifier::get_unrolling( int level ) -> unrolling*
{
    if ( const auto it = _unrollings.find( level ); it != _unrollings.end() )
        return it->second.get();

    const auto n = std::size_t{ 1 } << level;
    const auto& trans = _system->trans();

    if ( n * trans.literals().size() > _options.bmc_max_literals )
    {
        _unrollings.emplace( level, nullptr );
        return nullptr;
    }

    auto u = std::make_unique< unrolling >();
    const auto n_state = static_cast< int >( _system->state_vars().size() );

    u->states.push_back( _store->make_range( n_state ) );

    for ( std::size_t i = 0; i < n; ++i )
    {
        const auto from = u->states.back();
        const auto to = _store->make_range( n_state );
        const auto in = _store->make_range( static_cast< int >( _system->input_vars().size() ) );
        const auto aux = _store->make_range( static_cast< int >( _system->aux_vars().size() ) );
        const auto step = _store->make();

        const auto copy = trans.map( [ & ]( literal lit )
        {
            const auto [ type, pos ] = _system->get_var_info( lit.var() );

            switch ( type )
            {
                case var_type::state: return lit.substitute( from.nth( pos ) );
                case var_type::next_state: return lit.substitute( to.nth( pos ) );
                case var_type::input: return lit.substitute( in.nth( pos ) );
                case var_type::auxiliary: return lit.substitute( aux.nth( pos ) );
            }

            return lit;
        } );

        u->slv.assert_formula( copy.activate( step ) );

        // A stutter keeps the state.
        for ( int k = 0; k < n_state; ++k )
        {
            u->slv.assert_formula( cnf_formula::clause( std::vector{ literal{ step }, !literal{ from.nth( k ) }, literal{ to.nth( k ) } } ) );
            u->slv.assert_formula( cnf_formula::clause( std::vector{ literal{ step }, literal{ from.nth( k ) }, !literal{ to.nth( k ) } } ) );
        }

        u->states.push_back( to );
        u->inputs.push_back( in );
        u->steps.push_back( step );
    }

    for ( const auto& clause : _invariant )
        for ( const auto range : u->states )
            u->slv.assert_formula( cnf_formula::clause( shift_literals( _system->state_vars(), range, clause ) ) );

    return _unrollings.emplace( level, std::move( u ) ).first->second.get();
}

// Solve the obligation on the unrolling of its level: returns true if a path
// is found (and recorded), false if not (after blocking an arrow), and nothing
// if the unrolling is too large.
std::optional< bool > verifier::solve_by_unrolling( const proof_obligation& po )
{
    const auto started = std::chrono::steady_clock::now();
    struct timer
    {
        double& total;
        std::chrono::steady_clock::time_point start;
        ~timer() { total += std::chrono::duration< double >( std::chrono::steady_clock::now() - start ).count(); }
    } phase_timer{ _stats.bmc_time, started };

    auto* u = get_unrolling( po.level() );

    if ( u == nullptr )
        return {};

    const auto& s = get_s( po ).literals();
    const auto& t = get_t( po ).literals();
    const auto first = u->states.front();
    const auto last = u->states.back();

    const auto to_first = [ & ]( literal l ){ return l.substitute( first.nth( _system->state_vars().offset( l.var() ) ) ); };
    const auto to_last = [ & ]( literal l ){ return l.substitute( last.nth( _system->state_vars().offset( l.var() ) ) ); };

    ++_stats.bmc_queries;

    const auto first_start = std::chrono::steady_clock::now();
    const auto path_exists = u->slv.query().assume_mapped( s, to_first ).assume_mapped( t, to_last ).is_sat();
    _stats.bmc_first_time += std::chrono::duration< double >( std::chrono::steady_clock::now() - first_start ).count();

    if ( path_exists )
    {
        ++_stats.bmc_paths;

        auto leaves = std::vector< std::shared_ptr< const witness_node > >{};

        for ( std::size_t i = 0; i < u->steps.size(); ++i )
        {
            if ( !u->slv.is_true_in_model( u->steps[ i ] ) )
                continue;

            leaves.push_back( std::make_shared< const witness_node >( witness_node{ {}, {},
                cube{ shift_literals( u->inputs[ i ], _system->input_vars(), u->slv.get_model( u->inputs[ i ] ) ),
                      is_sorted } } ) );
        }

        // A balanced tree keeps the recursion in build_counterexample shallow.
        while ( leaves.size() > 1 )
        {
            auto next = std::vector< std::shared_ptr< const witness_node > >{};

            for ( std::size_t i = 0; i + 1 < leaves.size(); i += 2 )
                next.push_back( std::make_shared< const witness_node >( witness_node{ leaves[ i ], leaves[ i + 1 ], {} } ) );

            if ( leaves.size() % 2 == 1 )
                next.push_back( leaves.back() );

            leaves = std::move( next );
        }

        auto& entry = _cexes.get( po.handle() );

        entry.reached = cube{ shift_literals( last, _system->state_vars(), u->slv.get_model( last ) ), is_sorted };
        entry.path = leaves.empty() ? std::make_shared< const witness_node >() : leaves.front();

        return true;
    }

    // A word known partially in s or t leaves some of its arithmetic signals
    // undetermined: cover the obligation by an arrow per completion of the
    // unknown bits (see block_obligation).
    if ( !_signals.empty() )
    {
        const auto completions = word_completions( s, t );

        if ( !completions.has_value() )
            return bmc_relational_arrow( s, t, po.level() ).has_value() ? std::optional< bool >{ false } : std::nullopt;

        ++_stats.completion_splits;
        auto covered = std::vector< arrow >{};

        for ( const auto& [ si, ti ] : *completions )
        {
            if ( covers_any( covered, si, ti ) )
                continue;

            auto a = bmc_relational_arrow( si, ti, po.level() );


            if ( !a.has_value() )
                return {};

            covered.push_back( std::move( *a ) );
        }

        return false;
    }

    // The level below lacks facts for the relational arrow: solve the
    // obligation by splitting as usual, which learns them (sub-obligations
    // are again decided by unrolling first).
    return {};
}

// Prefer a relational arrow that is relative to the level below (two
// copies of the frames instead of the unrolling): the bits of words are
// replaced by the arithmetic signals of the pair, the other bits are
// kept, and the signals are reduced by cores and by dropping the least
// significant ones first. Such an arrow is an ordinary TPA arrow.
// Returns the blocked arrow, or nothing if the level below lacks the facts.
std::optional< arrow > verifier::bmc_relational_arrow( std::span< const literal > s, std::span< const literal > t,
                                                       int level )
{
    using kind = relational_signals::kind;
    const auto plain = [ & ]( literal l )
    {
        const auto type = _signals.get( _sig_xx.offset( l.var() ) ).type;
        return type == kind::equality || type == kind::prefix;
    };
    const auto not_word_bit = [ & ]( literal l ){ return !_bit_position.contains( l.var().id() ); };

    const auto p_full = signal_values( s, t );
    auto arithmetic = std::vector< literal >{};
    auto cs = std::vector< literal >{};
    auto ds = std::vector< literal >{};
    std::ranges::copy_if( p_full, std::back_inserter( arithmetic ), [ & ]( literal l ){ return !plain( l ); } );
    std::ranges::copy_if( s, std::back_inserter( cs ), not_word_bit );
    std::ranges::copy_if( t, std::back_inserter( ds ), not_word_bit );

    const auto relative = [ & ]( std::span< const literal > cc, std::span< const literal > dd,
                                 std::span< const literal > pp )
    {
        ++_stats.bmc_generalization_queries;
        return excludes_identity( cc, dd, pp ) && !has_edge( cc, dd, pp ) &&
               !has_middle_point( cc, dd, level, pp );
    };

    if ( !arithmetic.empty() && excludes_identity( cs, ds, arithmetic ) && !has_edge( cs, ds, arithmetic ) &&
         !has_middle_point( cs, ds, level, arithmetic ) )
    {
        auto [ rc, rd, rp, rlevel ] = generalize_from_core( cs, ds, arithmetic, level );

        // Drop signals in chunks, least significant positions first.
        auto order = rp;
        std::ranges::stable_sort( order, std::greater{}, [ & ]( literal l )
        {
            return _signals.get( _sig_xx.offset( l.var() ) ).position;
        } );

        for ( std::size_t chunk = std::max< std::size_t >( 1, order.size() / 2 ), i = 0; i < order.size(); )
        {
            auto smaller = rp;
            const auto stop = std::min( order.size(), i + chunk );

            for ( auto j = i; j < stop; ++j )
                std::erase( smaller, order[ j ] );

            if ( smaller.size() < rp.size() && relative( rc, rd, smaller ) )
            {
                rp = std::move( smaller );
                i = stop;
            }
            else if ( chunk > 1 )
                chunk /= 2;
            else
                i = stop;
        }

        for ( auto* side : { &rc, &rd } )
        {
            for ( std::size_t i = 0; i < side->size(); )
            {
                auto smaller = *side;
                smaller.erase( smaller.begin() + static_cast< std::ptrdiff_t >( i ) );

                if ( side == &rc ? relative( smaller, rd, rp ) : relative( rc, smaller, rp ) )
                    *side = std::move( smaller );
                else
                    ++i;
            }
        }

        ++_stats.relational_arrows;
        logger::log_line_debug( "{}: relative arrow c = {}, d = {}", rlevel, cube{ rc, is_sorted }.to_string(),
                                cube{ rd, is_sorted }.to_string() );
        auto result = arrow{ cube{ rc, is_sorted }, cube{ rd, is_sorted }, cube{ rp, is_sorted } };
        block_arrow_at( cube{ std::move( rc ), is_sorted }, cube{ std::move( rd ), is_sorted },
                        cube{ std::move( rp ), is_sorted }, rlevel );
        return result;
    }

    return {};
}

// Block the obligation (s, t) by a family of its level that did not hold on
// its own but which the pair violates: the arrow ( s, t, p ) holds (s does not
// reach t at all), and generalizing it from cores keeps the relation p while
// c and d become the condition under which it holds (e.g. validity of the
// states). Returns false if no family applies.
bool verifier::family_arrow( std::span< const literal > s_full, std::span< const literal > t_full, int po_level )
{
    const auto it = _family_pool.find( po_level );

    if ( it == _family_pool.end() || po_level < 1 )
        return false;

    const auto p_full = signal_values( s_full, t_full );
    auto tries = 0;

    // The relation replaces the values of words: only the other bits of s
    // and t can become the condition of the arrow.
    const auto not_word_bit = [ & ]( literal l ){ return !_bit_position.contains( l.var().id() ); };
    auto s = std::vector< literal >{};
    auto t = std::vector< literal >{};
    std::ranges::copy_if( s_full, std::back_inserter( s ), not_word_bit );
    std::ranges::copy_if( t_full, std::back_inserter( t ), not_word_bit );

    for ( const auto& [ p, tag ] : it->second )
    {
        const auto violated = std::ranges::all_of( p, [ & ]( literal lit )
        {
            return std::ranges::binary_search( p_full, lit, cube_literal_lt );
        } );

        if ( !violated )
            continue;

        if ( ++tries > 4 )
            break;

        if ( !excludes_identity( s, t, p ) || has_edge( s, t, p ) || has_middle_point( s, t, po_level, p ) )
            continue;

        auto [ c, d, gp, level ] = generalize_from_core( s, t, p, po_level );

        ++_stats.family_arrows;
        logger::log_line_debug( "{}: family arrow c = {}, d = {}", level, cube{ c, is_sorted }.to_string(),
                                cube{ d, is_sorted }.to_string() );

        const auto condition = family_condition{ c, d, tag };

        block_arrow_at( cube{ std::move( c ), is_sorted }, cube{ std::move( d ), is_sorted },
                        cube{ std::move( gp ), is_sorted }, level );

        // The same condition likely makes the family hold at other levels.
        const auto known = std::ranges::any_of( _family_conditions, [ & ]( const family_condition& f )
        {
            return f.c == condition.c && f.d == condition.d && f.tag == condition.tag;
        } );

        if ( !known )
        {
            _family_conditions.push_back( condition );

            for ( int j = 1; j <= depth(); ++j )
                if ( j != level )
                    transfer_family_condition( condition, j );
        }

        return true;
    }

    return false;
}

// A tag of a family that does not depend on the level: the kinds, words,
// polarities and positions of its signals, where positions of difference
// bits are taken relative to the level (doubling the number of steps shifts
// a bound on a difference by one bit).
std::vector< int > verifier::family_tag( std::span< const literal > p, int level ) const
{
    auto tag = std::vector< int >{};

    for ( const auto lit : p )
    {
        const auto& sig = _signals.get( _sig_xx.offset( lit.var() ) );
        const auto relative = sig.type == relational_signals::kind::difference;

        tag.push_back( static_cast< int >( sig.type ) );
        tag.push_back( sig.word );
        tag.push_back( sig.other_word );
        tag.push_back( sig.threshold );
        tag.push_back( lit.positive() ? 1 : 0 );
        tag.push_back( relative ? sig.position + level : sig.position );
    }

    return tag;
}

// Try the condition of a family arrow for the families of the same tag at
// the level, blocking those arrows that are relative to the level below.
void verifier::transfer_family_condition( const family_condition& condition, int level )
{
    const auto it = _family_pool.find( level );

    if ( it == _family_pool.end() )
        return;

    for ( const auto& [ q, tag ] : it->second )
    {
        if ( tag != condition.tag )
            continue;

        auto key = condition.c;
        key.push_back( literal::separator );
        key.insert( key.end(), condition.d.begin(), condition.d.end() );
        key.push_back( literal::separator );
        key.insert( key.end(), q.begin(), q.end() );
        key.push_back( literal::separator );
        key.emplace_back( variable{ level }, true );

        if ( !_family_transfers_tried.insert( key ).second )
            continue;

        if ( !excludes_identity( condition.c, condition.d, q ) || has_edge( condition.c, condition.d, q ) ||
             has_middle_point( condition.c, condition.d, level, q ) )
            continue;

        ++_stats.family_transfers;
        block_arrow_at( cube{ condition.c, is_sorted }, cube{ condition.d, is_sorted }, cube{ q, is_sorted }, level );
    }
}

// Is ~u implied by I and inductive relative to the invariant, i.e. are
// I /\ u and Inv /\ ~u /\ T /\ u' unsatisfiable?
bool verifier::is_relatively_inductive( std::span< const literal > u )
{
    if ( _init_solver.query().assume( u ).is_sat() )
        return false;

    const auto negated = [ & ]
    {
        auto clause = std::vector< literal >{};

        for ( const auto lit : u )
            clause.push_back( !lit );

        return clause;
    }();

    return !_ind_solver.query().constrain_clause( negated ).assume( prime( u ) ).is_sat();
}

// Try to exclude the cube u of states by a lemma of the invariant: if ~u is
// inductive relative to the invariant, shrink u (by the core of the
// consecution query and by dropping literals, as in IC3) and add the
// resulting clause.
bool verifier::learn_invariant( std::span< const literal > u_span )
{
    auto u = std::vector< literal >( u_span.begin(), u_span.end() );

    if ( u.empty() || !_ind_tried.insert( u ).second )
        return false;

    ++_stats.invariant_tries;

    if ( !is_relatively_inductive( u ) )
        return false;

    // Shrink by cores of the consecution query while ~u stays inductive.
    for ( int round = 0; round < 4; ++round )
    {
        auto core = _ind_solver.get_core_mapped( u, [ & ]( literal lit ){ return prime( lit ); } );

        if ( core.size() == u.size() || core.empty() || !is_relatively_inductive( core ) )
            break;

        u = std::move( core );
    }

    // Drop single literals (a bounded number of attempts).
    for ( std::size_t i = 0, attempts = 0; i < u.size() && attempts < 16; ++attempts )
    {
        auto smaller = u;
        smaller.erase( smaller.begin() + static_cast< std::ptrdiff_t >( i ) );

        if ( !smaller.empty() && is_relatively_inductive( smaller ) )
            u = std::move( smaller );
        else
            ++i;
    }

    auto clause = std::vector< literal >{};

    for ( const auto lit : u )
        clause.push_back( !lit );

    ++_stats.invariant_lemmas;
    logger::log_line_debug( "invariant: {}", cube{ u, is_sorted }.to_string() );
    add_invariant( clause );

    return true;
}

int verifier::check_certificate()
{
    const auto i = _converged_level;

    if ( i < 1 )
        return 0;

    auto failures = 0;

    for ( int j = i; j <= depth(); ++j )
    {
        for ( const auto& a : _trace_blocked_arrows[ j ] )
        {
            const auto identity = !excludes_identity( a.c.literals(), a.d.literals(), a.p.literals() );
            const auto edge = has_edge( a.c.literals(), a.d.literals(), a.p.literals(), true );
            const auto middle = has_middle_point( a.c.literals(), a.d.literals(), i + 1 <= depth() ? i + 1 : depth(),
                                                  a.p.literals(), true );

            if ( identity || edge || middle )
            {
                ++failures;
                logger::log_line_loud( "Certificate: arrow at level {} fails (identity {}, edge {}, middle point {}): "
                                       "c = {}, d = {}, |p| = {}", j, identity, edge, middle, a.c.to_string(),
                                       a.d.to_string(), a.p.literals().size() );
            }
        }
    }

    if ( _error_solver.query().assume( activators_from( i ) ).is_sat() )
    {
        ++failures;
        logger::log_line_loud( "Certificate: the error is reachable with TF[ {} ]", i );
    }

    logger::log_line_loud( "Certificate at level {} (depth {}): {} failures", i, depth(), failures );
    return failures;
}

int verifier::check_invariant() const
{
    auto init = solver{};
    init.assert_formula( _system->init() );

    auto step = solver{};
    step.assert_formula( _system->trans() );

    for ( const auto& clause : _invariant )
        step.assert_formula( cnf_formula::clause( clause ) );

    auto failures = 0;

    for ( const auto& clause : _invariant )
    {
        auto negated = std::vector< literal >{};

        for ( const auto lit : clause )
            negated.push_back( !lit );

        const auto initial = init.query().assume( negated ).is_sat();
        const auto preserved = !step.query().assume( shift_literals( _system->state_vars(), _system->next_state_vars(),
                                                                     negated ) ).is_sat();

        if ( initial || !preserved )
        {
            ++failures;
            logger::log_line_loud( "Invariant clause {} fails: {}{}", cube{ negated, is_sorted }.to_string(),
                                   initial ? "initially " : "", preserved ? "" : "not preserved" );
        }
    }

    return failures;
}

// Constrain every copy of the state variables in every solver by the clause.
void verifier::add_invariant( std::span< const literal > clause )
{
    const auto on = [ & ]( variable_range range )
    {
        return cnf_formula::clause( shift_literals( _system->state_vars(), range, clause ) );
    };

    _invariant.emplace_back( clause.begin(), clause.end() );

    _ind_solver.assert_formula( on( _system->state_vars() ) );

    for ( auto* slv : { &_error_solver, &_one_step_solver, &_two_steps_solver, &_consecution_solver } )
    {
        slv->assert_formula( on( _system->state_vars() ) );
        slv->assert_formula( on( _system->next_state_vars() ) );
    }

    _two_steps_solver.assert_formula( on( _middle_state_vars ) );
    _consecution_solver.assert_formula( on( _middle_state_vars ) );

    for ( auto& [ level, u ] : _unrollings )
        if ( u )
            for ( const auto range : u->states )
                u->slv.assert_formula( on( range ) );

    // The slices answer for the solvers of levels 0 and 1, which assume the
    // invariant on X and X' (and on X° for two steps).
    const auto invariant_on = [ & ]( std::initializer_list< variable_range > ranges )
    {
        auto f = cnf_formula{};

        for ( const auto& lemma : _invariant )
            for ( const auto range : ranges )
                f.add_clause( shift_literals( _system->state_vars(), range, lemma ) );

        return f;
    };

    if ( _edge_slicer )
        _edge_slicer->set_constraints( invariant_on( { _system->state_vars(), _system->next_state_vars() } ) );
    if ( _two_step_slicer )
        _two_step_slicer->set_constraints(
            invariant_on( { _system->state_vars(), _middle_state_vars, _system->next_state_vars() } ) );
}

// Lemma families that are instantiated at every level k: for every word, the
// bits of x' - x with weight at least 2^( k + 1 ) are zero (distance), and for
// every pair of words of the same width, neither difference exceeds the
// other (dominance), as far as these hold. Each candidate is checked against
// level k - 1 as any other arrow.
void verifier::seed_families( int level )
{
    if ( !_options.families || !_signals.has_differences() )
        return;

    struct timer
    {
        double& total;
        std::chrono::steady_clock::time_point start;
        ~timer() { total += std::chrono::duration< double >( std::chrono::steady_clock::now() - start ).count(); }
    } phase_timer{ _stats.seed_time, std::chrono::steady_clock::now() };

    // Candidates are unguarded relations. One that does not hold (e.g.
    // because some states, such as invalid ones, behave differently) is kept
    // in the pool of the level: obligations that violate it later try it as
    // the relational part of their arrow, with c and d (the guard) learned
    // from the obligation (see family_arrow).
    auto& pool = _family_pool[ level ];
    pool.clear();

    const auto attempt_arrow = [ & ]( std::vector< literal > c, std::vector< literal > d, std::vector< literal > p )
    {
        // Signals of pairs not yet learned are undefined.
        if ( std::ranges::any_of( p, [ & ]( literal lit ){ return !signal_active( _sig_xx.offset( lit.var() ) ); } ) )
            return false;

        std::ranges::sort( c, cube_literal_lt );
        std::ranges::sort( d, cube_literal_lt );
        std::ranges::sort( p, cube_literal_lt );

        auto key = c;
        key.push_back( literal::separator );
        key.insert( key.end(), d.begin(), d.end() );
        key.push_back( literal::separator );
        key.insert( key.end(), p.begin(), p.end() );

        // A candidate that failed at a lower level fails here too.
        const auto previous = _family_outcomes.find( key );
        const auto failed_before = previous != _family_outcomes.end() && !previous->second;

        if ( !failed_before )
        {
            const auto cc = cube{ c, is_sorted };
            const auto dc = cube{ d, is_sorted };
            const auto pc = cube{ p, is_sorted };

            // Already at the level (e.g. pushed there by propagation)?
            for ( int j = level; j <= depth(); ++j )
                for ( const auto& a : _trace_blocked_arrows[ j ] )
                    if ( cc.subsumes( a.c ) && dc.subsumes( a.d ) && pc.subsumes( a.p ) )
                        return true;

            ++_stats.families_tried;

            if ( _options.debug_families )
            {
                auto names = std::string{};

                for ( const auto lit : p )
                    names += std::format( "{}{} ", lit.positive() ? "" : "¬", _signals.name( _sig_xx.offset( lit.var() ) ) );

                logger::log_line_debug( "family {}: p = {}", level, names );
            }

            if ( excludes_identity( c, d, p ) && !has_edge( c, d, p ) && !has_middle_point( c, d, level, p ) )
            {
                ++_stats.families_blocked;
                _family_outcomes[ key ] = true;
                block_arrow_at( cube{ std::move( c ), is_sorted }, cube{ std::move( d ), is_sorted },
                                cube{ std::move( p ), is_sorted }, level );
                return true;
            }

            _family_outcomes[ key ] = false;
        }

        if ( c.empty() && d.empty() && excludes_identity( c, d, p ) )
        {
            auto tag = family_tag( p, level );
            pool.push_back( { std::move( p ), std::move( tag ) } );
        }

        return false;
    };

    const auto attempt = [ & ]( std::vector< literal > p ){ return attempt_arrow( {}, {}, std::move( p ) ); };

    const auto sig = [ & ]( int k, bool positive ){ return literal{ _sig_xx.nth( k ), positive }; };
    const auto& words = _signals.words();

    for ( int w = 0; w < static_cast< int >( words.size() ); ++w )
    {
        const auto n = static_cast< int >( words[ w ].bits.size() );

        // Position i (0 = most significant) has weight 2^( n - 1 - i ).
        for ( int i = 0; i <= n - 2 - level; ++i )
            attempt( { sig( _signals.difference_index( w, i ), true ) } );

        // Exactly: x' - x <= 2^k, i.e. the bit of weight 2^k excludes all lower ones.
        if ( const auto top = n - 1 - level; top >= 0 )
            for ( int j = top + 1; j < n; ++j )
                attempt( { sig( _signals.difference_index( w, top ), true ),
                           sig( _signals.difference_index( w, j ), true ) } );
    }

    const auto pairs = _signals.pairs();

    for ( int k = 0; k < static_cast< int >( pairs.size() ); ++k )
    {
        const auto [ w, v ] = pairs[ k ];
        const auto n = static_cast< int >( words[ w ].bits.size() );

        for ( const auto [ big, small ] : { std::pair{ w, v }, std::pair{ v, w } } )
        {
            for ( int i = 0; i < n; ++i )
            {
                // Differences equal above i, and the one of small is larger at i.
                auto p = std::vector< literal >{ sig( _signals.difference_index( small, i ), true ),
                                                 sig( _signals.difference_index( big, i ), false ) };

                if ( i > 0 )
                    p.push_back( sig( _signals.cross_prefix_index( k, i - 1 ), true ) );

                attempt( std::move( p ) );
            }
        }
    }

    // Families of the thresholds (w, K) of the design, for the other words v:
    // below K, v does not change; once reached, K stays reached; above K, v
    // changes as w; and when crossing K, v changes by w' - K.
    for ( int t = 0; t < static_cast< int >( _signals.thresholds().size() ); ++t )
    {
        const auto& th = _signals.thresholds()[ t ];
        const auto ga = sig( _signals.at_least_a_index( t ), true );
        const auto gb = sig( _signals.at_least_b_index( t ), true );
        const auto n = static_cast< int >( words[ th.word ].bits.size() );

        attempt( { ga, !gb } );

        for ( int j = 0; j < static_cast< int >( th.others.size() ); ++j )
        {
            const auto v = th.others[ j ];
            const auto m = static_cast< int >( words[ v ].bits.size() );

            attempt( { !ga, !gb, sig( _signals.prefix_index( v, m - 1 ), false ) } );
            attempt( { !ga, gb, sig( _signals.offset_prefix_index( t, j, n - 1 ), false ) } );

            for ( int k = 0; k < static_cast< int >( pairs.size() ); ++k )
                if ( ( pairs[ k ].first == th.word && pairs[ k ].second == v ) ||
                     ( pairs[ k ].first == v && pairs[ k ].second == th.word ) )
                    attempt( { ga, gb, sig( _signals.cross_prefix_index( k, n - 1 ), false ) } );
        }
    }

    // Without thresholds of the design, power-of-two thresholds stand in as
    // guards:
    // while w' < 2^b, v does not change, and once w >= 2^b (bit b set), the
    // differences of v and w are equal.
    for ( int w = 0; w < static_cast< int >( words.size() ) && _signals.thresholds().empty(); ++w )
    {
        for ( int v = 0; v < static_cast< int >( words.size() ); ++v )
        {
            if ( v == w )
                continue;

            const auto n = static_cast< int >( words[ w ].bits.size() );
            const auto m = static_cast< int >( words[ v ].bits.size() );

            for ( int b = 1; b < n; ++b )
            {
                // Bits at positions 0 .. b - 1 have weight >= 2^( n - b ).
                auto d = std::vector< literal >{};

                for ( int i = 0; i < b; ++i )
                    d.emplace_back( words[ w ].bits[ i ], false );

                attempt_arrow( d, d, { sig( _signals.prefix_index( v, m - 1 ), false ) } );
            }
        }
    }

    for ( int k = 0; k < static_cast< int >( pairs.size() ); ++k )
    {
        const auto [ w, v ] = pairs[ k ];
        const auto n = static_cast< int >( words[ w ].bits.size() );

        if ( !_signals.thresholds().empty() )
            continue;

        for ( const auto guard : { w, v } )
            for ( int b = 0; b < n; ++b )
                attempt_arrow( { literal{ words[ guard ].bits[ b ], true } }, { literal{ words[ guard ].bits[ b ], true } },
                               { sig( _signals.cross_prefix_index( k, n - 1 ), false ) } );
    }

    // Conditions learned for families at other levels.
    for ( const auto& condition : std::vector( _family_conditions ) )
        transfer_family_condition( condition, level );
}

// A relational arrow often states a fact that holds for other positions of
// its word as well (e.g. carries of a counter). Facts at a level can only be
// proven when the level below contains the corresponding facts for the same
// bits, which are otherwise learned on demand. So try the arrow shifted to
// all other positions of each word it mentions, and block those that hold.
void verifier::instantiate_templates( const cube& c, const cube& d, const cube& p, int level )
{
    for ( int w = 0; w < static_cast< int >( _signals.words().size() ); ++w )
    {
        const auto mentions = std::ranges::any_of( p.literals(), [ & ]( literal lit )
        {
            return _signals.mentions( _sig_xx.offset( lit.var() ), w );
        } );

        if ( !mentions )
            continue;

        const auto size = static_cast< int >( _signals.words()[ w ].bits.size() );

        for ( int delta = -size + 1; delta < size; ++delta )
        {
            if ( delta == 0 )
                continue;

            const auto new_c = shift_bits( c.literals(), w, delta );
            const auto new_d = shift_bits( d.literals(), w, delta );
            const auto new_p = shift_signals( p.literals(), w, delta );

            if ( !new_c || !new_d || !new_p )
                continue;

            ++_stats.templates_tried;

            if ( !excludes_identity( *new_c, *new_d, *new_p ) || has_edge( *new_c, *new_d, *new_p ) ||
                 has_middle_point( *new_c, *new_d, level, *new_p ) )
                continue;

            ++_stats.templates_blocked;
            block_arrow_at( cube{ *new_c, is_sorted }, cube{ *new_d, is_sorted }, cube{ *new_p, is_sorted }, level );
        }
    }
}

// Is
//   c /\ T( X, Y, X' ) /\ d'
// satisfiable?
bool verifier::has_edge( std::span< const literal > c, std::span< const literal > d, std::span< const literal > p,
                         bool need_model )
{
    assert( is_state_cube( c ) );
    assert( is_state_cube( d ) );

    if ( !need_model && _edge_slicer && sliced_query( *_edge_slicer, 0, c, d, p ) )
        return _last_sliced_result;

    ++_stats.full_queries;
    _answering[ 0 ] = &_one_step_solver;
    _answering_slice[ 0 ] = nullptr;

    return get_solver_for( 0 )
           .query()
           .assume( c )
           .assume( prime( d ) )
           .assume( p )
           .is_sat();
}

// Answer c /\ R /\ d' on the slice of R for the variables of d', where R is
// the relation of the slicer. Returns false if the cone is too large to be
// sliced; otherwise the result is in _last_sliced_result and the slice is
// recorded as the answering solver for the given role.
bool verifier::sliced_query( cone_slicer& slicer, int role, std::span< const literal > c,
                             std::span< const literal > d, std::span< const literal > p )
{
    auto roots = std::vector< variable >{};
    roots.reserve( d.size() + p.size() );

    for ( const auto lit : d )
        roots.push_back( prime( lit ).var() );

    for ( const auto lit : p )
        roots.push_back( lit.var() );

    auto* sl = slicer.get( roots );

    if ( sl == nullptr )
        return false;

    ++_stats.sliced_queries;

    auto builder = sl->slv.query();

    for ( const auto lit : c )
        if ( const auto local = sl->to_local( lit ); local.has_value() )
            builder.assume( *local );

    for ( const auto lit : d )
        builder.assume( *sl->to_local( prime( lit ) ) );

    for ( const auto lit : p )
        builder.assume( *sl->to_local( lit ) );

    _last_sliced_result = builder.is_sat();

#ifndef NDEBUG
    {
        // The slice must answer exactly as the full relation would.
        auto& full = role == 0 ? _one_step_solver : _two_steps_solver;
        [[maybe_unused]] const bool expected = full.query().assume( c ).assume( prime( d ) ).assume( p ).is_sat();
        assert( expected == _last_sliced_result );
    }
#endif

    _answering[ role ] = &sl->slv;
    _answering_slice[ role ] = sl;

    return true;
}

// The literals l of the given ones such that f( l ) is in the core of the
// last unsatisfiable query of the level.
std::vector< literal > verifier::answering_core( int level, std::span< const literal > literals,
                                                 const std::function< literal( literal ) >& f )
{
    if ( level > 1 )
        return _consecution_solver.get_core_mapped( literals, f );

    const auto* sl = _answering_slice[ level ];

    if ( sl == nullptr )
        return _answering[ level ]->get_core_mapped( literals, f );

    auto core = std::vector< literal >{};

    for ( const auto lit : literals )
    {
        const auto local = sl->to_local( f( lit ) );

        if ( local.has_value() && _answering[ level ]->is_in_core( *local ) )
            core.push_back( lit );
    }

    return core;
}

// The value of the variable in the model of the last satisfiable query of
// the level. For a slice, the variable must be in the slice.
bool verifier::answering_value( int level, variable var )
{
    if ( level > 1 )
        return _consecution_solver.is_true_in_model( var );

    const auto* sl = _answering_slice[ level ];

    if ( sl == nullptr )
        return _answering[ level ]->is_true_in_model( var );

    return _answering[ level ]->is_true_in_model( sl->to_local( literal{ var } )->var() );
}

// The witness of the last satisfiable edge (level 0) or middle-point
// (level >= 1) query. For sliced queries, the witness is partial: it only
// mentions variables of the slice, and every state agreeing with s on these
// variables has an edge to some state agreeing with t on them.
witness verifier::last_witness( int level )
{
    const auto* sl = level <= 1 ? _answering_slice[ level ] : nullptr;
    auto w = witness{};

    for ( int i = 0; i < _system->state_vars().size(); ++i )
    {
        const auto x = _system->state_vars().nth( i );
        const auto xp = _system->next_state_vars().nth( i );

        if ( sl == nullptr || sl->contains( x ) )
            w.s.emplace_back( x, answering_value( level, x ) );
        if ( sl == nullptr || sl->contains( xp ) )
            w.t.emplace_back( x, answering_value( level, xp ) );
    }

    return w;
}

// Is
//   c /\ TF[ level - 1 ]( X, X° ) /\ TF[ level - 1 ]( X°, X' ) /\ d'
// satisfiable?
bool verifier::has_middle_point( std::span< const literal > c, std::span< const literal > d, int level,
                                 std::span< const literal > p, bool need_model )
{
    assert( is_state_cube( c ) );
    assert( is_state_cube( d ) );
    assert( level >= 1 && level <= depth() );

    if ( level == 1 )
    {
        if ( !need_model && _two_step_slicer && sliced_query( *_two_step_slicer, 1, c, d, p ) )
            return _last_sliced_result;

        ++_stats.full_queries;
        _answering[ 1 ] = &_two_steps_solver;
        _answering_slice[ 1 ] = nullptr;
    }

    auto builder = get_solver_for( level ).query();

    builder.assume( c )
           .assume( prime( d ) )
           .assume( p );

    if ( level > 1 )
        builder.assume( activators_from( level - 1 ) );

    return builder.is_sat();
}

bool verifier::has_concrete_edge( const proof_obligation& po )
{
    assert( is_state_cube( get_s( po ).literals() ) );
    assert( is_state_cube( get_t( po ).literals() ) );

    // Most of these queries are unsatisfiable, so answer them on the slice
    // first and only ask the full solver when a model is needed.
    if ( has_edge( get_s( po ).literals(), get_t( po ).literals() ) &&
         has_edge( get_s( po ).literals(), get_t( po ).literals(), {}, true ) )
    {
        auto& entry = _cexes.get( po.handle() );
        auto& slv = get_solver_for( 0 );

        entry.reached = cube{ unprime( slv.get_model( _system->next_state_vars() ) ), is_sorted };
        entry.path = std::make_shared< const witness_node >(
            witness_node{ {}, {}, cube{ slv.get_model( _system->input_vars() ), is_sorted } } );

        return true;
    }

    return false;
}

// Is
//   s /\ T( X, Y1, X° ) /\ T( X°, Y2, X' ) /\ t'
// satisfiable? If so, record the two steps of the path in the obligation.
bool verifier::has_path_of_length_two( const proof_obligation& po )
{
    assert( is_state_cube( get_s( po ).literals() ) );
    assert( is_state_cube( get_t( po ).literals() ) );
    assert( po.level() == 1 );

    // Signal values are implied by s and t, but assuming them lets cores
    // (and hence blocked arrows) use them.
    const auto p_full = signal_values( get_s( po ).literals(), get_t( po ).literals() );

    if ( !has_middle_point( get_s( po ).literals(), get_t( po ).literals(), po.level(), p_full, true ) )
        return false;

    auto& slv = get_solver_for( po.level() );

    auto u = cube{ uncircle( slv.get_model( _middle_state_vars ) ), is_sorted };
    auto reached = cube{ unprime( slv.get_model( _system->next_state_vars() ) ), is_sorted };

    auto get_inputs = [ & ]( variable_range original_range )
    {
        return cube{ shift_literals( original_range, _system->input_vars(),
            slv.get_model( original_range ) ), is_sorted };
    };

    auto left_inputs = get_inputs( _left_input_vars );
    auto right_inputs = get_inputs( _right_input_vars );

    assert( is_state_cube( u.literals() ) );
    assert( is_input_cube( left_inputs.literals() ) );
    assert( is_input_cube( right_inputs.literals() ) );

    auto& entry = _cexes.get( po.handle() );

    entry.reached = std::move( reached );
    entry.path = std::make_shared< const witness_node >( witness_node{
        std::make_shared< const witness_node >( witness_node{ {}, {}, std::move( left_inputs ) } ),
        std::make_shared< const witness_node >( witness_node{ {}, {}, std::move( right_inputs ) } ),
        {} } );

    return true;
}

// For an obligation at level >= 2, repeatedly find a middle point u (or a
// cube of them), solve the left obligation (s, u) and then the right
// obligation from the state actually reached by the left one to t. Returns
// true if a path is found. Otherwise, the last SAT call was has_middle_point
// for the obligation and it returned false.
bool verifier::has_split_path( const proof_obligation& po )
{
    assert( is_state_cube( get_s( po ).literals() ) );
    assert( is_state_cube( get_t( po ).literals() ) );
    assert( po.level() >= 2 && po.level() <= depth() );

    const auto p_full = signal_values( get_s( po ).literals(), get_t( po ).literals() );

    // States reached by left halves whose right halves then failed. They can
    // no longer be middle points (the blocked arrow excludes them), and
    // excluding them from lifted middle points guarantees progress
    // independently of how precisely lifting handles the arrows.
    auto dead_ends = std::vector< cube >{};

    while ( has_middle_point( get_s( po ).literals(), get_t( po ).literals(), po.level(), p_full ) )
    {
        auto u = uncircle( get_solver_for( po.level() ).get_model( _middle_state_vars ) );

        if ( _options.lift_middle_points )
            u = lift_middle_point( u, get_s( po ), get_t( po ), po.level(), dead_ends );

        assert( is_state_cube( u ) );

        // Cubes are copied here, but we tried a version with cubes stored in
        // a pool and benchmarked runtimes were basically identical at the cost
        // of more convoluted code.

        const auto left = _cexes.make( get_s( po ), cube{ std::move( u ), is_sorted } );

        if ( !solve_obligation( { left, po.level() - 1 } ) )
        {
            // The middle points are not reachable from s in time; perhaps
            // they are not reachable at all.
            if ( _options.relative_induction )
                learn_invariant( _cexes.get( left ).t_state_vars.literals() );

            continue;
        }

        assert( _cexes.get( left ).reached.has_value() );

        auto mid = *_cexes.get( left ).reached;
        const auto right = _cexes.make( mid, get_t( po ) );

        if ( !solve_obligation( { right, po.level() - 1 } ) )
        {
            dead_ends.push_back( std::move( mid ) );
            continue;
        }

        assert( _cexes.get( right ).reached.has_value() );

        auto reached = *_cexes.get( right ).reached;
        auto path = std::make_shared< const witness_node >(
            witness_node{ _cexes.get( left ).path, _cexes.get( right ).path, {} } );
        auto& entry = _cexes.get( po.handle() );

        entry.reached = std::move( reached );
        entry.path = std::move( path );

        return true;
    }

    return false;
}

// Given a middle point u of
//   s /\ TF[ level - 1 ]( X, X° ) /\ TF[ level - 1 ]( X°, X' ) /\ t',
// return a subcube U of u such that no state in U is excluded as a middle
// point by an arrow alone, i.e. U conflicts with every d such that some arrow
// (c, d) at level >= level - 1 has s in c, and with every c such that some
// such arrow has t entirely in d. The cube is found greedily, without SAT
// calls. It is a heuristic: the obligation semantics do not require all
// states in U to be valid middle points.
std::vector< literal > verifier::lift_middle_point( std::span< const literal > u, const cube& s, const cube& t,
                                                    int level, std::span< const cube > dead_ends ) const
{
    assert( 2 <= level && level <= depth() );

    const auto value_of = []( std::span< const literal > cube, variable var ) -> std::optional< bool >
    {
        const auto it = std::ranges::lower_bound( cube, literal{ var, false }, cube_literal_lt );

        if ( it == cube.end() || it->var() != var )
            return {};

        return it->positive();
    };

    const auto has = [ & ]( std::span< const literal > cube, literal lit )
    {
        return value_of( cube, lit.var() ) == lit.positive();
    };

    auto lifted = std::vector< literal >{};

    // The middle points excluded by one arrow, as a conjunction of literals
    // and of disjunctions of literals (over the state variables of u).
    auto literals = std::vector< literal >{};
    auto disjunctions = std::vector< std::vector< literal > >{};

    // Words whose difference or cross signals occur in the arrow. These are
    // not translated; instead, the lifted cube keeps all bits of these words
    // from u (its states then evaluate the signals as u does).
    auto fixed_words = std::vector< int >{};
    auto fixed_vars = std::vector< variable >{};

    // The arithmetic signal literals of the arrow, with the other cube and
    // whether u is the second state of the pair. A state that agrees with u
    // on the bits one of them depends on, and which u falsifies, avoids the
    // arrow, so the lifted cube needs only these bits (not whole words).
    auto arithmetic = std::vector< literal >{};
    auto arithmetic_other = std::span< const literal >{};
    auto u_is_second = false;

    // Translate signal literals to conditions on u such that the signals
    // hold for u and *every* state of the other cube (which might be
    // partial). Returns false if no u satisfies them (the arrow then
    // excludes no middle point). For example, a positive equality on a bit
    // the other cube does not fix fails for some of its states, while a
    // negative prefix holds for all of them iff u differs from the other
    // cube on some bit of the prefix which the cube fixes. Being exact
    // matters: the region must contain every state from which the arrow
    // blocks the whole other cube, otherwise a state reached by a left half
    // whose right half was just blocked could be reached again forever.
    const auto add_signal_conditions = [ & ]( std::span< const literal > p, std::span< const literal > other )
    {
        for ( const auto lit : p )
        {
            const auto& sig = _signals.get( _sig_xx.offset( lit.var() ) );

            // Signals of pairs: the lifted cube keeps both variables from u.
            if ( sig.pair >= 0 )
            {
                const auto& bp = _signals.bit_pairs()[ sig.pair ];
                fixed_vars.push_back( bp.x );
                fixed_vars.push_back( bp.y );
                continue;
            }

            const auto& bits = _signals.words()[ sig.word ].bits;

            if ( sig.type != relational_signals::kind::equality && sig.type != relational_signals::kind::prefix )
            {
                arithmetic.push_back( lit );
                arithmetic_other = other;

                for ( const auto w : { sig.word, sig.other_word } )
                    if ( w >= 0 && std::ranges::find( fixed_words, w ) == fixed_words.end() )
                        fixed_words.push_back( w );

                continue;
            }

            if ( sig.type == relational_signals::kind::equality )
            {
                const auto v = value_of( other, bits[ sig.position ] );

                if ( !v.has_value() )
                    return false;

                literals.emplace_back( bits[ sig.position ], *v == lit.positive() );
                continue;
            }

            if ( lit.positive() )
            {
                for ( int i = 0; i <= sig.position; ++i )
                {
                    const auto v = value_of( other, bits[ i ] );

                    if ( !v.has_value() )
                        return false;

                    literals.emplace_back( bits[ i ], *v );
                }

                continue;
            }

            auto disjunction = std::vector< literal >{};

            for ( int i = 0; i <= sig.position; ++i )
                if ( const auto v = value_of( other, bits[ i ] ); v.has_value() )
                    disjunction.emplace_back( bits[ i ], !*v );

            if ( disjunction.empty() )
                return false;

            disjunctions.push_back( std::move( disjunction ) );
        }

        return true;
    };

    const auto avoid = [ & ]
    {
        // Already avoided by the lifted cube?
        for ( const auto lit : literals )
            if ( has( lifted, !lit ) )
                return;

        for ( const auto& disjunction : disjunctions )
            if ( std::ranges::all_of( disjunction, [ & ]( literal l ){ return has( lifted, !l ); } ) )
                return;

        // Otherwise use a conjunct that u falsifies, preferring literals.
        for ( const auto lit : literals )
        {
            if ( has( u, !lit ) )
            {
                insert_sorted( lifted, !lit );
                return;
            }
        }

        for ( const auto& disjunction : disjunctions )
        {
            if ( std::ranges::all_of( disjunction, [ & ]( literal l ){ return has( u, !l ); } ) )
            {
                for ( const auto l : disjunction )
                    insert_sorted( lifted, !l );
                return;
            }
        }

        // An arithmetic signal that does not hold between u and every state of
        // the other cube (false, or undetermined if the other cube is
        // partial): the arrow then excludes no state that agrees with u on
        // the bits the signal depends on, so the lifted cube keeps these.
        for ( const auto lit : arithmetic )
        {
            const auto k = _sig_xx.offset( lit.var() );
            const auto value = u_is_second ? _signals.evaluate( k, arithmetic_other, u )
                                           : _signals.evaluate( k, u, arithmetic_other );

            if ( value == lit.positive() )
                continue;

            for ( const auto [ w, from ] : _signals.dependencies( k ) )
            {
                const auto& bits = _signals.words()[ w ].bits;

                for ( auto i = static_cast< std::size_t >( from ); i < bits.size(); ++i )
                    if ( const auto v = value_of( u, bits[ i ] ); v.has_value() )
                        insert_sorted( lifted, literal{ bits[ i ], *v } );
            }

            for ( const auto var : fixed_vars )
                if ( const auto v = value_of( u, var ); v.has_value() )
                    insert_sorted( lifted, literal{ var, *v } );
            return;
        }

        if ( !fixed_words.empty() || !fixed_vars.empty() )
        {
            for ( const auto w : fixed_words )
                for ( const auto bit : _signals.words()[ w ].bits )
                    if ( const auto v = value_of( u, bit ); v.has_value() )
                        insert_sorted( lifted, literal{ bit, *v } );
            for ( const auto var : fixed_vars )
                if ( const auto v = value_of( u, var ); v.has_value() )
                    insert_sorted( lifted, literal{ var, *v } );
            return;
        }

        // u is a middle point, so it avoids the region.
        assert( false && "Middle point inside an excluded region" );
    };

    for ( int j = level - 1; j <= depth(); ++j )
    {
        for ( const auto& a : _trace_blocked_arrows[ j ] )
        {
            if ( a.c.subsumes( s ) )
            {
                literals.assign( a.d.literals().begin(), a.d.literals().end() );
                disjunctions.clear();
                fixed_words.clear();
                fixed_vars.clear();
                arithmetic.clear();
                u_is_second = true;

                if ( add_signal_conditions( a.p.literals(), s.literals() ) )
                    avoid();
            }

            if ( a.d.subsumes( t ) )
            {
                literals.assign( a.c.literals().begin(), a.c.literals().end() );
                disjunctions.clear();
                fixed_words.clear();
                fixed_vars.clear();
                arithmetic.clear();
                u_is_second = false;

                if ( add_signal_conditions( a.p.literals(), t.literals() ) )
                    avoid();
            }
        }
    }

    // Arrows handled above already exclude dead ends, unless they contain
    // signals that are not translated.
    for ( const auto& dead : dead_ends )
    {
        if ( !intersects_sorted( lifted, dead.literals() ) )
            continue;

        // u is a middle point, while a dead end is not, so they differ.
        const auto differing = find_conflict_sorted( u, dead.literals() );
        assert( differing.has_value() );

        if ( differing.has_value() )
            insert_sorted( lifted, *differing );
    }

    return lifted;
}

auto verifier::generalize_blocked_arrow( std::span< const literal > s, std::span< const literal > t,
                                         std::span< const literal > p_full, int level )
    -> std::tuple< std::vector< literal >, std::vector< literal >, std::vector< literal >, int >
{
    assert( 1 <= level && level <= depth() );
    assert( is_state_cube( s ) );
    assert( is_state_cube( t ) );
    // CONTRACT: The previous SAT call was has_middle_point (with the
    //           signals p_full) and it returned false.

    auto [ c, d, p, block_at ] = generalize_from_core( s, t, p_full, level );

    const auto on_word_bits = [ & ]( int w )
    {
        return [ this, w ]( literal lit )
        {
            const auto& bits = _signals.words()[ w ].bits;
            return std::ranges::find( bits, lit.var() ) != bits.end();
        };
    };

    // Relations between words: replace the bits of two words in c and d by
    // their differences and the equalities of the differences.
    for ( const auto& [ w, v ] : _signals.pairs() )
    {
        const auto on_w = on_word_bits( w );
        const auto on_v = on_word_bits( v );

        if ( std::ranges::none_of( c, on_w ) && std::ranges::none_of( d, on_w ) &&
             std::ranges::none_of( c, on_v ) && std::ranges::none_of( d, on_v ) )
            continue;

        auto new_c = c;
        auto new_d = d;
        auto new_p = p;

        std::erase_if( new_c, [ & ]( literal lit ){ return on_w( lit ) || on_v( lit ); } );
        std::erase_if( new_d, [ & ]( literal lit ){ return on_w( lit ) || on_v( lit ); } );

        for ( const auto lit : p_full )
        {
            const auto k = _sig_xx.offset( lit.var() );
            const auto type = _signals.get( k ).type;
            const auto difference_of_pair = type == relational_signals::kind::difference &&
                                            ( _signals.of_word( k, w ) || _signals.of_word( k, v ) );
            const auto cross_of_pair = ( type == relational_signals::kind::cross_equality ||
                                         type == relational_signals::kind::cross_prefix ) &&
                                       _signals.get( k ).word == w && _signals.get( k ).other_word == v;

            if ( difference_of_pair || cross_of_pair )
                insert_sorted( new_p, lit );
        }

        if ( excludes_identity( new_c, new_d, new_p ) && !has_edge( new_c, new_d, new_p ) &&
             !has_middle_point( new_c, new_d, level, new_p ) )
        {
            ++_stats.cross_abstractions;
            std::tie( c, d, p, block_at ) = generalize_from_core( new_c, new_d, new_p, level );
        }
    }

    // Try to replace the bits of each word in c and d by the word's signals:
    // cores rarely contain signals, since they are implied by the bits.
    auto single_bit_attempts = 0;

    for ( int w = 0; w < static_cast< int >( _signals.words().size() ); ++w )
    {
        const auto& bits = _signals.words()[ w ].bits;
        const auto on_word = on_word_bits( w );
        const auto signal_on_word = [ & ]( literal lit ){ return _signals.of_word( _sig_xx.offset( lit.var() ), w ); };
        const auto signal_of_kind = [ & ]( literal lit, relational_signals::kind type )
        {
            return signal_on_word( lit ) && _signals.get( _sig_xx.offset( lit.var() ) ).type == type;
        };

        if ( std::ranges::none_of( c, on_word ) && std::ranges::none_of( d, on_word ) )
            continue;

        // A single bit is abstracted only if c and d fix it to the same value
        // (then "the bit does not change" replaces both), for a bounded
        // number of bits per arrow (systems without words have many).
        if ( bits.size() == 1 )
        {
            const auto in_c = std::ranges::find_if( c, on_word );
            const auto in_d = std::ranges::find_if( d, on_word );

            if ( in_c == c.end() || in_d == d.end() || *in_c != *in_d || ++single_bit_attempts > 16 )
                continue;
        }

        auto new_c = c;
        auto new_d = d;

        std::erase_if( new_c, on_word );
        std::erase_if( new_d, on_word );

        const auto blocks = [ & ]( const std::vector< literal >& new_p )
        {
            return excludes_identity( new_c, new_d, new_p ) && !has_edge( new_c, new_d, new_p ) &&
                   !has_middle_point( new_c, new_d, level, new_p );
        };

        // The values of the signals of the word: in p_full, except for
        // single-bit words, whose signals are evaluated here.
        auto word_values = std::vector< literal >{};

        if ( bits.size() == 1 )
        {
            for ( const auto k : { _signals.equality_index( w, 0 ), _signals.prefix_index( w, 0 ) } )
                if ( const auto v = _signals.evaluate( k, s, t ); v.has_value() )
                    insert_sorted( word_values, literal{ _sig_xx.nth( k ), *v } );
        }

        const auto& values = bits.size() == 1 ? word_values : p_full;

        // The value of the equality of the bit at the position.
        const auto equal_at = [ & ]( int position ) -> std::optional< bool >
        {
            const auto var = _sig_xx.nth( _signals.equality_index( w, position ) );
            const auto it = std::ranges::lower_bound( values, literal{ var, false }, cube_literal_lt );

            if ( it == values.end() || it->var() != var )
                return {};

            return it->positive();
        };

        // First, facts about the difference of the word alone (e.g. a
        // counter increases by less than 2^k within 2^k steps).
        auto abstracted = false;
        auto base_p = p;
        std::erase_if( base_p, signal_on_word );

        if ( _signals.has_differences() )
        {
            auto new_p = base_p;

            for ( const auto lit : p_full )
                if ( signal_of_kind( lit, relational_signals::kind::difference ) )
                    insert_sorted( new_p, lit );

            if ( blocks( new_p ) )
            {
                ++_stats.difference_abstractions;
                std::tie( c, d, p, block_at ) = generalize_from_core( new_c, new_d, new_p, level );
                continue;
            }
        }

        // Then, facts about adjacent bits, "bit i changes while the next
        // less significant bit i + 1 does not". For counters, these imply the
        // facts about non-adjacent bits by chaining, so a linear number of
        // them suffices, while arbitrary pairs would need a quadratic one.

        for ( int i = 0; i + 1 < static_cast< int >( bits.size() ) && !abstracted; ++i )
        {
            if ( equal_at( i ) != false || equal_at( i + 1 ) != true )
                continue;

            const auto next_equal = literal{ _sig_xx.nth( _signals.equality_index( w, i + 1 ) ), true };

            // Direction-free: bit i changes, bit i + 1 does not.
            auto new_p = base_p;
            insert_sorted( new_p, literal{ _sig_xx.nth( _signals.equality_index( w, i ) ), false } );
            insert_sorted( new_p, next_equal );

            if ( blocks( new_p ) )
            {
                ++_stats.adjacent_abstractions;
                std::tie( c, d, p, block_at ) = generalize_from_core( new_c, new_d, new_p, level );
                abstracted = true;
                break;
            }

            // Directional: bit i changes from its value in s to its value
            // in t, bit i + 1 does not (e.g. a counter can set a bit only
            // by a carry, but a reset can clear it).
            const auto from = std::ranges::find_if( s, [ & ]( literal l ){ return l.var() == bits[ i ]; } );
            const auto to = std::ranges::find_if( t, [ & ]( literal l ){ return l.var() == bits[ i ]; } );

            if ( from == s.end() || to == t.end() )
                continue;

            auto dir_c = new_c;
            auto dir_d = new_d;
            insert_sorted( dir_c, *from );
            insert_sorted( dir_d, *to );

            auto dir_p = base_p;
            insert_sorted( dir_p, next_equal );

            if ( excludes_identity( dir_c, dir_d, dir_p ) && !has_edge( dir_c, dir_d, dir_p ) &&
                 !has_middle_point( dir_c, dir_d, level, dir_p ) )
            {
                ++_stats.adjacent_abstractions;
                std::tie( c, d, p, block_at ) = generalize_from_core( dir_c, dir_d, dir_p, level );
                abstracted = true;
            }
        }

        if ( abstracted )
            continue;

        // Otherwise, all the equalities and prefixes of the word.
        auto new_p = p;

        for ( const auto lit : values )
            if ( signal_of_kind( lit, relational_signals::kind::equality ) ||
                 signal_of_kind( lit, relational_signals::kind::prefix ) )
                insert_sorted( new_p, lit );

        if ( blocks( new_p ) )
        {
            ++_stats.word_abstractions;
            std::tie( c, d, p, block_at ) = generalize_from_core( new_c, new_d, new_p, level );
        }
    }

    auto original_c = c;
    auto original_d = d;
    auto original_p = p;

    std::ranges::shuffle( original_c, _random );
    std::ranges::shuffle( original_d, _random );
    std::ranges::shuffle( original_p, _random );

    const auto try_drop = [ & ]( std::vector< literal >& drop_from, literal lit )
    {
        if ( const auto erased = std::erase( drop_from, lit ); erased == 0 )
            return;

        if ( !excludes_identity( c, d, p ) || has_edge( c, d, p ) || has_middle_point( c, d, level, p ) )
            insert_sorted( drop_from, lit );
        else
            std::tie( c, d, p, block_at ) = generalize_from_core( c, d, p, level );
    };

    // Bits are dropped before signals, so that arrows which can be expressed
    // by signals end up so.
    for ( const auto lit : original_c )
        try_drop( c, lit );

    for ( const auto lit : original_d )
        try_drop( d, lit );

    for ( const auto lit : original_p )
        try_drop( p, lit );

    // TODO: Try to raise the level.

    return { std::move( c ), std::move( d ), std::move( p ), level };
}

auto verifier::generalize_from_core( std::span< const literal > s, std::span< const literal > t,
                                     std::span< const literal > p_full, int level )
        -> std::tuple< std::vector< literal >, std::vector< literal >, std::vector< literal >, int >
{
    // We know that:
    // - s /\ TF[ 0 ] /\ t' /\ p_full is unsatisfiable, i.e.
    //   - (s, t, p_full) contains no identity pair,
    //   - s /\ T( X, X' ) /\ t' /\ p_full is unsatisfiable, and
    // - s /\ TF[ k - 1 ]( X, X° ) /\ TF[ k - 1 ]( X°, X' ) /\ t' /\ p_full
    //   is unsatisfiable (and this was the last call, where k = level).
    // We need to produce subcubes c of s, d of t and p of p_full such that
    // the previous formulae are still unsatisfiable when they are
    // substituted for s, t and p_full.

    assert( 1 <= level && level <= depth() );
    assert( is_state_cube( s ) );
    assert( is_state_cube( t ) );
    // CONTRACT: The previous SAT call was has_middle_point and it
    //           returned false.

    auto c = answering_core( level, s, []( literal lit ){ return lit; } );
    auto d = answering_core( level, t, [ & ]( literal lit ){ return prime( lit ); } );
    auto p = answering_core( level, p_full, []( literal lit ){ return lit; } );

    // Cores ensure that
    //   c /\ TF[ k - 1 ]( X, X° ) /\ TF[ k - 1 ]( X°, X' ) /\ d' /\ p
    // is unsatisfiable. We now need to make sure that
    //   1. No pair (x, x) satisfies the arrow,
    //   2. No state in c can reach a state in d in one step (respecting p).

    // Let us first ensure that c /\ T( X, Y, X' ) /\ d' /\ p is
    // unsatisfiable. All the cubes are sorted, since they follow the order
    // of s, t and p_full.

    assert( std::ranges::is_sorted( c, cube_literal_lt ) );
    assert( std::ranges::is_sorted( d, cube_literal_lt ) );
    assert( std::ranges::is_sorted( p, cube_literal_lt ) );

    while ( has_edge( c, d, p ) )
    {
        // The edge found, partial if the query was answered on a slice.
        auto w = last_witness( 0 );

        // Small experiments suggest that preference for adding to c is a more
        // performant strategy than preferring d (or tossing a coin). There
        // are, however, some benchmarks where that is not the case, but we
        // know of no heuristic that would choose this dynamically and more
        // intelligently.

        if ( const auto c_conflict = find_conflict_sorted( s, w.s ); c_conflict.has_value() )
        {
            insert_sorted( c, *c_conflict );
            continue;
        }

        if ( const auto d_conflict = find_conflict_sorted( t, w.t ); d_conflict.has_value() )
        {
            insert_sorted( d, *d_conflict );
            continue;
        }

        if ( const auto p_conflict = signal_conflict( p_full, p, w ); p_conflict.has_value() )
        {
            insert_sorted( p, *p_conflict );
            continue;
        }

        // A partial edge (from a slice) need not determine a conflict
        // literal, since the conflict might be on a variable outside the
        // slice. Ask the full solver for a complete edge then. Since s does
        // not reach t in one step, the complete edge differs from s or t.
        assert( w.s.size() < static_cast< std::size_t >( _system->state_vars().size() ) );
        ++_stats.partial_edge_misses;

        [[maybe_unused]] const bool sat = has_edge( c, d, p, true );
        assert( sat );

        w = last_witness( 0 );

        if ( const auto c_conflict = find_conflict_sorted( s, w.s ); c_conflict.has_value() )
            insert_sorted( c, *c_conflict );
        else if ( const auto d_conflict = find_conflict_sorted( t, w.t ); d_conflict.has_value() )
            insert_sorted( d, *d_conflict );
        else if ( const auto p_conflict = signal_conflict( p_full, p, w ); p_conflict.has_value() )
            insert_sorted( p, *p_conflict );
        else
        {
            // s and t need not be complete (e.g. after word abstraction), and
            // the edge differs from them in nothing determined: fall back to
            // the whole of them, which has no edge.
            c.assign( s.begin(), s.end() );
            d.assign( t.begin(), t.end() );
            p.assign( p_full.begin(), p_full.end() );
            break;
        }
    }

    // Now, we only need to ensure that the arrow excludes identity pairs.

    if ( !excludes_identity( c, d, p ) )
    {
        // A negative signal literal does so on its own. Otherwise, we need to
        // make sure that there is a literal that occurs in different
        // polarities in c and d (a conflict literal). If the original s has
        // an empty intersection with d, there is a conflict literal which we
        // can add to c to restore the conflict with d. The case of
        // non-intersecting c and t is symmetric. Finally, it might be the
        // case that neither s and d nor c and t are in conflict. However, we
        // know that the original cubes s and t definitely are in conflict,
        // otherwise they wouldn't be blocked (and therefore generalized),
        // since (s, t) would contain an identity arrow.

        if ( const auto breaker = identity_breaker( p_full ); breaker.has_value() )
        {
            insert_sorted( p, *breaker );
        }
        else if ( const auto diff1 = find_conflict_sorted( s, d ); diff1.has_value() )
        {
            insert_sorted( c, *diff1 );
        }
        else if ( const auto diff2 = find_conflict_sorted( c, t ); diff2.has_value() )
        {
            insert_sorted( d, !*diff2 );
        }
        else if ( const auto diff3 = find_conflict_sorted( s, t ); diff3.has_value() )
        {
            insert_sorted( c, *diff3 );
            insert_sorted( d, !*diff3 );
        }
        else
        {
            // (s, t, p_full) excludes identity pairs only by signals that do
            // so together (e.g. a threshold reached in just one state), so
            // keep all of them.
            p.assign( p_full.begin(), p_full.end() );
        }
    }

    assert( excludes_identity( c, d, p ) );
    assert( !has_edge( c, d, p ) );

    // The formula
    //   c /\ TF[ k - 1 ]( X, X° ) /\ TF[ k - 1 ]( X°, X' ) /\ d' /\ p
    // must still be unsatisfiable.

    assert( !has_middle_point( c, d, level, p ) );

    return { std::move( c ), std::move( d ), std::move( p ), level };
}

// The signals of ( X, X' ) determined by the cubes s and t.
std::vector< literal > verifier::signal_values( std::span< const literal > s, std::span< const literal > t ) const
{
    if ( _signals.empty() )
        return {};

    // Signals of single-bit words are left out: they are numerous on systems
    // without words, and only the word abstraction of generalization uses
    // them (evaluating them itself).
    auto values = _signals.evaluate_all( _sig_xx, s, t );

    // Signals of pairs not yet learned are undefined.
    std::erase_if( values, [ & ]( literal lit ){ return !signal_active( _sig_xx.offset( lit.var() ) ); } );

    std::erase_if( values, [ & ]( literal lit )
    {
        const auto& sig = _signals.get( _sig_xx.offset( lit.var() ) );
        return sig.pair < 0 && sig.other_word < 0 && sig.threshold < 0 && _signals.words()[ sig.word ].bits.size() == 1;
    } );

    return values;
}

// Is the signal literal false for every pair ( x, x )? Under X' = X,
// equalities and prefixes (also of differences) are true while differences
// and borrows are false.
bool verifier::false_under_identity( literal lit ) const
{
    const auto type = _signals.get( _sig_xx.offset( lit.var() ) ).type;

    // Signals of thresholds and pairs depend on the state itself.
    if ( _signals.get( _sig_xx.offset( lit.var() ) ).threshold >= 0 || _signals.get( _sig_xx.offset( lit.var() ) ).pair >= 0 )
        return false;

    const auto true_under_identity = type != relational_signals::kind::difference &&
                                     type != relational_signals::kind::borrow;

    return lit.positive() != true_under_identity;
}

// Does every pair satisfying c /\ d' /\ p consist of two different states?
// Under X' = X, equalities and prefixes (also of differences) are true while
// differences and borrows are false, so this holds iff c and d conflict or p
// contains a literal which is false under X' = X.
bool verifier::excludes_identity( std::span< const literal > c, std::span< const literal > d,
                                  std::span< const literal > p ) const
{
    if ( !intersects_sorted( c, d ) )
        return true;

    if ( std::ranges::any_of( p, [ & ]( literal lit ){ return false_under_identity( lit ); } ) )
        return true;

    // A threshold reached in one state of the pair but not in the other.
    for ( int t = 0; t < static_cast< int >( _signals.thresholds().size() ); ++t )
    {
        const auto ga = literal{ _sig_xx.nth( _signals.at_least_a_index( t ) ) };
        const auto gb = literal{ _sig_xx.nth( _signals.at_least_b_index( t ) ) };
        const auto in_p = [ & ]( literal l ){ return std::ranges::binary_search( p, l, cube_literal_lt ); };

        if ( ( in_p( ga ) && in_p( !gb ) ) || ( in_p( !ga ) && in_p( gb ) ) )
            return true;
    }

    return false;
}

// A literal of p_full, not yet in p, which the (partial) witness falsifies.
std::optional< literal > verifier::signal_conflict( std::span< const literal > p_full, std::span< const literal > p,
                                                    const witness& w ) const
{
    for ( const auto lit : p_full )
    {
        if ( std::ranges::binary_search( p, lit, cube_literal_lt ) )
            continue;

        const auto value = _signals.evaluate( _sig_xx.offset( lit.var() ), w.s, w.t );

        if ( value.has_value() && *value != lit.positive() )
            return lit;
    }

    return {};
}

// A negative literal of p_full, which excludes identity pairs on its own.
// Prefers inequality of a whole word (the most general one).
std::optional< literal > verifier::identity_breaker( std::span< const literal > p_full ) const
{
    auto best = std::optional< literal >{};
    auto best_score = -1;

    for ( const auto lit : p_full )
    {
        const auto& sig = _signals.get( _sig_xx.offset( lit.var() ) );

        // Only literals that are false under X' = X qualify.
        if ( !false_under_identity( lit ) )
            continue;

        // Prefer inequality of a whole word, then other equality and prefix
        // signals, then difference and cross signals.
        auto score = sig.position;

        if ( sig.type == relational_signals::kind::prefix )
            score += 2 << 20;
        else if ( sig.type == relational_signals::kind::equality )
            score += 1 << 20;

        if ( score > best_score )
        {
            best = lit;
            best_score = score;
        }
    }

    return best;
}

void verifier::block_arrow_at( cube c, cube d, cube p, int level, int start_from /* = 1 */ )
{
    if ( !_pair_groups.empty() )
        note_arrow( c.literals(), d.literals(), p.literals() );

    // A literal of variable 0 would end the blocking clause early in the
    // solver (and block too much), so refuse it in all builds.
    for ( const auto* part : { &c, &d, &p } )
    {
        if ( std::ranges::any_of( part->literals(), []( literal l ){ return l.var().id() == 0; } ) )
        {
            std::fprintf( stderr, "pdrtpa: internal error: invalid literal in a blocked arrow\n" );
            std::abort();
        }
    }

    // Optional check (environment variable PDRTPA_CHECK_ARROWS): the arrow
    // must be relative, i.e. exclude identity pairs, one-step edges and
    // middle points of the level below.
    static const auto check_arrows = std::getenv( "PDRTPA_CHECK_ARROWS" ) != nullptr;

    if ( check_arrows )
    {
        const auto identity = !excludes_identity( c.literals(), d.literals(), p.literals() );
        const auto edge = has_edge( c.literals(), d.literals(), p.literals(), true );
        const auto middle = has_middle_point( c.literals(), d.literals(), level, p.literals(), true );

        if ( identity || edge || middle )
        {
            std::fprintf( stderr, "Arrow at level %d is not relative (identity %d, edge %d, middle point %d): c = %s, d = %s\n",
                          level, identity, edge, middle, c.to_string().c_str(), d.to_string().c_str() );
            std::abort();
        }
    }

    assert( 1 <= level && level <= depth() );
    assert( 1 <= start_from && start_from <= level );
    assert( is_state_cube( c.literals() ) );
    assert( is_state_cube( d.literals() ) );

    for ( int k = start_from; k <= level; ++k )
    {
        auto& arrows = _trace_blocked_arrows[ k ];

        for ( std::size_t i = 0; i < arrows.size(); )
        {
            const auto& other = arrows[ i ];

            assert( is_state_cube( other.c.literals() ) );
            assert( is_state_cube( other.d.literals() ) );

            if ( c.subsumes( other.c ) && d.subsumes( other.d ) && p.subsumes( other.p ) )
            {
                arrows[ i ] = arrows.back();
                arrows.pop_back();
            }
            else
                ++i;
        }
    }

    assert( level < _trace_blocked_arrows.size() );
    assert( level < _trace_activators.size() );

    const auto v = _trace_activators[ level ].var();

    // The negation of the conjunction of the parts, activated by v.
    const auto blocking_clause = [ & ]( std::initializer_list< std::vector< literal > > parts )
    {
        auto clause = std::vector< literal >{};

        for ( const auto& part : parts )
            for ( const auto lit : part )
                clause.push_back( !lit );

        return cnf_formula::clause( clause ).activate( v );
    };

    const auto& cl = c.literals();
    const auto& pl = p.literals();

    _error_solver.assert_formula( blocking_clause( { cl, prime( d.literals() ), pl } ) );
    _consecution_solver.assert_formula( blocking_clause( { cl, circle( d.literals() ),
        shift_literals( _sig_xx, _sig_xm, pl ) } ) );
    _consecution_solver.assert_formula( blocking_clause( { prime( d.literals() ), circle( cl ),
        shift_literals( _sig_xx, _sig_mx, pl ) } ) );

    if ( !pl.empty() )
        ++_stats.relational_arrows;

#ifndef NDEBUG
    {
        // The frames exclude the arrow in all copies.
        const auto left = _consecution_solver.query().assume( activators_from( level ) ).assume( cl )
            .assume( circle( d.literals() ) ).assume( shift_literals( _sig_xx, _sig_xm, pl ) ).is_sat();
        const auto right = _consecution_solver.query().assume( activators_from( level ) ).assume( circle( cl ) )
            .assume( prime( d.literals() ) ).assume( shift_literals( _sig_xx, _sig_mx, pl ) ).is_sat();
        const auto error = _error_solver.query().assume( activators_from( level ) ).assume( cl )
            .assume( prime( d.literals() ) ).assume( pl ).is_sat();
        assert( !left && !right && !error );
    }
#endif

    _trace_blocked_arrows[ level ].push_back( arrow{ std::move( c ), std::move( d ), std::move( p ) } );
}

std::vector< std::vector< literal > > verifier::build_counterexample( cex_handle root )
{
    auto inputs = std::vector< std::vector< literal > >{};

    const auto add_row = [ & ]( const cube& in )
    {
        auto row = std::vector< literal >{};
        row.reserve( _system->input_vars().size() );

        // If a variable doesn't appear in any literal, its value is not
        // important, so we might as well just make it false.
        for ( const auto var : _system->input_vars() )
            row.push_back( in.find( var ).value_or( literal{ var, false } ) );

        inputs.emplace_back( std::move( row ) );
    };

    std::function< void( const witness_node* ) > visit = [ & ]( const witness_node* node )
    {
        if ( node == nullptr )
            return;

        visit( node->left.get() );
        visit( node->right.get() );

        if ( node->inputs.has_value() )
            add_row( *node->inputs );
    };

    const auto& entry = _cexes.get( root );

    _cex_initial_state = entry.s_state_vars.literals();

    // The root starts after the prefix of init_steps steps.
    if ( _options.init_steps > 0 )
    {
        _cex_initial_state = _prefix_initial;

        for ( const auto& row : _prefix_rows )
            add_row( cube{ row, is_sorted } );
    }

    assert( entry.path );
    visit( entry.path.get() );

    if ( entry.input_vars.has_value() )
        add_row( *entry.input_vars );

    return inputs;
}

void verifier::log_stats() const
{
    logger::log_line_loud( "Reachability cache: {} facts, {} hits", _stats.cache_facts, _stats.cache_hits );
    logger::log_line_loud( "Queries: {} sliced, {} full", _stats.sliced_queries, _stats.full_queries );

    for ( const auto* slicer : { _edge_slicer.get(), _two_step_slicer.get() } )
    {
        if ( slicer != nullptr )
            logger::log_line_loud( "Slicer ({} clauses): {} slices built, {} too large, {} reused, {:.2f}s building",
                slicer->num_clauses(), slicer->stats.builds, slicer->stats.too_large, slicer->stats.hits,
                slicer->stats.build_time );
    }

    logger::log_line_loud( "Partial edges without a conflict literal: {}", _stats.partial_edge_misses );

    if ( !_signals.empty() )
        logger::log_line_loud( "Signals: {} per pair, {} relational arrows blocked, {} adjacent and {} word abstractions, "
            "{} of {} templates blocked, {} difference and {} cross abstractions", _signals.size(),
            _stats.relational_arrows, _stats.adjacent_abstractions, _stats.word_abstractions,
            _stats.templates_blocked, _stats.templates_tried, _stats.difference_abstractions,
            _stats.cross_abstractions );
        logger::log_line_loud( "Families: {} of {} blocked", _stats.families_blocked, _stats.families_tried );
    logger::log_line_loud( "BMC: {} queries, {} paths, {:.2f} s ({:.2f} s first queries, {} generalization queries); "
                           "seeding {:.2f} s, propagation {:.2f} s", _stats.bmc_queries, _stats.bmc_paths, _stats.bmc_time,
                           _stats.bmc_first_time, _stats.bmc_generalization_queries, _stats.seed_time, _stats.propagate_time );
    if ( !_pair_groups.empty() )
        logger::log_line_loud( "Lazy pairs: {} of {} learned", _stats.pairs_activated, _pair_groups.size() );
    if ( _options.ternary_lift )
        logger::log_line_loud( "Ternary lifting: {} facts ({} literals removed), {} hits", _stats.lifted_facts,
                               _stats.lifted_literals, _stats.lifted_hits );
    logger::log_line_loud( "Family arrows: {} ({} transferred), invariant: {} lemmas of {} tries", _stats.family_arrows,
                           _stats.family_transfers, _stats.invariant_lemmas, _stats.invariant_tries );
    logger::log_line_loud( "Completion splits: {}", _stats.completion_splits );
}

// Returns true if the system has been proven safe by finding an invariant.
bool verifier::propagate()
{
    struct timer
    {
        double& total;
        std::chrono::steady_clock::time_point start;
        ~timer() { total += std::chrono::duration< double >( std::chrono::steady_clock::now() - start ).count(); }
    } phase_timer{ _stats.propagate_time, std::chrono::steady_clock::now() };

    logger::log_line_debug( "Propagating to level {}", depth() );

    assert( depth() < _trace_blocked_arrows.size() );
    assert( _trace_blocked_arrows[ depth() ].empty() );

    // If
    //   c /\ TF[ k - 1 ]( X, X° ) /\ TF[ k - 1 ]( X°, X' ) /\ d'
    // is unsatisfiable, we can push (c, d') to TF[ k ].

    for ( int i = 1; i < depth(); ++i )
    {
        // The copy is done since the _trace_blocked_arrows[ i ] will be changed
        // during the forthcoming iteration.
        const auto arrows = _trace_blocked_arrows[ i ];

        for ( const auto& a : arrows )
        {
            if ( !has_middle_point( a.c.literals(), a.d.literals(), i + 1, a.p.literals() ) )
            {
                auto [ gen_c, gen_d, gen_p, gen_level ] =
                    generalize_from_core( a.c.literals(), a.d.literals(), a.p.literals(), i + 1 );
                block_arrow_at( cube{ std::move( gen_c ), is_sorted }, cube{ std::move( gen_d ), is_sorted },
                                cube{ std::move( gen_p ), is_sorted }, gen_level, i );
            }
        }

        // An empty level i means TF[ i ] = TF[ i + 1 ] and thus that TF[ i ]
        // is transitive, since every arrow above level i is excluded by the
        // composition of the level below (all arrows are relative).
        // The error must also be unreachable with TF[ i ], which was checked
        // up to _checked_level (with root slack, one below the previous depth).
        if ( _trace_blocked_arrows[ i ].empty() && i <= _checked_level )
        {
            _converged_level = i;
            return true;
        }
    }

    log_trace_content();

    return false;
}

void verifier::log_trace_content() const
{
    auto line = std::format( "{}:", depth() );

    for ( int i = 1; i <= depth(); ++i )
    {
        const auto& arrows = _trace_blocked_arrows[ i ];

        if ( _signals.empty() )
            line += std::format( " {}", arrows.size() );
        else
            line += std::format( " {}({})", arrows.size(),
                std::ranges::count_if( arrows, []( const arrow& a ){ return !a.p.literals().empty(); } ) );
    }

    logger::log_line_loud( "{}", line );

    log_stats();
}

// Returns true if cube contains only state variables. Used for assertions
// only.
bool verifier::is_state_cube( std::span< const literal > literals ) const
{
    const auto is_state_var = [ & ]( variable var )
    {
        const auto [ type, _ ] = _system->get_var_info( var );
        return type == var_type::state;
    };

    return std::ranges::all_of( literals, [ & ]( literal lit ){ return is_state_var( lit.var() ); } );
}

bool verifier::is_input_cube( std::span< const literal > literals ) const
{
    const auto is_input_var = [ & ]( variable var )
    {
        const auto [ type, _ ] = _system->get_var_info( var );
        return type == var_type::input;
    };

    return std::ranges::all_of( literals, [ & ]( literal lit ){ return is_input_var( lit.var() ); } );
}
