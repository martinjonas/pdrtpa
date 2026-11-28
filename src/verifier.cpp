#include "verifier.hpp"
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

    _error_solver.assert_formula( _system->init() );
    _error_solver.assert_formula( next_state_error );

    _one_step_solver.assert_formula( _system->trans() );

    _two_steps_solver.assert_formula( _left_trans );
    _two_steps_solver.assert_formula( _right_trans );
}

auto verifier::check() -> result_t
{
    if ( auto res = check_trivial_cases(); res.has_value() )
        return res;

    logger::log_line_debug( "Beginning main loop" );

    push_frame();

    while ( true )
    {
        if ( const auto cex = get_error_cex(); cex.has_value() )
        {
            if ( solve_obligation( { *cex, depth() } ) )
                return build_counterexample( *cex );
        }
        else
        {
            push_frame();

            if ( propagate() )
                return {};
        }

        _cexes.clear();
    }
}

// Check that there are no counterexamples of size 0, resp. 1
auto verifier::check_trivial_cases() -> result_t
{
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
        .assume( activators_from( depth() ) )
        .is_sat() )
    {
        return _cexes.make( cube{ _error_solver.get_model( _system->state_vars() ), is_sorted },
                            cube{ unprime( _error_solver.get_model( _system->next_state_vars() ) ), is_sorted },
                            cube{ _error_solver.get_model( _system->input_vars() ), is_sorted } );
    }

    return {};
}

// Returns true if a counterexample is found. Main loop then knows that
// the counterexample is rooted in starting_po.
bool verifier::solve_obligation( const proof_obligation& po )
{
    assert( 0 <= po.level() && po.level() <= depth() );

    // We need to first check if s /\ TF[ 0 ] /\ t' is satisfiable,
    // where TF[ 0 ] = id \/ T.

    if ( get_s( po ).literals() == get_t( po ).literals() )
        return true;

    if ( has_concrete_edge( po ) )
        return true;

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
    else
    {
        // s /\ TF[ k - 1 ]( X, X° ) /\ TF[ k - 1 ]( X°, X' ) /\ t'

        auto pair = split_obligation( po );

        while ( pair.has_value() )
        {
            const auto& [ left, right ] = *pair;

            if ( solve_obligation( left ) && solve_obligation( right ) )
                return true;

            pair = split_obligation( po );
        }
    }

    auto [ c_vec, d_vec, block_at ] =
        generalize_blocked_arrow( get_s( po ).literals(), get_t( po ).literals(), po.level() );

    auto c = cube{ std::move( c_vec ), is_sorted };
    auto d = cube{ std::move( d_vec ), is_sorted };

    logger::log_line_debug( "{}: c = {}", po.level(), c.to_string() );
    logger::log_line_debug( "{}  d = {}", std::string( std::to_string( po.level() ).size(), ' '), d.to_string() );

    block_arrow_at( std::move( c ), std::move( d ), block_at );

    return false;
}

// Is
//   c /\ T( X, Y, X' ) /\ d'
// satisfiable?
bool verifier::has_edge( std::span< const literal > c, std::span< const literal > d )
{
    assert( is_state_cube( c ) );
    assert( is_state_cube( d ) );

    return get_solver_for( 0 )
           .query()
           .assume( c )
           .assume( prime( d ) )
           .is_sat();
}

// Is
//   c /\ TF[ level - 1 ]( X, X° ) /\ TF[ level - 1 ]( X°, X' ) /\ d'
// satisfiable?
bool verifier::has_middle_point( std::span< const literal > c, std::span< const literal > d, int level )
{
    assert( is_state_cube( c ) );
    assert( is_state_cube( d ) );
    assert( level >= 1 && level <= depth() );

    auto builder = get_solver_for( level ).query();

    builder.assume( c )
           .assume( prime( d ) );

    if ( level > 1 )
        builder.assume( activators_from( level - 1 ) );

    return builder.is_sat();
}

bool verifier::has_concrete_edge( const proof_obligation& po )
{
    assert( is_state_cube( get_s( po ).literals() ) );
    assert( is_state_cube( get_t( po ).literals() ) );

    if ( has_edge( get_s( po ).literals(), get_t( po ).literals() ) )
    {
        assert( !get_inputs( po ).has_value() );
        _cexes.get( po.handle() ).input_vars = cube{ get_solver_for( 0 ).get_model( _system->input_vars() ), is_sorted };

        return true;
    }

    return false;
}

auto verifier::split_path( const proof_obligation& po )
    -> std::optional< std::pair< cex_handle, cex_handle > >
{
    assert( is_state_cube( get_s( po ).literals() ) );
    assert( is_state_cube( get_t( po ).literals() ) );
    assert( po.level() >= 1 && po.level() <= depth() ); // Level 0 cannot be split.

    if ( has_middle_point( get_s( po ).literals(), get_t( po ).literals(), po.level() ) )
    {
        auto u = cube{ uncircle( get_solver_for( po.level() ).get_model( _middle_state_vars ) ), is_sorted };

        assert( is_state_cube( u.literals() ) );

        auto left_inputs = std::optional< cube >{};
        auto right_inputs = std::optional< cube >{};

        if ( po.level() == 1 )
        {
            auto get_inputs = [ & ]( variable_range original_range )
            {
                return cube{ shift_literals( original_range, _system->input_vars(),
                    get_solver_for( po.level() ).get_model( original_range ) ), is_sorted };
            };

            left_inputs = get_inputs( _left_input_vars );
            right_inputs = get_inputs( _right_input_vars );

            assert( is_input_cube( left_inputs->literals() ) );
            assert( is_input_cube( right_inputs->literals() ) );
        }

        // Cubes are copied here, but we tried a version with cubes stored in
        // a pool and benchmarked runtimes were basically identical at the cost
        // of more convoluted code.

        const auto left = _cexes.make( get_s( po ), u, std::move( left_inputs ) );
        const auto right = _cexes.make( std::move( u ), get_t( po ), std::move( right_inputs ) );

        _cexes.get( po.handle() ).left = left;
        _cexes.get( po.handle() ).right = right;

        return std::pair{ left, right };
    }

    return {};
}

bool verifier::has_path_of_length_two( const proof_obligation& po )
{
    assert( is_state_cube( get_s( po ).literals() ) );
    assert( is_state_cube( get_t( po ).literals() ) );
    assert( po.level() == 1 );

    return split_path( po ).has_value();
}

auto verifier::split_obligation( const proof_obligation& po )
    -> std::optional< std::pair< proof_obligation, proof_obligation > >
{
    assert( is_state_cube( get_s( po ).literals() ) );
    assert( is_state_cube( get_t( po ).literals() ) );
    assert( po.level() >= 2 && po.level() <= depth() ); // Levels 0 and 1 are checked separately

    return split_path( po ).transform( [ & ]( const std::pair< cex_handle, cex_handle >& split )
    {
        return std::pair
        {
            proof_obligation{ split.first, po.level() - 1 },
            proof_obligation{ split.second, po.level() - 1 }
        };
    } );
}

auto verifier::generalize_blocked_arrow( std::span< const literal > s, std::span< const literal > t, int level )
    -> std::tuple< std::vector< literal >, std::vector< literal >, int >
{
    assert( 1 <= level && level <= depth() );
    assert( is_state_cube( s ) );
    assert( is_state_cube( t ) );
    // CONTRACT: The previous SAT call was has_middle_point and it
    //           returned false.

    auto [ c, d, block_at ] = generalize_from_core( s, t, level );

    auto original_c = c;
    auto original_d = d;

    std::ranges::shuffle( original_c, _random );
    std::ranges::shuffle( original_d, _random );

    const auto try_drop = [ & ]( std::vector< literal >& drop_from, literal lit )
    {
        if ( const auto erased = std::erase( drop_from, lit ); erased == 0 )
            return;

        if ( intersects_sorted( c, d ) || has_edge( c, d ) || has_middle_point( c, d, level ) )
            insert_sorted( drop_from, lit );
        else
            std::tie( c, d, block_at ) = generalize_from_core( c, d, level );
    };

    for ( const auto lit : original_c )
        try_drop( c, lit );

    for ( const auto lit : original_d )
        try_drop( d, lit );

    // TODO: Try to raise the level.

    return { std::move( c ), std::move( d ), level };
}

auto verifier::generalize_from_core( std::span< const literal > s, std::span< const literal > t, int level )
        -> std::tuple< std::vector< literal >, std::vector< literal >, int >
{
    // We know that:
    // - s /\ TF[ 0 ] /\ t' is unsatisfiable, i.e.
    //   - s != t,
    //   - s /\ T( X, X' ) /\ t' is unsatisfiable, and
    // - s /\ TF[ k - 1 ]( X, X° ) /\ TF[ k - 1 ]( X°, X' ) /\ t' is
    //   unsatisfiable (and this was the last call, where k = level).
    // We need to produce subcubes c of s and d of t such that the previous
    // two formulae are still unsatisfiable when c is substituted for s
    // and d for t.

    assert( 1 <= level && level <= depth() );
    assert( is_state_cube( s ) );
    assert( is_state_cube( t ) );
    // CONTRACT: The previous SAT call was has_middle_point and it
    //           returned false.

    // TODO: Try to raise the level, or just remove the parameter
    //       from the function.

    auto c = get_solver_for( level ).get_core( s );
    auto d = get_solver_for( level ).get_core_mapped( t, [ & ]( literal lit ){ return prime( lit ); } );

    // Cores ensure that
    //   c /\ TF[ k - 1 ]( X, X° ) /\ TF[ k - 1 ]( X°, X' ) /\ d'
    // is unsatisfiable. We now need to make sure that
    //   1. No state is in both c and d (i.e. c and d have empty intersection),
    //   2. No state in c can reach a state in d in one step.

    // Let us first ensure that c /\ T( X, Y, X' ) /\ d' is unsatisfiable.

    while ( has_edge( c, d ) )
    {
        // Small experiments suggest that preference for adding to c is a more
        // performant strategy than preferring d (or tossing a coin). There
        // are, however, some benchmarks where that is not the case, but we
        // know of no heuristic that would choose this dynamically and more
        // intelligently.

        const auto ss = get_solver_for( 0 ).get_model( _system->state_vars() );
        const auto c_conflict = find_conflict_sorted( s, ss );

        if ( c_conflict.has_value() )
        {
            c.push_back( *c_conflict );
        }
        else
        {
            const auto tt = unprime( get_solver_for( 0 ).get_model( _system->next_state_vars() ) );
            const auto d_conflict = find_conflict_sorted( t, tt );

            assert( d_conflict.has_value() );
            d.push_back( *d_conflict );
        }
    }

    sort_literals( c );
    sort_literals( d );

    // Now, we only need to ensure that c and d have empty intersection.

    if ( intersects_sorted( c, d ) )
    {
        // We need to break the intersection by making sure that there is a
        // literal that occurs in different polarities in c and d (a conflict
        // literal). If the original s has an empty intersection with d, there
        // is a conflict literal which we can add to c to restore the conflict
        // with d. The case of non-intersecting c and t is symmetric. Finally,
        // it might be the case that neither s and d nor c and t are in
        // conflict. However, we know that the original cubes s and t
        // definitely are in conflict, otherwise they wouldn't be blocked (and
        // therefore generalized), since (s, t) would contain an identity
        // arrow.

        if ( const auto diff1 = find_conflict_sorted( s, d ); diff1.has_value() )
        {
            insert_sorted( c, *diff1 );
        }
        else if ( const auto diff2 = find_conflict_sorted( c, t ); diff2.has_value() )
        {
            insert_sorted( d, !*diff2 );
        }
        else
        {
            const auto diff3 = find_conflict_sorted( s, t );
            assert( diff3.has_value() );

            insert_sorted( c, *diff3 );
            insert_sorted( d, !*diff3 );
        }
    }

    assert( !intersects_sorted( c, d ) );
    assert( !has_edge( c, d ) );

    // The formula
    //   c /\ TF[ k - 1 ]( X, X° ) /\ TF[ k - 1 ]( X°, X' ) /\ d'
    // must still be unsatisfiable.

    assert( !has_middle_point( c, d, level ) );

    return { std::move( c ), std::move( d ), level };
}

void verifier::block_arrow_at( cube s, cube t, int level, int start_from /* = 1 */ )
{
    assert( 1 <= level && level <= depth() );
    assert( 1 <= start_from && start_from <= level );
    assert( is_state_cube( s.literals() ) );
    assert( is_state_cube( t.literals() ) );

    for ( int d = start_from; d <= level; ++d )
    {
        auto& arrows = _trace_blocked_arrows[ d ];

        for ( std::size_t i = 0; i < arrows.size(); )
        {
            const auto& [ other_s, other_t ] = arrows[ i ];

            assert( is_state_cube( other_s.literals() ) );
            assert( is_state_cube( other_t.literals() ) );

            if ( s.subsumes( other_s ) && t.subsumes( other_t ) )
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

    _error_solver.assert_formula( union_sorted( s.literals(), prime( t.literals() ) ).negate().activate( v ) );
    _consecution_solver.assert_formula( union_sorted( s.literals(), circle( t.literals() ) ).negate().activate( v ) );
    _consecution_solver.assert_formula( union_sorted( prime( t.literals() ), circle( s.literals() ) ).negate().activate( v ) );

    _trace_blocked_arrows[ level ].emplace_back( std::move( s ), std::move( t ) );
}

std::vector< std::vector< literal > > verifier::build_counterexample( cex_handle root )
{
    auto inputs = std::vector< std::vector< literal > >{};

    _cex_initial_state = _cexes.get( root ).s_state_vars.literals();

    std::function< void( std::optional< cex_handle > ) > visit = [ & ]( std::optional< cex_handle > handle )
    {
        if ( !handle.has_value() )
            return;

        const auto cex = _cexes.get( *handle );

        visit( cex.left );
        visit( cex.right );

        if ( cex.input_vars.has_value() )
        {
            auto row = std::vector< literal >{};
            row.reserve( _system->input_vars().size() );

            // If a variable doesn't appear in any literal, its value is not
            // important, so we might as well just make it false.
            for ( const auto in : _system->input_vars() )
                row.push_back( cex.input_vars->find( in ).value_or( literal{ in, false } ) );

            inputs.emplace_back( std::move( row ) );
        }
    };

    visit( root );

    return inputs;
}

// Returns true if the system has been proven safe by finding an invariant.
bool verifier::propagate()
{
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

        for ( const auto& [ c, d ] : arrows )
        {
            if ( !has_middle_point( c.literals(), d.literals(), i + 1 ) )
            {
                auto [ gen_c, gen_d, gen_level ] = generalize_from_core( c.literals(), d.literals(), i + 1 );
                block_arrow_at( cube{ std::move( gen_c ), is_sorted }, cube{ std::move( gen_d ), is_sorted }, gen_level, i );
            }
        }

        if ( _trace_blocked_arrows[ i ].empty() )
            return true;
    }

    log_trace_content();

    return false;
}

void verifier::log_trace_content() const
{
    auto line = std::format( "{}:", depth() );

    for ( int i = 1; i <= depth(); ++i )
        line += std::format( " {}", _trace_blocked_arrows[ i ].size() );

    logger::log_line_loud( "{}", line );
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
