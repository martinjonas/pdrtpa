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

    _answering[ 0 ] = &_one_step_solver;
    _answering[ 1 ] = &_two_steps_solver;

    const auto trans_clauses = static_cast< std::size_t >(
        std::ranges::count( _system->trans().literals(), literal::separator ) );

    if ( _options.slice && _options.structured_trans != nullptr && trans_clauses >= _options.slice_min_clauses )
    {
        constexpr std::size_t max_cached = 4096;
        constexpr int top = std::numeric_limits< int >::max();
        constexpr int middle = 1 << 29;

        // Gates are numbered so that their inputs come first (the Aiger
        // builder follows the order of the reencoded Aiger file).
        const auto& trans = *_options.structured_trans;

        _edge_slicer = std::make_unique< cone_slicer >( trans, [ this ]( variable v )
        {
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

        _two_step_slicer = std::make_unique< cone_slicer >( std::move( two_steps ), [ this ]( variable v )
        {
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
        return false;

    const auto& t = get_t( po );
    const auto found = std::ranges::find_if( it->second, [ & ]( const reach_fact& fact )
    {
        return fact.level <= po.level() && t.subsumes( fact.reached );
    } );

    if ( found == it->second.end() )
        return false;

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
bool verifier::has_edge( std::span< const literal > c, std::span< const literal > d, bool need_model )
{
    assert( is_state_cube( c ) );
    assert( is_state_cube( d ) );

    if ( !need_model && _edge_slicer && sliced_query( *_edge_slicer, 0, c, d ) )
        return _last_sliced_result;

    ++_stats.full_queries;
    _answering[ 0 ] = &_one_step_solver;
    _answering_slice[ 0 ] = nullptr;

    return get_solver_for( 0 )
           .query()
           .assume( c )
           .assume( prime( d ) )
           .is_sat();
}

// Answer c /\ R /\ d' on the slice of R for the variables of d', where R is
// the relation of the slicer. Returns false if the cone is too large to be
// sliced; otherwise the result is in _last_sliced_result and the slice is
// recorded as the answering solver for the given role.
bool verifier::sliced_query( cone_slicer& slicer, int role, std::span< const literal > c,
                             std::span< const literal > d )
{
    auto roots = std::vector< variable >{};
    roots.reserve( d.size() );

    for ( const auto lit : d )
        roots.push_back( prime( lit ).var() );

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

    _last_sliced_result = builder.is_sat();

#ifndef NDEBUG
    {
        // The slice must answer exactly as the full relation would.
        auto& full = role == 0 ? _one_step_solver : _two_steps_solver;
        [[maybe_unused]] const bool expected = full.query().assume( c ).assume( prime( d ) ).is_sat();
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
                                 bool need_model )
{
    assert( is_state_cube( c ) );
    assert( is_state_cube( d ) );
    assert( level >= 1 && level <= depth() );

    if ( level == 1 )
    {
        if ( !need_model && _two_step_slicer && sliced_query( *_two_step_slicer, 1, c, d ) )
            return _last_sliced_result;

        ++_stats.full_queries;
        _answering[ 1 ] = &_two_steps_solver;
        _answering_slice[ 1 ] = nullptr;
    }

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

    // Most of these queries are unsatisfiable, so answer them on the slice
    // first and only ask the full solver when a model is needed.
    if ( has_edge( get_s( po ).literals(), get_t( po ).literals() ) &&
         has_edge( get_s( po ).literals(), get_t( po ).literals(), true ) )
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

    if ( !has_middle_point( get_s( po ).literals(), get_t( po ).literals(), po.level(), true ) )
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

    while ( has_middle_point( get_s( po ).literals(), get_t( po ).literals(), po.level() ) )
    {
        auto u = uncircle( get_solver_for( po.level() ).get_model( _middle_state_vars ) );

        if ( _options.lift_middle_points )
            u = lift_middle_point( u, get_s( po ), get_t( po ), po.level() );

        assert( is_state_cube( u ) );

        // Cubes are copied here, but we tried a version with cubes stored in
        // a pool and benchmarked runtimes were basically identical at the cost
        // of more convoluted code.

        const auto left = _cexes.make( get_s( po ), cube{ std::move( u ), is_sorted } );

        if ( !solve_obligation( { left, po.level() - 1 } ) )
            continue;

        assert( _cexes.get( left ).reached.has_value() );

        auto mid = *_cexes.get( left ).reached;
        const auto right = _cexes.make( std::move( mid ), get_t( po ) );

        if ( !solve_obligation( { right, po.level() - 1 } ) )
            continue;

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
                                                    int level ) const
{
    assert( 2 <= level && level <= depth() );

    auto lifted = std::vector< literal >{};

    const auto avoid = [ & ]( std::span< const literal > forbidden )
    {
        if ( find_conflict_sorted( lifted, forbidden ).has_value() )
            return;

        const auto conflict = find_conflict_sorted( u, forbidden );

        // u is a middle point, hence it avoids all the forbidden cubes.
        assert( conflict.has_value() );

        if ( conflict.has_value() )
            insert_sorted( lifted, *conflict );
    };

    for ( int j = level - 1; j <= depth(); ++j )
    {
        for ( const auto& [ c, d ] : _trace_blocked_arrows[ j ] )
        {
            if ( c.subsumes( s ) )
                avoid( d.literals() );

            if ( d.subsumes( t ) )
                avoid( c.literals() );
        }
    }

    return lifted;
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

    auto c = answering_core( level, s, []( literal lit ){ return lit; } );
    auto d = answering_core( level, t, [ & ]( literal lit ){ return prime( lit ); } );

    // Cores ensure that
    //   c /\ TF[ k - 1 ]( X, X° ) /\ TF[ k - 1 ]( X°, X' ) /\ d'
    // is unsatisfiable. We now need to make sure that
    //   1. No state is in both c and d (i.e. c and d have empty intersection),
    //   2. No state in c can reach a state in d in one step.

    // Let us first ensure that c /\ T( X, Y, X' ) /\ d' is unsatisfiable.

    // Both cores are sorted, since they follow the order of s and t.
    assert( std::ranges::is_sorted( c, cube_literal_lt ) );
    assert( std::ranges::is_sorted( d, cube_literal_lt ) );

    while ( has_edge( c, d ) )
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

        // A partial edge (from a slice) need not determine a conflict
        // literal, since the conflict might be on a variable outside the
        // slice. Ask the full solver for a complete edge then.
        assert( w.s.size() < static_cast< std::size_t >( _system->state_vars().size() ) );
        ++_stats.partial_edge_misses;

        [[maybe_unused]] const bool sat = has_edge( c, d, true );
        assert( sat );

        w = last_witness( 0 );

        if ( const auto c_conflict = find_conflict_sorted( s, w.s ); c_conflict.has_value() )
        {
            insert_sorted( c, *c_conflict );
        }
        else
        {
            const auto d_conflict = find_conflict_sorted( t, w.t );

            assert( d_conflict.has_value() );
            insert_sorted( d, *d_conflict );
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
