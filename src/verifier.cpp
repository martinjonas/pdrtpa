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

    auto signal_defs = cnf_formula{}; // Of the pair ( X, X' )

    if ( _options.signals && !_system->words().empty() )
    {
        _signals = relational_signals{ _system->words() };
        _sig_xx = _store->make_range( _signals.size() );
        _sig_xm = _store->make_range( _signals.size() );
        _sig_mx = _store->make_range( _signals.size() );

        const auto same = []( variable v ){ return v; };
        const auto next = [ this ]( variable v ){ return _system->next_state_vars().nth( _system->state_vars().offset( v ) ); };
        const auto middle = [ this ]( variable v ){ return _middle_state_vars.nth( _system->state_vars().offset( v ) ); };

        signal_defs = _signals.define( _sig_xx, same, next );

        for ( int w = 0; w < static_cast< int >( _signals.words().size() ); ++w )
            for ( int i = 0; i < static_cast< int >( _signals.words()[ w ].bits.size() ); ++i )
                _bit_position.emplace( _signals.words()[ w ].bits[ i ].id(), std::pair{ w, i } );

        _error_solver.assert_formula( signal_defs );
        _one_step_solver.assert_formula( signal_defs );
        _two_steps_solver.assert_formula( signal_defs );
        _consecution_solver.assert_formula( signal_defs );
        _consecution_solver.assert_formula( _signals.define( _sig_xm, same, middle ) );
        _consecution_solver.assert_formula( _signals.define( _sig_mx, middle, next ) );
    }

    const auto trans_clauses = static_cast< std::size_t >(
        std::ranges::count( _system->trans().literals(), literal::separator ) );

    if ( _options.slice && _options.structured_trans != nullptr && trans_clauses >= _options.slice_min_clauses )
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

    const auto p_full = signal_values( get_s( po ).literals(), get_t( po ).literals() );
    auto [ c_vec, d_vec, p_vec, block_at ] =
        generalize_blocked_arrow( get_s( po ).literals(), get_t( po ).literals(), p_full, po.level() );

    auto c = cube{ std::move( c_vec ), is_sorted };
    auto d = cube{ std::move( d_vec ), is_sorted };
    auto p = cube{ std::move( p_vec ), is_sorted };

    logger::log_line_debug( "{}: c = {}", po.level(), c.to_string() );
    logger::log_line_debug( "{}  d = {}", std::string( std::to_string( po.level() ).size(), ' '), d.to_string() );

    if ( !p.literals().empty() )
    {
        auto names = std::string{};

        for ( const auto lit : p.literals() )
            names += std::format( "{}{}{}", names.empty() ? "" : " ∧ ", lit.positive() ? "" : "¬",
                                  _signals.name( _sig_xx.offset( lit.var() ) ) );

        logger::log_line_debug( "{}  p = {}", std::string( std::to_string( po.level() ).size(), ' '), names );
    }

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

    return false;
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

        if ( sig.word != word )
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
            return _signals.get( _sig_xx.offset( lit.var() ) ).word == w;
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

    while ( has_middle_point( get_s( po ).literals(), get_t( po ).literals(), po.level(), p_full ) )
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
            const auto& bits = _signals.words()[ sig.word ].bits;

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

                if ( add_signal_conditions( a.p.literals(), s.literals() ) )
                    avoid();
            }

            if ( a.d.subsumes( t ) )
            {
                literals.assign( a.c.literals().begin(), a.c.literals().end() );
                disjunctions.clear();

                if ( add_signal_conditions( a.p.literals(), t.literals() ) )
                    avoid();
            }
        }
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

    // Try to replace the bits of each word in c and d by the word's signals:
    // cores rarely contain signals, since they are implied by the bits.
    for ( int w = 0; w < static_cast< int >( _signals.words().size() ); ++w )
    {
        const auto& bits = _signals.words()[ w ].bits;
        const auto on_word = [ & ]( literal lit ){ return std::ranges::find( bits, lit.var() ) != bits.end(); };
        const auto signal_on_word = [ & ]( literal lit ){ return _signals.get( _sig_xx.offset( lit.var() ) ).word == w; };

        if ( std::ranges::none_of( c, on_word ) && std::ranges::none_of( d, on_word ) )
            continue;

        auto new_c = c;
        auto new_d = d;

        std::erase_if( new_c, on_word );
        std::erase_if( new_d, on_word );

        const auto blocks = [ & ]( const std::vector< literal >& new_p )
        {
            return excludes_identity( new_c, new_d, new_p ) && !has_edge( new_c, new_d, new_p ) &&
                   !has_middle_point( new_c, new_d, level, new_p );
        };

        // The value of the equality of the bit at the position in p_full.
        const auto equal_at = [ & ]( int position ) -> std::optional< bool >
        {
            const auto var = _sig_xx.nth( _signals.equality_index( w, position ) );
            const auto it = std::ranges::lower_bound( p_full, literal{ var, false }, cube_literal_lt );

            if ( it == p_full.end() || it->var() != var )
                return {};

            return it->positive();
        };

        // First, facts about adjacent bits, "bit i changes while the next
        // less significant bit i + 1 does not". For counters, these imply the
        // facts about non-adjacent bits by chaining, so a linear number of
        // them suffices, while arbitrary pairs would need a quadratic one.
        auto abstracted = false;
        auto base_p = p;
        std::erase_if( base_p, signal_on_word );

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

        // Otherwise, all the signals of the word.
        auto new_p = p;

        for ( const auto lit : p_full )
            if ( signal_on_word( lit ) )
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
        else
        {
            const auto diff3 = find_conflict_sorted( s, t );
            assert( diff3.has_value() );

            insert_sorted( c, *diff3 );
            insert_sorted( d, !*diff3 );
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

    return _signals.evaluate_all( _sig_xx, s, t );
}

// Does every pair satisfying c /\ d' /\ p consist of two different states?
// Under X' = X, all signals are true, so this holds iff c and d conflict or
// p contains a negative literal.
bool verifier::excludes_identity( std::span< const literal > c, std::span< const literal > d,
                                  std::span< const literal > p )
{
    return !intersects_sorted( c, d ) || std::ranges::any_of( p, []( literal lit ){ return !lit.positive(); } );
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
        if ( lit.positive() )
            continue;

        const auto& sig = _signals.get( _sig_xx.offset( lit.var() ) );
        const auto score = sig.position + ( sig.type == relational_signals::kind::prefix ? 1 << 20 : 0 );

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
            "{} of {} templates blocked", _signals.size(), _stats.relational_arrows, _stats.adjacent_abstractions,
            _stats.word_abstractions, _stats.templates_blocked, _stats.templates_tried );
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
