#include "aiger_builder.hpp"
#include <functional>
#include <algorithm>
#include <string_view>
#include <map>
#include <limits>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <unordered_map>
#include <cstdint>

// NOLINTBEGIN(cppcoreguidelines-pro-bounds-pointer-arithmetic)
// Pointer arithmetic is unavoidable when working with the C API of Aiger.

namespace builder
{

namespace
{

aiger_literal get_error_literal( const aiger_info& info )
{
    return ( info.aig->num_outputs > 0 ? info.aig->outputs[ 0 ] : info.aig->bad[ 0 ] ).lit;
}

bool is_true( const aiger_info& info, aiger_literal lit )
{
    return info.true_literals.contains( lit );
}

bool is_false( const aiger_info& info, aiger_literal lit )
{
    return info.true_literals.contains( aiger_not( lit ) );
}

bool is_decided( const aiger_info& info, aiger_literal lit )
{
    return is_true( info, lit ) || is_false( info, lit );
}

bool influences_error( const aiger_info& info, aiger_literal lit )
{
    return !is_decided( info, lit ) && info.error_coi.contains( lit );
}

void propagate_trues( aiger_info& info )
{
    info.true_literals.emplace( aiger_true );

    auto changed = true;

    while ( changed )
    {
        changed = false;

        for ( auto i = 0u; i < info.aig->num_ands; ++i )
        {
            const auto [ lhs, rhs0, rhs1 ] = info.aig->ands[ i ];

            if ( is_true( info, rhs0 ) && is_true( info, rhs1 ) )
                changed |= info.true_literals.emplace( lhs ).second;
            else if ( is_false( info, rhs0 ) || is_false( info, rhs1 ) )
                changed |= info.true_literals.emplace( aiger_not( lhs ) ).second;
        }

        // A variable x can be safely dropped from the system if
        // - it's determined in the next state (i.e. x' = true or x' = false), and
        // - its initial state is equal to the determined next state (i.e. x is
        //   set to true, and we have x' = true, and equivalently for false).
        //
        // The second point is important, as a variable which is determined in
        // the next state but can change in the first step cannot be removed from
        // the system without missing some potential erroneous initial states.

        for ( auto i = 0u; i < info.aig->num_latches; ++i )
        {
            const auto& latch = info.aig->latches[ i ];

            if ( is_true( info, latch.next ) && latch.reset == aiger_true )
                changed |= info.true_literals.emplace( latch.lit ).second;
            else if ( is_false( info, latch.next ) && latch.reset == aiger_false )
                changed |= info.true_literals.emplace( aiger_not( latch.lit ) ).second;
        }
    }
}

void determine_coi( aiger_info& info )
{
    const auto error_literal = get_error_literal( info );

    if ( is_decided( info, error_literal ) )
        return;

    auto required = std::unordered_set< aiger_literal >{ error_literal };
    auto changed = true;

    while ( changed )
    {
        changed = false;

        assert( info.aig->num_ands <= std::numeric_limits< int >::max() );

        for ( auto i = static_cast< int >( info.aig->num_ands ) - 1; i >= 0; --i )
        {
            const auto [ lhs, rhs0, rhs1 ] = info.aig->ands[ i ];

            if ( !required.contains( lhs ) && !required.contains( aiger_not( lhs ) ) )
                continue;

            if ( is_decided( info, lhs ) )
                continue;

            const auto [ _it0, inserted_rhs0 ] = required.insert( rhs0 );
            const auto [ _it1, inserted_rhs1 ] = required.insert( rhs1 );

            changed |= inserted_rhs0 || inserted_rhs1;
        }

        for ( auto i = 0u; i < info.aig->num_latches; ++i )
        {
            const auto& latch = info.aig->latches[ i ];

            if ( required.contains( latch.lit ) || required.contains( aiger_not( latch.lit ) ) )
            {
                const auto [ _it, inserted ] = required.insert( latch.next );
                changed |= inserted;
            }
        }
    }

    for ( auto i = 0u; i < info.aig->num_latches; ++i )
    {
        const auto lit = info.aig->latches[ i ].lit;

        if ( required.contains( lit ) || required.contains( aiger_not( lit ) ) )
            info.error_coi.insert( lit );
    }
}

// Turn an Aiger declaration
//   lhs = rhs0 /\ rhs1
// into a set of clauses using a Tseitin transformation. This must take care
// when either of rhs0/rhs1 is a constant 0 (false) or 1 (true).
void clausify_and( const context& ctx, const aiger_and& conj, cnf_formula& result )
{
    const auto mk_lit = [ & ]( aiger_literal lit )
    {
        return from_aiger_lit( ctx, lit );
    };

    const auto make_equivalence = [ & ]( aiger_literal x, aiger_literal y ){
        // x = y [i.e. x <-> y]
        // ~> (x -> y) /\ (y -> x)
        // ~> (-x \/ y) /\ (-y \/ x)

        result.add_clause( !mk_lit( x ), mk_lit( y ) );
        result.add_clause( !mk_lit( y ), mk_lit( x ) );
    };

    const auto& aiger = ctx.preprocessed_aiger;
    const auto [ lhs, rhs0, rhs1 ] = conj;

    assert( !is_decided( aiger, lhs ) );

    // It cannot happen that both rhs0 and rhs1 are true (otherwise lhs would
    // be decided as true) or either of them is false (lhs would be decided
    // as false).

    assert( !( is_true( aiger, rhs0 ) && is_true( aiger, rhs1 ) ) );
    assert( !is_false( aiger, rhs0 ) );
    assert( !is_false( aiger, rhs1 ) );

    if ( is_true( aiger, rhs0 ) )
        make_equivalence( lhs, rhs1 );
    else if ( is_true( aiger, rhs1 ) )
        make_equivalence( lhs, rhs0 );
    else
    {
        // lhs = rhs0 /\ rhs1
        // ~> (lhs -> rhs0) /\ (lhs -> rhs1) /\ (rhs0 /\ rhs1 -> lhs)
        // ~> (-lhs \/ rhs0) /\ (-lhs \/ rhs1) /\ (-rhs0 \/ -rhs1 \/ lhs)

        result.add_clause( !mk_lit( lhs ), mk_lit( rhs0 ) );
        result.add_clause( !mk_lit( lhs ), mk_lit( rhs1 ) );
        result.add_clause( !mk_lit( rhs0 ), !mk_lit( rhs1 ), mk_lit( lhs ) );
    }
}

// Do a reverse traversal from the Aiger literals representing the results
// through all the ANDs and ending with leaves consisting of state variables
// and inputs.
//
// NOTE: Aiger literals are the numbers in the aiger file
// ([0 .. 2 * (aig.maxvar) + 1]; 0 = false, 1 = true), which does NOT
// correspond to our variable ordering.
//
// Notably, aiger literal's parity denotes whether it's positive (even)
// or negative (odd).
cnf_formula clausify_subgraph( const context& ctx, std::unordered_set< aiger_literal > required )
{
    const auto& aiger = ctx.preprocessed_aiger;
    auto result = cnf_formula{};

    for ( auto i = static_cast< int >( aiger.aig->num_ands ) - 1; i >= 0; --i )
    {
        const auto conj = aiger.aig->ands[ i ];
        const auto [ lhs, rhs0, rhs1 ] = conj;

        if ( !required.contains( lhs ) && !required.contains( aiger_not( lhs ) ) )
            continue;

        if ( is_decided( aiger, lhs ) )
            continue;

        // If lhs is a required and not decided state variable, it must
        // influence the error, otherwise we are doing work for nothing.

        assert( !aiger_is_latch( aiger.aig, lhs ) ||
            influences_error( aiger, lhs ) );

        clausify_and( ctx, conj, result );

        required.insert( rhs0 );
        required.insert( rhs1 );
    }

    return result;
}

cnf_formula build_init( const context& ctx )
{
    const auto &aiger = ctx.preprocessed_aiger;
    auto init = cnf_formula{};

    for ( auto i = 0u; i < aiger.aig->num_latches; ++i )
    {
        const auto latch = aiger.aig->latches[ i ];
        const auto lit = latch.lit;
        const auto reset = latch.reset;

        // In Aiger 1.9, the reset can be either 0 (initialized as false),
        // 1 (initialized as true) or equal to the latch literal, which means
        // that the latch has a nondeterministic initial value.

        if ( influences_error( aiger, lit ) && aiger_is_constant( reset ) )
            init.add_clause( literal{ ctx.state_vars_table.at( lit ), reset == aiger_true } );
    }

    return init;
}

// For each state variable x and its primed (next state) variant x' (except
// those which cannot influence the error), add a conjunct x' = phi, where phi
// is the formula represented by the AIG subgraph ending in the 'next' literal
// of the aiger literal for x.
cnf_formula build_trans( const context& ctx )
{
    const auto &aiger = ctx.preprocessed_aiger;
    auto roots = std::unordered_set< aiger_literal >{};

    for ( auto i = 0u; i < aiger.aig->num_latches; ++i )
    {
        const auto latch = aiger.aig->latches[ i ];
        const auto aig_literal = latch.lit;
        const auto next_aig_literal = latch.next;

        if ( influences_error( aiger, aig_literal ) )
            roots.insert( next_aig_literal );
    }

    auto trans = clausify_subgraph( ctx, std::move( roots ) );

    for ( auto i = 0u; i < aiger.aig->num_latches; ++i )
    {
        const auto latch = aiger.aig->latches[ i ];
        const auto aig_literal = latch.lit;
        const auto next_aig_literal = aiger.aig->latches[ i ].next;

        if ( !influences_error( aiger, aig_literal ) )
            continue;

        const auto curr = from_aiger_lit( ctx, aig_literal );
        const auto next = literal{ ctx.next_state_vars.nth( ctx.state_vars.offset( curr.var() ) ) };

        if ( is_true( aiger, next_aig_literal ) )
            trans.add_clause( next ); // x' = true
        else if ( is_false( aiger, next_aig_literal ) )
            trans.add_clause( !next ); // x' = false
        else
        {
            // x' = phi
            // (x' is stored in next, phi is computed in result_aig_literal)
            // ~> (x' -> phi) /\ (phi -> x')
            // ~> (-x' \/ phi) /\ (-phi \/ x')

            trans.add_clause( !next, from_aiger_lit( ctx, next_aig_literal ) );
            trans.add_clause( !from_aiger_lit( ctx, next_aig_literal ), next );
        }
    }

    return trans;
}

// Group state variables into words according to latch names of the form
// "name[index]". Only words with at least two bits (in the cone of
// influence) are kept, with bits ordered from the highest index.
// Find constants K such that some gate depending only on the bits of a word
// computes ( w >= K ) or its negation, by bit-parallel simulation: 64 binary
// searches (one per lane) for the point where a gate changes its value, then
// a check on boundary and random values. This only proposes thresholds; the
// signals built from them are defined exactly, so a wrong guess is harmless.
void detect_thresholds( const context& ctx, std::vector< word >& words )
{
    const auto& aig = *ctx.preprocessed_aiger.aig;

    if ( words.empty() )
        return;

    constexpr std::size_t max_work = 200'000'000; // Gate evaluations in total
    constexpr std::size_t max_per_word = 8;
    auto work = std::size_t{ 0 };

    // Word and position (0 = most significant) of latch variables.
    auto bit_of = std::unordered_map< unsigned, std::pair< int, int > >{};
    auto lit_of = std::unordered_map< int, unsigned >{};

    for ( const auto& [ lit, var ] : ctx.state_vars_table )
        lit_of.emplace( var.id(), lit );

    for ( int w = 0; w < static_cast< int >( words.size() ); ++w )
        for ( int i = 0; i < static_cast< int >( words[ w ].bits.size() ); ++i )
            if ( const auto it = lit_of.find( words[ w ].bits[ i ].id() ); it != lit_of.end() )
                bit_of.emplace( aiger_lit2var( it->second ), std::pair{ w, i } );

    // Label of every variable: -1 constant, -2 mixed (inputs, other
    // latches or several words), otherwise the only word it depends on.
    constexpr int constant = -1;
    constexpr int mixed = -2;
    auto label = std::vector< int >( aig.maxvar + 1, mixed );
    label[ 0 ] = constant;

    for ( auto i = 0u; i < aig.num_latches; ++i )
    {
        const auto var = aiger_lit2var( aig.latches[ i ].lit );

        if ( const auto it = bit_of.find( var ); it != bit_of.end() )
            label[ var ] = it->second.first;
    }

    for ( auto i = 0u; i < aig.num_ands; ++i )
    {
        const auto& g = aig.ands[ i ];
        const auto l = label[ aiger_lit2var( g.rhs0 ) ];
        const auto r = label[ aiger_lit2var( g.rhs1 ) ];
        label[ aiger_lit2var( g.lhs ) ] = l == constant ? r : r == constant ? l : l == r ? l : mixed;
    }

    // Gates used outside the cone of their word (by gates depending on more,
    // by latches of other words, or by outputs); the inner gates of a
    // comparator are not.
    auto used_outside = std::vector< bool >( aig.maxvar + 1, false );

    const auto use = [ & ]( unsigned lit, int user_label )
    {
        const auto var = aiger_lit2var( lit );

        if ( label[ var ] >= 0 && label[ var ] != user_label )
            used_outside[ var ] = true;
    };

    for ( auto i = 0u; i < aig.num_ands; ++i )
    {
        const auto& g = aig.ands[ i ];
        use( g.rhs0, label[ aiger_lit2var( g.lhs ) ] );
        use( g.rhs1, label[ aiger_lit2var( g.lhs ) ] );
    }

    for ( auto i = 0u; i < aig.num_latches; ++i )
    {
        const auto it = bit_of.find( aiger_lit2var( aig.latches[ i ].lit ) );
        use( aig.latches[ i ].next, it == bit_of.end() ? mixed : it->second.first );
    }

    for ( auto i = 0u; i < aig.num_outputs; ++i )
        use( aig.outputs[ i ].lit, mixed );
    for ( auto i = 0u; i < aig.num_bad; ++i )
        use( aig.bad[ i ].lit, mixed );
    for ( auto i = 0u; i < aig.num_constraints; ++i )
        use( aig.constraints[ i ].lit, mixed );

    auto values = std::vector< std::uint64_t >( aig.maxvar + 1 );

    const auto simulate = [ & ]( int w, const std::array< std::uint64_t, 64 >& lanes )
    {
        std::ranges::fill( values, 0 );
        const auto n = static_cast< int >( words[ w ].bits.size() );

        for ( const auto& [ var, pos ] : bit_of )
        {
            if ( pos.first != w )
                continue;

            auto v = std::uint64_t{ 0 };

            for ( int j = 0; j < 64; ++j )
                v |= ( ( lanes[ j ] >> ( n - 1 - pos.second ) ) & 1 ) << j;

            values[ var ] = v;
        }

        const auto get = [ & ]( unsigned lit )
        {
            const auto v = values[ aiger_lit2var( lit ) ];
            return aiger_sign( lit ) ? ~v : v;
        };

        for ( auto i = 0u; i < aig.num_ands; ++i )
        {
            const auto& g = aig.ands[ i ];
            values[ aiger_lit2var( g.lhs ) ] = get( g.rhs0 ) & get( g.rhs1 );
        }

        work += aig.num_ands;
    };

    auto rng = std::mt19937_64{ 1 };

    for ( int w = 0; w < static_cast< int >( words.size() ); ++w )
    {
        const auto n = static_cast< int >( words[ w ].bits.size() );

        if ( n < 2 || n > 63 )
            continue;

        const auto max = ( std::uint64_t{ 1 } << n ) - 1;
        auto gates = std::vector< unsigned >{};

        for ( auto i = 0u; i < aig.num_ands; ++i )
            if ( const auto var = aiger_lit2var( aig.ands[ i ].lhs ); label[ var ] == w && used_outside[ var ] )
                gates.push_back( var );

        auto found = std::vector< std::uint64_t >{};

        for ( std::size_t first = 0; first < gates.size() && work < max_work; first += 64 )
        {
            const auto count = std::min< std::size_t >( 64, gates.size() - first );
            auto lanes = std::array< std::uint64_t, 64 >{};
            lanes.fill( 0 );

            // Values at 0 and at the maximum.
            simulate( w, lanes );
            auto at_zero = std::array< bool, 64 >{};

            for ( std::size_t j = 0; j < count; ++j )
                at_zero[ j ] = ( ( values[ gates[ first + j ] ] >> j ) & 1 ) != 0;

            lanes.fill( max );
            simulate( w, lanes );
            auto monotone = std::array< bool, 64 >{};

            for ( std::size_t j = 0; j < count; ++j )
                monotone[ j ] = ( ( ( values[ gates[ first + j ] ] >> j ) & 1 ) != 0 ) != at_zero[ j ];

            // Binary search for the smallest value with the value at max.
            auto lo = std::array< std::uint64_t, 64 >{}; // Has the value at 0
            auto hi = std::array< std::uint64_t, 64 >{}; // Has the value at max
            lo.fill( 0 );
            hi.fill( max );

            for ( int step = 0; step < n; ++step )
            {
                for ( int j = 0; j < 64; ++j )
                    lanes[ j ] = lo[ j ] + ( hi[ j ] - lo[ j ] ) / 2;

                simulate( w, lanes );

                for ( std::size_t j = 0; j < count; ++j )
                {
                    const auto v = ( ( values[ gates[ first + j ] ] >> j ) & 1 ) != 0;

                    if ( v == at_zero[ j ] )
                        lo[ j ] = lanes[ j ];
                    else
                        hi[ j ] = lanes[ j ];
                }
            }

            // Check ( gate != at_zero ) == ( w >= hi ) on sample values.
            auto ok = monotone;

            for ( int round = 0; round < 2; ++round )
            {
                for ( int j = 0; j < 64; ++j )
                    lanes[ j ] = rng() & max;

                // Values around the thresholds of the first gates.
                for ( std::size_t j = 0; j < count && round == 0; ++j )
                    lanes[ j ] = hi[ j ] - ( j % 2 );

                simulate( w, lanes );

                for ( std::size_t g = 0; g < count; ++g )
                {
                    if ( !ok[ g ] )
                        continue;

                    const auto bits = values[ gates[ first + g ] ];

                    for ( int j = 0; j < 64; ++j )
                    {
                        const auto v = ( ( bits >> j ) & 1 ) != 0;

                        if ( ( v != at_zero[ g ] ) != ( lanes[ j ] >= hi[ g ] ) )
                        {
                            ok[ g ] = false;
                            break;
                        }
                    }
                }
            }

            for ( std::size_t j = 0; j < count; ++j )
                if ( ok[ j ] && hi[ j ] > 0 && std::ranges::find( found, hi[ j ] ) == found.end() )
                    found.push_back( hi[ j ] );
        }

        std::ranges::sort( found );

        // Thresholds that are powers of two are bits of the word already.
        std::erase_if( found, []( std::uint64_t k ){ return ( k & ( k - 1 ) ) == 0; } );

        if ( found.size() > max_per_word )
            found.resize( max_per_word );

        words[ w ].thresholds = std::move( found );
    }
}

// Candidate relations between latches that random simulation does not
// disprove (64 lanes from the initial states, random inputs and values of
// uninitialized latches): y = x (xor negated) in all simulated states, and
// y' = x (xor negated) in all simulated steps. Latches are grouped by
// signatures normalized for polarity, and only pairs with the representative
// of a group are taken (linearly many instead of quadratically). Latches whose
// value never changes are left out. Simulation only rules pairs out; the
// signals built from the remaining ones are exact relations.
std::vector< bit_pair > simulate_bit_pairs( const context& ctx )
{
    const auto& aig = *ctx.preprocessed_aiger.aig;
    constexpr std::size_t max_work = 20'000'000;
    constexpr int max_steps = 64;
    const auto steps = static_cast< int >( std::min< std::size_t >( max_steps,
        max_work / std::max< std::size_t >( 1, aig.num_ands + aig.num_latches ) ) );

    if ( steps < 4 || aig.num_latches < 2 )
        return {};

    auto rng = std::mt19937_64{ 2 };
    auto values = std::vector< std::uint64_t >( aig.maxvar + 1, 0 );
    const auto get = [ & ]( unsigned lit )
    {
        const auto v = values[ aiger_lit2var( lit ) ];
        return aiger_sign( lit ) ? ~v : v;
    };

    const auto n = aig.num_latches;
    auto current = std::vector< std::uint64_t >( n );

    for ( auto i = 0u; i < n; ++i )
    {
        const auto reset = aig.latches[ i ].reset;
        current[ i ] = reset == aiger_false ? 0 : reset == aiger_true ? ~std::uint64_t{ 0 } : rng();
    }

    // Per latch: its values at steps 0 .. steps (history), for signatures.
    auto history = std::vector< std::vector< std::uint64_t > >( n );

    for ( int step = 0; step <= steps; ++step )
    {
        for ( auto i = 0u; i < n; ++i )
            history[ i ].push_back( current[ i ] );

        if ( step == steps )
            break;

        for ( auto i = 0u; i < aig.num_inputs; ++i )
            values[ aiger_lit2var( aig.inputs[ i ].lit ) ] = rng();
        for ( auto i = 0u; i < n; ++i )
            values[ aiger_lit2var( aig.latches[ i ].lit ) ] = current[ i ];
        for ( auto i = 0u; i < aig.num_ands; ++i )
            values[ aiger_lit2var( aig.ands[ i ].lhs ) ] = get( aig.ands[ i ].rhs0 ) & get( aig.ands[ i ].rhs1 );
        for ( auto i = 0u; i < n; ++i )
            current[ i ] = get( aig.latches[ i ].next );
    }

    // Signature of values at steps first .. last, normalized so that lane 0
    // of the first step is 0; returns ( hash, flipped ).
    const auto signature = [ & ]( unsigned i, int first, int last )
    {
        const auto flip = ( history[ i ][ first ] & 1 ) != 0;
        auto hash = std::uint64_t{ 1469598103934665603ull };

        for ( int t = first; t <= last; ++t )
        {
            const auto v = flip ? ~history[ i ][ t ] : history[ i ][ t ];
            hash = ( hash ^ v ) * 1099511628211ull;
            hash ^= hash >> 29;
        }

        return std::pair{ hash, flip };
    };

    const auto changes = [ & ]( unsigned i )
    {
        for ( int t = 1; t <= steps; ++t )
            if ( history[ i ][ t ] != history[ i ][ 0 ] )
                return true;
        return std::ranges::any_of( history[ i ], []( std::uint64_t v ){ return v != 0 && v != ~std::uint64_t{ 0 }; } );
    };

    auto var_of = std::vector< std::optional< variable > >( n );
    for ( auto i = 0u; i < n; ++i )
        if ( const auto it = ctx.state_vars_table.find( aig.latches[ i ].lit ); it != ctx.state_vars_table.end() )
            var_of[ i ] = it->second;

    auto pairs = std::vector< bit_pair >{};

    // Delay 0: groups of equal (or complementary) signatures over all steps.
    auto groups = std::unordered_map< std::uint64_t, std::pair< unsigned, bool > >{};

    for ( auto i = 0u; i < n; ++i )
    {
        if ( !var_of[ i ] || !changes( i ) )
            continue;

        const auto [ hash, flip ] = signature( i, 0, steps );
        const auto [ it, inserted ] = groups.try_emplace( hash, i, flip );

        if ( !inserted )
            pairs.push_back( { *var_of[ it->second.first ], *var_of[ i ], it->second.second != flip, 0 } );
    }

    // Delay 1: y at steps 1 .. steps against x at steps 0 .. steps - 1.
    auto earlier = std::unordered_map< std::uint64_t, std::vector< std::pair< unsigned, bool > > >{};

    for ( auto i = 0u; i < n; ++i )
        if ( var_of[ i ] && changes( i ) )
            earlier[ signature( i, 0, steps - 1 ).first ].emplace_back( i, signature( i, 0, steps - 1 ).second );

    for ( auto j = 0u; j < n; ++j )
    {
        if ( !var_of[ j ] || !changes( j ) )
            continue;

        const auto [ hash, flip ] = signature( j, 1, steps );

        if ( const auto it = earlier.find( hash ); it != earlier.end() )
        {
            auto taken = 0;

            for ( const auto& [ i, xflip ] : it->second )
            {
                if ( i == j || ++taken > 2 )
                    continue;

                pairs.push_back( { *var_of[ i ], *var_of[ j ], xflip != flip, 1 } );
            }
        }
    }


    // Keep-by-simulation part of --filter-pairs: from random states, does the
    // relation hold non-trivially in some step (delay 0: y = x before and
    // after while x changes; delay 1: y' = x while y changes)?
    auto index_of = std::unordered_map< int, unsigned >{};
    for ( auto i = 0u; i < n; ++i )
        if ( var_of[ i ] )
            index_of.emplace( var_of[ i ]->id(), i );

    for ( int run = 0; run < 2 && !pairs.empty(); ++run )
    {
        auto state = std::vector< std::uint64_t >( n );
        for ( auto& v : state )
            v = rng();

        for ( int step = 0; step < steps; ++step )
        {
            for ( auto i = 0u; i < aig.num_inputs; ++i )
                values[ aiger_lit2var( aig.inputs[ i ].lit ) ] = rng();
            for ( auto i = 0u; i < n; ++i )
                values[ aiger_lit2var( aig.latches[ i ].lit ) ] = state[ i ];
            for ( auto i = 0u; i < aig.num_ands; ++i )
                values[ aiger_lit2var( aig.ands[ i ].lhs ) ] = get( aig.ands[ i ].rhs0 ) & get( aig.ands[ i ].rhs1 );

            auto next = std::vector< std::uint64_t >( n );
            for ( auto i = 0u; i < n; ++i )
                next[ i ] = get( aig.latches[ i ].next );

            for ( auto& bp : pairs )
            {
                if ( bp.simulated )
                    continue;

                const auto x = index_of.at( bp.x.id() );
                const auto y = index_of.at( bp.y.id() );
                const auto neg = bp.negated ? ~std::uint64_t{ 0 } : 0;

                const auto holds = bp.delay == 0
                    ? ~( state[ x ] ^ state[ y ] ^ neg ) & ~( next[ x ] ^ next[ y ] ^ neg ) & ( state[ x ] ^ next[ x ] )
                    : ~( next[ y ] ^ state[ x ] ^ neg ) & ( state[ y ] ^ next[ y ] );

                bp.simulated = holds != 0;
            }

            state = std::move( next );
        }
    }
    return pairs;
}

// Keep-by-simulation part of --filter-pairs for words: which pairs of the
// quadratically many signals of pairs show their relation non-trivially on
// simulated paths? Simulation starts in random states (frames over-approximate
// paths from all states), and for every threshold also with the word just
// below it. A pair of words is recorded if some simulated path of 1 .. 32
// steps changes both by the same nonzero difference (cross signals), a
// (threshold, word) pair if some path crossing the threshold changes the word
// by w' - K != 0 (offset signals). The verifier decides the other pairs by
// SAT.
void simulate_word_pairs( const context& ctx, std::vector< word >& words )
{
    const auto& aig = *ctx.preprocessed_aiger.aig;
    constexpr int steps = 32;
    auto rng = std::mt19937_64{ 3 };

    auto lit_of = std::unordered_map< int, unsigned >{};
    for ( const auto& [ lit, var ] : ctx.state_vars_table )
        lit_of.emplace( var.id(), lit );

    auto latch_index = std::unordered_map< unsigned, unsigned >{};
    for ( auto i = 0u; i < aig.num_latches; ++i )
        latch_index.emplace( aig.latches[ i ].lit, i );

    auto values = std::vector< std::uint64_t >( aig.maxvar + 1, 0 );
    const auto get = [ & ]( unsigned lit )
    {
        const auto v = values[ aiger_lit2var( lit ) ];
        return aiger_sign( lit ) ? ~v : v;
    };

    // Word values: trace[ run ][ step ][ word ][ lane ].
    using trace = std::vector< std::vector< std::array< std::uint64_t, 64 > > >;

    const auto simulate = [ & ]( int forced_word, std::uint64_t below ) -> trace
    {
        auto current = std::vector< std::uint64_t >( aig.num_latches );
        for ( auto& v : current )
            v = rng();

        if ( forced_word >= 0 )
        {
            // Lanes start with the word at below - 1 - r for small r.
            const auto& bits = words[ forced_word ].bits;
            const auto n = static_cast< int >( bits.size() );

            for ( int lane = 0; lane < 64; ++lane )
            {
                const auto value = below - 1 - ( rng() % 16 );

                for ( int p = 0; p < n; ++p )
                {
                    const auto i = latch_index.at( lit_of.at( bits[ p ].id() ) );
                    const auto bit = ( value >> ( n - 1 - p ) ) & 1;
                    current[ i ] = ( current[ i ] & ~( std::uint64_t{ 1 } << lane ) ) | ( bit << lane );
                }
            }
        }

        auto result = trace( steps + 1, std::vector< std::array< std::uint64_t, 64 > >( words.size() ) );

        for ( int step = 0; step <= steps; ++step )
        {
            for ( std::size_t w = 0; w < words.size(); ++w )
            {
                const auto& bits = words[ w ].bits;
                const auto n = static_cast< int >( bits.size() );

                for ( int lane = 0; lane < 64; ++lane )
                {
                    auto value = std::uint64_t{ 0 };

                    for ( int p = 0; p < n; ++p )
                    {
                        const auto i = latch_index.at( lit_of.at( bits[ p ].id() ) );
                        value = ( value << 1 ) | ( ( current[ i ] >> lane ) & 1 );
                    }

                    result[ step ][ w ][ lane ] = value;
                }
            }

            if ( step == steps )
                break;

            for ( auto i = 0u; i < aig.num_inputs; ++i )
                values[ aiger_lit2var( aig.inputs[ i ].lit ) ] = rng();
            for ( auto i = 0u; i < aig.num_latches; ++i )
                values[ aiger_lit2var( aig.latches[ i ].lit ) ] = current[ i ];
            for ( auto i = 0u; i < aig.num_ands; ++i )
                values[ aiger_lit2var( aig.ands[ i ].lhs ) ] = get( aig.ands[ i ].rhs0 ) & get( aig.ands[ i ].rhs1 );
            for ( auto i = 0u; i < aig.num_latches; ++i )
                current[ i ] = get( aig.latches[ i ].next );
        }

        return result;
    };

    const auto usable = [ & ]( const word& w ){ return w.bits.size() <= 63 && std::ranges::all_of( w.bits,
        [ & ]( variable v ){ return lit_of.contains( v.id() ); } ); };

    // Bounded work: gate evaluations and pair checks.
    auto same_width_pairs = std::size_t{ 0 };
    for ( std::size_t w = 0; w < words.size(); ++w )
        for ( std::size_t v = w + 1; v < words.size(); ++v )
            same_width_pairs += words[ w ].bits.size() == words[ v ].bits.size() ? 1 : 0;

    if ( words.empty() || !std::ranges::all_of( words, usable ) ||
         ( aig.num_ands + aig.num_latches ) * steps * 4 > 200'000'000 || same_width_pairs * steps * steps * 32 > 500'000'000 )
        return;

    const auto mask = [ & ]( std::size_t w ){ return ( std::uint64_t{ 1 } << words[ w ].bits.size() ) - 1; };
    const auto random_runs = std::vector< trace >{ simulate( -1, 0 ), simulate( -1, 0 ) };

    // Cross pairs.

    for ( std::size_t w = 0; w < words.size(); ++w )
    {
        for ( std::size_t v = w + 1; v < words.size(); ++v )
        {
            if ( words[ w ].bits.size() != words[ v ].bits.size() )
                continue;

            auto kept = false;

            for ( const auto& run : random_runs )
                for ( int t = 0; t < steps && !kept; ++t )
                    for ( int k = 1; t + k <= steps && !kept; ++k )
                        for ( int lane = 0; lane < 64 && !kept; ++lane )
                        {
                            const auto dw = ( run[ t + k ][ w ][ lane ] - run[ t ][ w ][ lane ] ) & mask( w );
                            const auto dv = ( run[ t + k ][ v ][ lane ] - run[ t ][ v ][ lane ] ) & mask( v );
                            kept = dw != 0 && dw == dv;
                        }

            if ( kept )
                words[ w ].simulated_cross.push_back( static_cast< int >( v ) );
        }
    }

    // Offset pairs (threshold of w, other word v of the same width).
    for ( std::size_t w = 0; w < words.size(); ++w )
    {
        for ( const auto value : words[ w ].thresholds )
        {
            const auto run = simulate( static_cast< int >( w ), value );

            for ( std::size_t v = 0; v < words.size(); ++v )
            {
                if ( v == w || words[ v ].bits.size() != words[ w ].bits.size() )
                    continue;

                auto kept = false;

                for ( int t = 0; t < steps && !kept; ++t )
                    for ( int k = 1; t + k <= steps && !kept; ++k )
                        for ( int lane = 0; lane < 64 && !kept; ++lane )
                        {
                            const auto a = run[ t ][ w ][ lane ];
                            const auto b = run[ t + k ][ w ][ lane ];
                            const auto dv = ( run[ t + k ][ v ][ lane ] - run[ t ][ v ][ lane ] ) & mask( v );
                            kept = a < value && value <= b && dv != 0 && dv == ( ( b - value ) & mask( w ) );
                        }

                if ( kept )
                    words[ w ].simulated_offsets.emplace_back( value, static_cast< int >( v ) );
            }
        }
    }

}

// The gates of the cone of the error and the next-state functions of the
// state variables, for simulation (see circuit).
std::shared_ptr< const circuit > build_circuit( const context& ctx )
{
    const auto& info = ctx.preprocessed_aiger;
    const auto& aig = *info.aig;
    auto result = std::make_shared< circuit >();

    const auto operand = [ & ]( aiger_literal lit ) -> circuit::operand
    {
        if ( lit == aiger_false || is_false( info, lit ) )
            return { literal{ variable{ 1 } }, 0 };
        if ( lit == aiger_true || is_true( info, lit ) )
            return { literal{ variable{ 1 } }, 1 };
        return { from_aiger_lit( ctx, lit ), -1 };
    };

    for ( auto i = 0u; i < aig.num_ands; ++i )
    {
        const auto& g = aig.ands[ i ];

        if ( !influences_error( info, g.lhs ) )
            continue;

        result->gates.push_back( { from_aiger_lit( ctx, g.lhs ).var(), operand( g.rhs0 ), operand( g.rhs1 ) } );
    }

    result->next.resize( static_cast< std::size_t >( ctx.state_vars.size() ) );

    for ( auto i = 0u; i < aig.num_latches; ++i )
    {
        const auto& latch = aig.latches[ i ];
        const auto it = ctx.state_vars_table.find( latch.lit );

        if ( it == ctx.state_vars_table.end() )
            continue;

        result->next[ static_cast< std::size_t >( ctx.state_vars.offset( it->second ) ) ] = operand( latch.next );
    }

    return result;
}

std::vector< word > build_words( const context& ctx )
{
    const auto& aig = *ctx.preprocessed_aiger.aig;
    auto bits = std::map< std::string, std::vector< std::pair< unsigned long, variable > > >{};

    for ( auto i = 0u; i < aig.num_latches; ++i )
    {
        const auto& latch = aig.latches[ i ];

        if ( latch.name == nullptr )
            continue;

        const auto it = ctx.state_vars_table.find( latch.lit );

        if ( it == ctx.state_vars_table.end() )
            continue;

        const auto name = std::string_view{ latch.name };

        if ( name.size() < 4 || name.back() != ']' )
            continue;

        const auto open = name.rfind( '[' );

        if ( open == std::string_view::npos || open == 0 || open + 2 >= name.size() )
            continue;

        const auto digits = name.substr( open + 1, name.size() - open - 2 );

        if ( !std::ranges::all_of( digits, []( char ch ){ return ch >= '0' && ch <= '9'; } ) )
            continue;

        bits[ std::string{ name.substr( 0, open ) } ].emplace_back( std::stoul( std::string{ digits } ), it->second );
    }

    auto words = std::vector< word >{};

    for ( auto& [ name, entries ] : bits )
    {
        if ( entries.size() < 2 )
            continue;

        std::ranges::sort( entries, std::greater{}, []( const auto& e ){ return e.first; } );

        auto w = word{ name, {} };

        for ( const auto& [ index, var ] : entries )
            w.bits.push_back( var );

        words.push_back( std::move( w ) );
    }

    detect_thresholds( ctx, words );

    simulate_word_pairs( ctx, words );

    return words;
}

cnf_formula build_error( const context& ctx )
{
    const auto& aiger = ctx.preprocessed_aiger;
    const auto error_literal = get_error_literal( aiger );

    if ( is_true( aiger, error_literal ) )
        return cnf_formula::constant( true );
    if ( is_false( aiger, error_literal ) )
        return cnf_formula::constant( false );

    auto error = clausify_subgraph( ctx, { error_literal } );

    // An error happens when the error literal is true.
    error.add_clause( from_aiger_lit( ctx, error_literal ) );

    return error;
}

}

std::expected< aiger_info, std::string > make_aiger_info( aiger& aig )
{
    if ( aig.num_outputs + aig.num_bad != 1 )
        return std::unexpected( std::format( "The input AIG has to contain precisely"
                                             " one output (aiger <1.9) or precisely one bad specification"
                                             " (aiger 1.9). The input contains {} outputs and {} bad specifications.",
                                             aig.num_outputs, aig.num_bad ));

    if ( aig.num_fairness > 0 || aig.num_justice > 0 || aig.num_constraints > 0 )
        return std::unexpected( "Aiger justice constraints, fairness properties and invariant"
                                " constraints are not supported." );

    // The function clausify_subgraph depends on ordering of ANDs where each
    // line refers only to literals from previous lines. This, among other
    // things, is ensured by reencoding the AIG.

    if ( aiger_is_reencoded( &aig ) == 0 )
        aiger_reencode( &aig );

    auto info = aiger_info{ .aig = &aig };

    propagate_trues( info );
    determine_coi( info );

    return info;
}

context make_context( variable_store& store, const aiger_info& info )
{
    assert( info.aig->num_inputs <= std::numeric_limits< int >::max() );
    assert( info.aig->num_latches <= std::numeric_limits< int >::max() );
    assert( info.aig->num_ands <= std::numeric_limits< int >::max() );

    auto num_state_vars = 0;

    for ( auto i = 0u; i < info.aig->num_latches; ++i )
        if ( influences_error( info, info.aig->latches[ i ].lit ) )
            ++num_state_vars;

    const auto input_vars = store.make_range( static_cast< int >( info.aig->num_inputs ) );
    const auto state_vars = store.make_range( num_state_vars );
    const auto next_state_vars = store.make_range( num_state_vars );
    const auto and_vars = store.make_range( static_cast< int >( info.aig->num_ands ) );

    auto state_vars_table = std::unordered_map< aiger_literal, variable >{};
    auto j = 0;

    for ( auto i = 0u; i < info.aig->num_latches; ++i )
        if ( const auto lit = info.aig->latches[ i ].lit; influences_error( info, lit ) )
            state_vars_table.emplace( lit, state_vars.nth( j++ ) );

    return context
    {
        .preprocessed_aiger = info,
        .input_vars = input_vars,
        .state_vars = state_vars,
        .next_state_vars = next_state_vars,
        .and_vars = and_vars,
        .state_vars_table = std::move( state_vars_table )
    };
}

transition_system build_from_context( const context& ctx )
{
    auto initial_cube = std::vector< bool >{};
    auto latch_resets = std::vector< std::optional< bool > >{};
    auto latch_vars = std::vector< std::optional< variable > >{};

    for ( auto i = 0u; i < ctx.preprocessed_aiger.aig->num_latches; ++i )
    {
        const auto& latch = ctx.preprocessed_aiger.aig->latches[ i ];

        if ( aiger_is_constant( latch.reset ) )
        {
            initial_cube.push_back( latch.reset == aiger_true );
            latch_resets.emplace_back( latch.reset == aiger_true );
        }
        else
            latch_resets.emplace_back();

        if ( const auto it = ctx.state_vars_table.find( latch.lit ); it != ctx.state_vars_table.end() )
            latch_vars.emplace_back( it->second );
        else
            latch_vars.emplace_back();
    }

    auto system = transition_system
    {
        ctx.input_vars, ctx.state_vars, ctx.next_state_vars, ctx.and_vars, std::move( initial_cube ),
        build_init( ctx ), build_trans( ctx ), build_error( ctx ), build_words( ctx ),
        std::move( latch_resets ), std::move( latch_vars )
    };
    system.set_bit_pairs( simulate_bit_pairs( ctx ) );
    system.set_circuit( build_circuit( ctx ) );
    return system;
}

std::expected< transition_system, std::string > build_from_aiger( variable_store& store, aiger& aig )
{
    return make_aiger_info( aig ).transform( [ & ]( const aiger_info& info )
    {
        return build_from_context( make_context( store, info ) );
    } );
}

}

// NOLINTEND(cppcoreguidelines-pro-bounds-pointer-arithmetic)
