#include "common.hpp"
#include "signals.hpp"
#include "solver.hpp"

TEST_CASE( "Relational signals agree with their definition" )
{
    auto store = variable_store{};
    const auto a = store.make_range( 3 );
    const auto b = store.make_range( 3 );

    // One word over a, bits ordered from the most significant one (a[2]).
    const auto sigs = relational_signals{ { word{ "x", { a.nth( 2 ), a.nth( 1 ), a.nth( 0 ) } } } };
    REQUIRE( sigs.size() == 6 );

    const auto range = store.make_range( sigs.size() );
    const auto defs = sigs.define( range, []( variable v ){ return v; },
                                   [ & ]( variable v ){ return b.nth( a.offset( v ) ); } );

    for ( int bits = 0; bits < 64; ++bits )
    {
        auto slv = solver{};
        slv.assert_formula( defs );

        auto ca = std::vector< literal >{};
        auto cb = std::vector< literal >{};

        for ( int i = 0; i < 3; ++i )
        {
            ca.emplace_back( a.nth( i ), ( bits >> i ) & 1 );
            cb.emplace_back( a.nth( i ), ( bits >> ( i + 3 ) ) & 1 ); // b as a cube over a's variables
        }

        auto query = slv.query();

        for ( int i = 0; i < 3; ++i )
        {
            query.assume( ca[ i ] );
            query.assume( literal{ b.nth( i ), cb[ i ].positive() } );
        }

        REQUIRE( query.is_sat() );

        const auto x = ( bits & 7 );
        const auto y = ( bits >> 3 );

        for ( int k = 0; k < sigs.size(); ++k )
        {
            const auto value = sigs.evaluate( k, ca, cb );
            REQUIRE( value.has_value() );
            REQUIRE( *value == slv.is_true_in_model( range.nth( k ) ) );
        }

        // The prefix down to the least significant bit is equality.
        REQUIRE( *sigs.evaluate( sigs.prefix_index( 0, 2 ), ca, cb ) == ( x == y ) );
    }
}

TEST_CASE( "Relational signals on partial cubes" )
{
    auto store = variable_store{};
    const auto a = store.make_range( 3 );
    const auto sigs = relational_signals{ { word{ "x", { a.nth( 2 ), a.nth( 1 ), a.nth( 0 ) } } } };

    // a = 1?0, b = 0?0: the top bits differ, the middle one is unknown.
    const auto ca = std::vector{ literal{ a.nth( 0 ), false }, literal{ a.nth( 2 ), true } };
    const auto cb = std::vector{ literal{ a.nth( 0 ), false }, literal{ a.nth( 2 ), false } };

    REQUIRE( sigs.evaluate( sigs.equality_index( 0, 0 ), ca, cb ) == false );
    REQUIRE( !sigs.evaluate( sigs.equality_index( 0, 1 ), ca, cb ).has_value() );
    REQUIRE( sigs.evaluate( sigs.equality_index( 0, 2 ), ca, cb ) == true );

    // Every prefix contains the differing top bit.
    for ( int i = 0; i < 3; ++i )
        REQUIRE( sigs.evaluate( sigs.prefix_index( 0, i ), ca, cb ) == false );
}
