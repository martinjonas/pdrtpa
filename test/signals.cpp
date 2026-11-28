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

TEST_CASE( "Difference signals agree with subtraction" )
{
    auto store = variable_store{};
    const auto a = store.make_range( 6 ); // Two words x (0..2) and y (3..5)
    const auto b = store.make_range( 6 );

    const auto x = word{ "x", { a.nth( 2 ), a.nth( 1 ), a.nth( 0 ) } };
    const auto y = word{ "y", { a.nth( 5 ), a.nth( 4 ), a.nth( 3 ) } };
    const auto sigs = relational_signals{ { x, y }, true };

    REQUIRE( sigs.has_differences() );
    REQUIRE( sigs.pairs().size() == 1 );

    const auto range = store.make_range( sigs.size() );
    const auto defs = sigs.define( range, []( variable v ){ return v; },
                                   [ & ]( variable v ){ return b.nth( a.offset( v ) ); } );

    // Random-ish but exhaustive over x and y separately: all 64 pairs for x,
    // with y fixed by a simple function of them.
    for ( int m = 0; m < 64; ++m )
    {
        const int ax = m & 7, bx = m >> 3;
        const int ay = ( m * 5 ) & 7, by = ( m * 3 + 1 ) & 7;

        auto slv = solver{};
        slv.assert_formula( defs );

        auto ca = std::vector< literal >{};
        auto cb = std::vector< literal >{};

        for ( int i = 0; i < 3; ++i )
        {
            ca.emplace_back( a.nth( i ), ( ax >> i ) & 1 );
            cb.emplace_back( a.nth( i ), ( bx >> i ) & 1 );
        }

        for ( int i = 0; i < 3; ++i )
        {
            ca.emplace_back( a.nth( 3 + i ), ( ay >> i ) & 1 );
            cb.emplace_back( a.nth( 3 + i ), ( by >> i ) & 1 );
        }

        auto query = slv.query();

        for ( int i = 0; i < 6; ++i )
        {
            query.assume( ca[ i ] );
            query.assume( literal{ b.nth( i ), cb[ i ].positive() } );
        }

        REQUIRE( query.is_sat() );

        const int dx = ( bx - ax ) & 7;
        const int dy = ( by - ay ) & 7;

        for ( int k = 0; k < sigs.size(); ++k )
        {
            const auto& sig = sigs.get( k );
            const auto value = sigs.evaluate( k, ca, cb );

            if ( sig.type == relational_signals::kind::borrow )
            {
                REQUIRE( !value.has_value() );
                continue;
            }

            REQUIRE( value.has_value() );
            REQUIRE( *value == slv.is_true_in_model( range.nth( k ) ) );
        }

        // Position 0 is the most significant bit.
        for ( int i = 0; i < 3; ++i )
        {
            REQUIRE( *sigs.evaluate( sigs.difference_index( 0, i ), ca, cb ) == ( ( ( dx >> ( 2 - i ) ) & 1 ) == 1 ) );
            REQUIRE( *sigs.evaluate( sigs.difference_index( 1, i ), ca, cb ) == ( ( ( dy >> ( 2 - i ) ) & 1 ) == 1 ) );
        }
    }
}

TEST_CASE( "Threshold signals agree with comparison and subtraction" )
{
    auto store = variable_store{};
    const auto a = store.make_range( 6 ); // Two words x (0..2) and y (3..5)
    const auto b = store.make_range( 6 );

    for ( const std::uint64_t k_value : { 1u, 3u, 5u, 6u, 7u } )
    {
        auto x = word{ "x", { a.nth( 2 ), a.nth( 1 ), a.nth( 0 ) } };
        x.thresholds = { k_value };
        const auto y = word{ "y", { a.nth( 5 ), a.nth( 4 ), a.nth( 3 ) } };
        const auto sigs = relational_signals{ { x, y }, true };

        REQUIRE( sigs.thresholds().size() == 1 );

        const auto range = store.make_range( sigs.size() );
        const auto defs = sigs.define( range, []( variable v ){ return v; },
                                       [ & ]( variable v ){ return b.nth( a.offset( v ) ); } );
        const int K = static_cast< int >( k_value );

        for ( int m = 0; m < 512; m += 3 )
        {
            const int ax = m & 7, bx = ( m >> 3 ) & 7, ay = ( m >> 6 ) & 7, by = ( m * 7 + 2 ) & 7;

            auto slv = solver{};
            slv.assert_formula( defs );

            auto ca = std::vector< literal >{};
            auto cb = std::vector< literal >{};

            for ( int i = 0; i < 3; ++i )
            {
                ca.emplace_back( a.nth( i ), ( ax >> i ) & 1 );
                cb.emplace_back( a.nth( i ), ( bx >> i ) & 1 );
            }

            for ( int i = 0; i < 3; ++i )
            {
                ca.emplace_back( a.nth( 3 + i ), ( ay >> i ) & 1 );
                cb.emplace_back( a.nth( 3 + i ), ( by >> i ) & 1 );
            }

            auto query = slv.query();

            for ( int i = 0; i < 6; ++i )
            {
                query.assume( ca[ i ] );
                query.assume( literal{ b.nth( i ), cb[ i ].positive() } );
            }

            REQUIRE( query.is_sat() );

            for ( int k = 0; k < sigs.size(); ++k )
            {
                const auto& sig = sigs.get( k );
                const auto value = sigs.evaluate( k, ca, cb );

                using kind = relational_signals::kind;

                if ( sig.type == kind::borrow || sig.type == kind::borrow_a || sig.type == kind::borrow_b )
                {
                    REQUIRE( !value.has_value() );
                    continue;
                }

                REQUIRE( value.has_value() );
                REQUIRE( *value == slv.is_true_in_model( range.nth( k ) ) );
            }

            REQUIRE( *sigs.evaluate( sigs.at_least_a_index( 0 ), ca, cb ) == ( ax >= K ) );
            REQUIRE( *sigs.evaluate( sigs.at_least_b_index( 0 ), ca, cb ) == ( bx >= K ) );

            const int offset = ( bx - K ) & 7;

            for ( int i = 0; i < 3; ++i )
                REQUIRE( *sigs.evaluate( sigs.offset_index( 0, i ), ca, cb ) == ( ( ( offset >> ( 2 - i ) ) & 1 ) == 1 ) );

            // Offset prefix over all bits: y' - y == x' - K.
            REQUIRE( *sigs.evaluate( sigs.offset_prefix_index( 0, 0, 2 ), ca, cb ) == ( ( ( by - ay ) & 7 ) == offset ) );
        }
    }
}

TEST_CASE( "Pair signals agree with their definition" )
{
    auto store = variable_store{};
    const auto a = store.make_range( 2 ); // x = 0, y = 1
    const auto b = store.make_range( 2 );

    const auto pairs = std::vector< bit_pair >{ { a.nth( 0 ), a.nth( 1 ), false, 0 }, { a.nth( 0 ), a.nth( 1 ), true, 1 } };
    const auto sigs = relational_signals{ {}, false, pairs };

    REQUIRE( sigs.size() == 3 ); // pair_a, pair_b of the first, pair_ab of the second

    const auto range = store.make_range( sigs.size() );
    const auto defs = sigs.define( range, []( variable v ){ return v; },
                                   [ & ]( variable v ){ return b.nth( a.offset( v ) ); } );

    for ( int m = 0; m < 16; ++m )
    {
        const bool ax = m & 1, ay = m & 2, bx = m & 4, by = m & 8;
        const auto ca = std::vector< literal >{ literal{ a.nth( 0 ), ax }, literal{ a.nth( 1 ), ay } };
        const auto cb = std::vector< literal >{ literal{ a.nth( 0 ), bx }, literal{ a.nth( 1 ), by } };

        auto slv = solver{};
        slv.assert_formula( defs );
        REQUIRE( slv.query().assume( ca ).assume( std::vector< literal >{ literal{ b.nth( 0 ), bx }, literal{ b.nth( 1 ), by } } ).is_sat() );

        const auto expected = std::vector< bool >{ ay == ax, by == bx, by == !ax };

        for ( int k = 0; k < sigs.size(); ++k )
        {
            REQUIRE( sigs.evaluate( k, ca, cb ) == std::optional< bool >{ expected[ k ] } );
            REQUIRE( slv.is_true_in_model( range.nth( k ) ) == expected[ k ] );
        }
    }
}
