#include "signals.hpp"
#include <algorithm>

namespace
{

std::optional< bool > value_in( std::span< const literal > cube, variable var )
{
    const auto it = std::ranges::lower_bound( cube, literal{ var, false }, cube_literal_lt );

    if ( it == cube.end() || it->var() != var )
        return {};

    return it->positive();
}

}

relational_signals::relational_signals( std::vector< word > words ) : _words{ std::move( words ) }
{
    for ( int w = 0; w < static_cast< int >( _words.size() ); ++w )
    {
        const auto n = static_cast< int >( _words[ w ].bits.size() );

        _first.push_back( static_cast< int >( _signals.size() ) );

        for ( int i = 0; i < n; ++i )
            _signals.push_back( { w, kind::equality, i } );

        for ( int i = 0; i < n; ++i )
            _signals.push_back( { w, kind::prefix, i } );
    }
}

cnf_formula relational_signals::define( variable_range range, const std::function< variable( variable ) >& a,
                                        const std::function< variable( variable ) >& b ) const
{
    assert( range.size() == size() );

    auto f = cnf_formula{};

    for ( int k = 0; k < size(); ++k )
    {
        const auto& sig = _signals[ k ];
        const auto bit = _words[ sig.word ].bits[ sig.position ];
        const auto s = literal{ range.nth( k ) };

        if ( sig.type == kind::equality )
        {
            // s <-> ( x <-> y )
            const auto x = literal{ a( bit ) };
            const auto y = literal{ b( bit ) };

            f.add_clause( !s, !x, y );
            f.add_clause( !s, x, !y );
            f.add_clause( s, x, y );
            f.add_clause( s, !x, !y );
        }
        else
        {
            const auto e = literal{ range.nth( equality_index( sig.word, sig.position ) ) };

            if ( sig.position == 0 )
            {
                // P_0 <-> e_0
                f.add_clause( !s, e );
                f.add_clause( s, !e );
            }
            else
            {
                // P_i <-> P_{i-1} /\ e_i
                const auto prev = literal{ range.nth( prefix_index( sig.word, sig.position - 1 ) ) };

                f.add_clause( !s, prev );
                f.add_clause( !s, e );
                f.add_clause( s, !prev, !e );
            }
        }
    }

    return f;
}

std::optional< bool > relational_signals::evaluate( int k, std::span< const literal > a,
                                                    std::span< const literal > b ) const
{
    const auto& sig = _signals[ k ];
    const auto& bits = _words[ sig.word ].bits;

    const auto equal = [ & ]( int position ) -> std::optional< bool >
    {
        const auto x = value_in( a, bits[ position ] );
        const auto y = value_in( b, bits[ position ] );

        if ( !x.has_value() || !y.has_value() )
            return {};

        return *x == *y;
    };

    if ( sig.type == kind::equality )
        return equal( sig.position );

    // A prefix is false as soon as some of its bits is known to differ, and
    // true only if all of them are known to be equal.
    auto known = true;

    for ( int i = 0; i <= sig.position; ++i )
    {
        const auto e = equal( i );

        if ( e.has_value() && !*e )
            return false;

        known = known && e.has_value();
    }

    if ( !known )
        return {};

    return true;
}

std::string relational_signals::name( int k ) const
{
    const auto& sig = _signals[ k ];
    const auto& w = _words[ sig.word ].name;

    if ( sig.type == kind::equality )
        return std::format( "e({}:{})", w, sig.position );

    return std::format( "P({}:0..{})", w, sig.position );
}

std::vector< literal > relational_signals::evaluate_all( variable_range range, std::span< const literal > a,
                                                         std::span< const literal > b ) const
{
    auto result = std::vector< literal >{};

    for ( int k = 0; k < size(); ++k )
        if ( const auto v = evaluate( k, a, b ); v.has_value() )
            result.emplace_back( range.nth( k ), *v );

    return result;
}
