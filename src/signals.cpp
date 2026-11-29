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

// s <-> ( x <-> y )
void define_equivalence( cnf_formula& f, literal s, literal x, literal y )
{
    f.add_clause( !s, !x, y );
    f.add_clause( !s, x, !y );
    f.add_clause( s, x, y );
    f.add_clause( s, !x, !y );
}

// s <-> ( prev /\ e ), or s <-> e if there is no prev
void define_prefix( cnf_formula& f, literal s, std::optional< literal > prev, literal e )
{
    if ( !prev.has_value() )
    {
        f.add_clause( !s, e );
        f.add_clause( s, !e );
        return;
    }

    f.add_clause( !s, *prev );
    f.add_clause( !s, e );
    f.add_clause( s, !*prev, !e );
}

// s <-> ( x \/ y )
void define_or( cnf_formula& f, literal s, literal x, literal y )
{
    f.add_clause( !s, x, y );
    f.add_clause( s, !x );
    f.add_clause( s, !y );
}

// s <-> majority( x, y, z )
void define_majority( cnf_formula& f, literal s, literal x, literal y, literal z )
{
    f.add_clause( !s, x, y );
    f.add_clause( !s, x, z );
    f.add_clause( !s, y, z );
    f.add_clause( s, !x, !y );
    f.add_clause( s, !x, !z );
    f.add_clause( s, !y, !z );
}

// s <-> x xor y xor z
void define_xor3( cnf_formula& f, literal s, literal x, literal y, literal z )
{
    for ( int m = 0; m < 8; ++m )
    {
        const bool vx = ( m & 1 ) != 0;
        const bool vy = ( m & 2 ) != 0;
        const bool vz = ( m & 4 ) != 0;
        const bool parity = vx ^ vy ^ vz;

        // Forbid x = vx, y = vy, z = vz, s = !parity.
        const auto clause = std::vector< literal >{ vx ? !x : x, vy ? !y : y, vz ? !z : z, parity ? s : !s };
        f.add_clause( clause );
    }
}

}

relational_signals::relational_signals( std::vector< word > words, bool with_differences,
                                        std::vector< bit_pair > bit_pairs, const pair_filter* filter ) :
    _words{ std::move( words ) }, _bit_pairs{ std::move( bit_pairs ) }
{
    // Pairs first: they do not depend on other signals.
    for ( int k = 0; k < static_cast< int >( _bit_pairs.size() ); ++k )
    {
        if ( _bit_pairs[ k ].delay == 0 )
        {
            _signals.push_back( { -1, -1, kind::pair_a, 0, -1, k } );
            _signals.push_back( { -1, -1, kind::pair_b, 0, -1, k } );
        }
        else
            _signals.push_back( { -1, -1, kind::pair_ab, 0, -1, k } );
    }

    const auto n_words = static_cast< int >( _words.size() );

    for ( int w = 0; w < n_words; ++w )
    {
        _first.push_back( size() );

        for ( int i = 0; i < width( w ); ++i )
            _signals.push_back( { w, -1, kind::equality, i } );

        for ( int i = 0; i < width( w ); ++i )
            _signals.push_back( { w, -1, kind::prefix, i } );
    }

    if ( !with_differences )
        return;

    for ( int w = 0; w < n_words; ++w )
    {
        _first_diff.push_back( size() );

        for ( int i = width( w ) - 1; i >= 0; --i )
            _signals.push_back( { w, -1, kind::borrow, i } );

        for ( int i = 0; i < width( w ); ++i )
            _signals.push_back( { w, -1, kind::difference, i } );
    }

    for ( int w = 0; w < n_words; ++w )
    {
        for ( int v = w + 1; v < n_words; ++v )
        {
            // Single bits form pairs as bit_pairs (if at all).
            if ( width( w ) != width( v ) || width( w ) == 1 || ( filter != nullptr && !filter->cross( w, v ) ) )
                continue;

            _pairs.push_back( { w, v, size() } );

            for ( int i = 0; i < width( w ); ++i )
                _signals.push_back( { w, v, kind::cross_equality, i } );

            for ( int i = 0; i < width( w ); ++i )
                _signals.push_back( { w, v, kind::cross_prefix, i } );
        }
    }

    for ( int w = 0; w < n_words; ++w )
    {
        for ( const auto value : _words[ w ].thresholds )
        {
            const auto t = static_cast< int >( _thresholds.size() );
            const auto n = width( w );

            if ( n > 64 || value == 0 || ( n < 64 && value >= ( std::uint64_t{ 1 } << n ) ) )
                continue;

            _thresholds.push_back( { w, value, size(), {}, {} } );

            for ( int i = n - 1; i >= 0; --i )
                _signals.push_back( { w, -1, kind::borrow_a, i, t } );
            _signals.push_back( { w, -1, kind::at_least_a, 0, t } );
            for ( int i = n - 1; i >= 0; --i )
                _signals.push_back( { w, -1, kind::borrow_b, i, t } );
            _signals.push_back( { w, -1, kind::at_least_b, 0, t } );
            for ( int i = 0; i < n; ++i )
                _signals.push_back( { w, -1, kind::offset, i, t } );

            for ( int v = 0; v < n_words; ++v )
            {
                if ( v == w || width( v ) != n || ( filter != nullptr && !filter->offset( w, value, v ) ) )
                    continue;

                _thresholds[ t ].others.push_back( v );
                _thresholds[ t ].others_first.push_back( size() );

                for ( int i = 0; i < n; ++i )
                    _signals.push_back( { w, v, kind::offset_equality, i, t } );
                for ( int i = 0; i < n; ++i )
                    _signals.push_back( { w, v, kind::offset_prefix, i, t } );
            }
        }
    }
}

std::vector< std::pair< int, int > > relational_signals::pairs() const
{
    auto result = std::vector< std::pair< int, int > >{};

    for ( const auto& p : _pairs )
        result.emplace_back( p.first_word, p.second_word );

    return result;
}

cnf_formula relational_signals::define( variable_range range, const std::function< variable( variable ) >& a,
                                        const std::function< variable( variable ) >& b,
                                        const std::function< bool( int ) >& include ) const
{
    assert( range.size() == size() );

    auto f = cnf_formula{};
    const auto sig = [ & ]( int k ){ return literal{ range.nth( k ) }; };

    for ( int k = 0; k < size(); ++k )
    {
        if ( include && !include( k ) )
            continue;

        const auto& s = _signals[ k ];

        if ( s.pair >= 0 )
        {
            const auto& bp = _bit_pairs[ s.pair ];
            const auto x = s.type == kind::pair_b ? b( bp.x ) : a( bp.x );
            const auto y = s.type == kind::pair_a ? a( bp.y ) : b( bp.y );
            define_equivalence( f, sig( k ), literal{ y }, literal{ x, !bp.negated } );
            continue;
        }

        const auto n = width( s.word );

        switch ( s.type )
        {
            case kind::equality:
            {
                const auto bit = _words[ s.word ].bits[ s.position ];
                define_equivalence( f, sig( k ), literal{ a( bit ) }, literal{ b( bit ) } );
                break;
            }
            case kind::prefix:
            {
                const auto prev = s.position == 0 ? std::optional< literal >{}
                                                  : std::optional{ sig( prefix_index( s.word, s.position - 1 ) ) };
                define_prefix( f, sig( k ), prev, sig( equality_index( s.word, s.position ) ) );
                break;
            }
            case kind::borrow:
            {
                // The borrow into the bit at the position, of b - a.
                if ( s.position == n - 1 )
                {
                    f.add_clause( !sig( k ) );
                    break;
                }

                const auto lower = _words[ s.word ].bits[ s.position + 1 ];
                define_majority( f, sig( k ), !literal{ b( lower ) }, literal{ a( lower ) },
                                 sig( borrow_index( s.word, s.position + 1 ) ) );
                break;
            }
            case kind::difference:
            {
                const auto bit = _words[ s.word ].bits[ s.position ];
                define_xor3( f, sig( k ), literal{ a( bit ) }, literal{ b( bit ) },
                             sig( borrow_index( s.word, s.position ) ) );
                break;
            }
            case kind::cross_equality:
                define_equivalence( f, sig( k ), sig( difference_index( s.word, s.position ) ),
                                    sig( difference_index( s.other_word, s.position ) ) );
                break;
            case kind::cross_prefix:
            case kind::offset_prefix:
            {
                // Prefixes directly follow the equalities they are made of.
                const auto prev = s.position == 0 ? std::optional< literal >{} : std::optional{ sig( k - 1 ) };
                define_prefix( f, sig( k ), prev, sig( k - n ) );
                break;
            }
            case kind::borrow_a:
            case kind::borrow_b:
            {
                // The borrow into the bit at the position, of x - K.
                if ( s.position == n - 1 )
                {
                    f.add_clause( !sig( k ) );
                    break;
                }

                const auto& map = s.type == kind::borrow_a ? a : b;
                const auto x = literal{ map( _words[ s.word ].bits[ s.position + 1 ] ) };
                const auto bit = threshold_bit( s.threshold, s.position + 1 );

                // Borrows are stored from the least significant position, so
                // the borrow into the next lower bit directly precedes.
                if ( bit )
                    define_or( f, sig( k ), !x, sig( k - 1 ) );
                else
                    define_prefix( f, sig( k ), !x, sig( k - 1 ) );
                break;
            }
            case kind::at_least_a:
            case kind::at_least_b:
            {
                // No borrow out of the most significant bit; the borrow into
                // it directly precedes this signal.
                const auto& map = s.type == kind::at_least_a ? a : b;
                const auto x = literal{ map( _words[ s.word ].bits[ 0 ] ) };
                if ( threshold_bit( s.threshold, 0 ) )
                    define_prefix( f, sig( k ), x, !sig( k - 1 ) );
                else
                    define_or( f, sig( k ), x, !sig( k - 1 ) );
                break;
            }
            case kind::offset:
            {
                const auto bit = _words[ s.word ].bits[ s.position ];
                const auto borrow = sig( borrow_b_index( s.threshold, s.position ) );
                const auto k_bit = threshold_bit( s.threshold, s.position );
                // offset = x xor k xor borrow
                define_equivalence( f, k_bit ? sig( k ) : !sig( k ), literal{ b( bit ) }, borrow );
                break;
            }
            case kind::offset_equality:
                define_equivalence( f, sig( k ), sig( difference_index( s.other_word, s.position ) ),
                                    sig( offset_index( s.threshold, s.position ) ) );
                break;
        }
    }

    return f;
}

namespace
{

// Three-valued majority: known iff two known arguments agree.
std::optional< bool > ternary_majority( std::optional< bool > x, std::optional< bool > y, std::optional< bool > z )
{
    const auto count = [ & ]( bool value )
    {
        return ( x == value ? 1 : 0 ) + ( y == value ? 1 : 0 ) + ( z == value ? 1 : 0 );
    };

    if ( count( true ) >= 2 )
        return true;
    if ( count( false ) >= 2 )
        return false;
    return {};
}

// The borrow out of a position of x - K, three-valued: for a bit k = 1 of K,
// not x or the previous borrow; for k = 0, not x and the previous borrow.
std::optional< bool > threshold_borrow( bool k, std::optional< bool > x, std::optional< bool > borrow )
{
    const auto not_x = x.has_value() ? std::optional< bool >{ !*x } : std::nullopt;

    if ( k )
    {
        if ( not_x == true || borrow == true )
            return true;
        if ( not_x == false && borrow == false )
            return false;
        return {};
    }

    if ( not_x == false || borrow == false )
        return false;
    if ( not_x == true && borrow == true )
        return true;
    return {};
}

} // namespace

std::vector< std::optional< bool > > relational_signals::differences( int word, std::span< const literal > a,
                                                                      std::span< const literal > b ) const
{
    const auto n = width( word );
    auto result = std::vector< std::optional< bool > >( static_cast< std::size_t >( n ) );
    auto borrow = std::optional< bool >{ false };

    // Three-valued: an unknown bit makes the borrow unknown, but it is known
    // again at the first position where the known bits decide it (the
    // borrow is the majority of x, not y and the previous borrow).
    for ( int i = n - 1; i >= 0; --i )
    {
        const auto x = value_in( a, _words[ word ].bits[ i ] );
        const auto y = value_in( b, _words[ word ].bits[ i ] );

        if ( x.has_value() && y.has_value() && borrow.has_value() )
            result[ i ] = *x ^ *y ^ *borrow;

        borrow = ternary_majority( x, y.has_value() ? std::optional< bool >{ !*y } : std::nullopt, borrow );
    }

    return result;
}

std::vector< std::optional< bool > > relational_signals::offsets( int t, std::span< const literal > b ) const
{
    const auto w = _thresholds[ t ].word;
    const auto n = width( w );
    auto result = std::vector< std::optional< bool > >( static_cast< std::size_t >( n ) );
    auto borrow = std::optional< bool >{ false };

    for ( int i = n - 1; i >= 0; --i )
    {
        const auto x = value_in( b, _words[ w ].bits[ i ] );
        const auto k = threshold_bit( t, i );

        if ( x.has_value() && borrow.has_value() )
            result[ i ] = *x ^ k ^ *borrow;

        borrow = threshold_borrow( k, x, borrow );
    }

    return result;
}

std::optional< bool > relational_signals::at_least( int t, std::span< const literal > cube ) const
{
    const auto w = _thresholds[ t ].word;
    auto borrow = std::optional< bool >{ false };

    for ( int i = width( w ) - 1; i >= 0; --i )
        borrow = threshold_borrow( threshold_bit( t, i ), value_in( cube, _words[ w ].bits[ i ] ), borrow );

    if ( !borrow.has_value() )
        return {};

    return !*borrow;
}

std::optional< bool > relational_signals::evaluate( int k, std::span< const literal > a,
                                                    std::span< const literal > b ) const
{
    const auto& sig = _signals[ k ];

    if ( sig.pair >= 0 )
    {
        const auto& bp = _bit_pairs[ sig.pair ];
        const auto x = value_in( sig.type == kind::pair_b ? b : a, bp.x );
        const auto y = value_in( sig.type == kind::pair_a ? a : b, bp.y );

        if ( !x.has_value() || !y.has_value() )
            return {};

        return *y == ( *x != bp.negated );
    }

    const auto& bits = _words[ sig.word ].bits;

    const auto equal = [ & ]( int position ) -> std::optional< bool >
    {
        const auto x = value_in( a, bits[ position ] );
        const auto y = value_in( b, bits[ position ] );

        if ( !x.has_value() || !y.has_value() )
            return {};

        return *x == *y;
    };

    // A prefix is false as soon as some of its bits is known to differ, and
    // true only if all of them are known to be equal.
    const auto prefix = [ & ]( const auto& eq ) -> std::optional< bool >
    {
        auto known = true;

        for ( int i = 0; i <= sig.position; ++i )
        {
            const auto e = eq( i );

            if ( e.has_value() && !*e )
                return false;

            known = known && e.has_value();
        }

        if ( !known )
            return {};

        return true;
    };

    switch ( sig.type )
    {
        case kind::equality:
            return equal( sig.position );
        case kind::prefix:
            return prefix( equal );
        case kind::borrow:
            return {};
        case kind::difference:
            return differences( sig.word, a, b )[ sig.position ];
        case kind::cross_equality:
        case kind::cross_prefix:
        {
            const auto d1 = differences( sig.word, a, b );
            const auto d2 = differences( sig.other_word, a, b );

            const auto cross_equal = [ & ]( int position ) -> std::optional< bool >
            {
                if ( !d1[ position ].has_value() || !d2[ position ].has_value() )
                    return {};

                return *d1[ position ] == *d2[ position ];
            };

            if ( sig.type == kind::cross_equality )
                return cross_equal( sig.position );

            return prefix( cross_equal );
        }
        case kind::borrow_a:
        case kind::borrow_b:
            return {};
        case kind::at_least_a:
            return at_least( sig.threshold, a );
        case kind::at_least_b:
            return at_least( sig.threshold, b );
        case kind::offset:
            return offsets( sig.threshold, b )[ sig.position ];
        case kind::offset_equality:
        case kind::offset_prefix:
        {
            const auto d = differences( sig.other_word, a, b );
            const auto o = offsets( sig.threshold, b );

            const auto offset_equal = [ & ]( int position ) -> std::optional< bool >
            {
                if ( !d[ position ].has_value() || !o[ position ].has_value() )
                    return {};

                return *d[ position ] == *o[ position ];
            };

            if ( sig.type == kind::offset_equality )
                return offset_equal( sig.position );

            return prefix( offset_equal );
        }
    }

    return {};
}

std::vector< std::pair< int, int > > relational_signals::dependencies( int k ) const
{
    const auto& sig = _signals[ k ];

    switch ( sig.type )
    {
        case kind::equality:
        case kind::difference:
        case kind::borrow:
        case kind::borrow_a:
        case kind::borrow_b:
        case kind::offset:
            return { { sig.word, sig.position } };
        case kind::prefix:
        case kind::at_least_a:
        case kind::at_least_b:
            return { { sig.word, 0 } };
        case kind::cross_equality:
        case kind::offset_equality:
            return { { sig.word, sig.position }, { sig.other_word, sig.position } };
        case kind::cross_prefix:
        case kind::offset_prefix:
            return { { sig.word, 0 }, { sig.other_word, 0 } };
        case kind::pair_a:
        case kind::pair_b:
        case kind::pair_ab:
            return {};
    }

    return {};
}

std::string relational_signals::name( int k ) const
{
    const auto& sig = _signals[ k ];

    if ( sig.pair >= 0 )
    {
        const auto& bp = _bit_pairs[ sig.pair ];
        const auto neg = bp.negated ? "~" : "";

        if ( sig.type == kind::pair_a )
            return std::format( "{}={}{}", bp.y.id(), neg, bp.x.id() );
        if ( sig.type == kind::pair_b )
            return std::format( "{}'={}{}'", bp.y.id(), neg, bp.x.id() );
        return std::format( "{}'={}{}", bp.y.id(), neg, bp.x.id() );
    }

    const auto& w = _words[ sig.word ].name;

    switch ( sig.type )
    {
        case kind::equality:
            return std::format( "e({}:{})", w, sig.position );
        case kind::prefix:
            return std::format( "P({}:0..{})", w, sig.position );
        case kind::borrow:
            return std::format( "borrow({}:{})", w, sig.position );
        case kind::difference:
            return std::format( "D({}:{})", w, sig.position );
        case kind::cross_equality:
            return std::format( "E({},{}:{})", w, _words[ sig.other_word ].name, sig.position );
        case kind::cross_prefix:
            return std::format( "Q({},{}:0..{})", w, _words[ sig.other_word ].name, sig.position );
        case kind::borrow_a:
        case kind::borrow_b:
            return std::format( "borrow({}-{}:{})", w, _thresholds[ sig.threshold ].value, sig.position );
        case kind::at_least_a:
            return std::format( "({}>={})", w, _thresholds[ sig.threshold ].value );
        case kind::at_least_b:
            return std::format( "({}'>={})", w, _thresholds[ sig.threshold ].value );
        case kind::offset:
            return std::format( "O({}'-{}:{})", w, _thresholds[ sig.threshold ].value, sig.position );
        case kind::offset_equality:
            return std::format( "F({},{}'-{}:{})", _words[ sig.other_word ].name, w, _thresholds[ sig.threshold ].value,
                                sig.position );
        case kind::offset_prefix:
            return std::format( "G({},{}'-{}:0..{})", _words[ sig.other_word ].name, w,
                                _thresholds[ sig.threshold ].value, sig.position );
    }

    return "?";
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
