#pragma once

#include "logic.hpp"
#include "transition_system.hpp"
#include <functional>
#include <optional>
#include <span>
#include <string>
#include <format>
#include <vector>

// Relational signals over a pair (A, B) of copies of the state variables
// (see docs/relational-signals.md). For every word with bits at positions
// 0 (the most significant one), ..., n - 1, there are
//   e_i = ( a_i <-> b_i )            (bitwise equality) and
//   P_i = e_0 /\ ... /\ e_i          (equality of the prefix down to bit i).
// With difference signals enabled, there are moreover
//   D_i                              (bits of the difference ( b - a ) mod 2^n)
// computed by a ripple subtractor (whose internal borrows are signals that
// are never evaluated), and for every pair of words (w, v) of the same width
//   E_i = ( D^w_i <-> D^v_i )        (equality of difference bits) and
//   Q_i = E_0 /\ ... /\ E_i          (equality of their prefixes).
//
// Signal k is represented by the variable range.nth( k ) of a range of
// size() variables, one range per pair of copies. Every signal is defined in
// terms of signals with lower indices (as required by the ranks of
// cone_slicer).
class relational_signals
{
public:
    enum class kind
    {
        equality, prefix, borrow, difference, cross_equality, cross_prefix,
        // Signals of thresholds (w, K):
        borrow_a, borrow_b, // Borrows into a bit of a( w ) - K, resp. b( w ) - K
        at_least_a,         // a( w ) >= K
        at_least_b,         // b( w ) >= K
        offset,             // Bits of b( w ) - K
        offset_equality,    // D^v_i <-> offset_i, for another word v
        offset_prefix,      // Prefixes of the previous
        // Signals of pairs of state variables (x, y) not disproved by simulation:
        pair_a,             // a( y ) <-> a( x ) (xor negated), delay 0
        pair_b,             // b( y ) <-> b( x ) (xor negated), delay 0
        pair_ab             // b( y ) <-> a( x ) (xor negated), delay 1
    };

    struct signal
    {
        int word;
        int other_word; // For cross signals, -1 otherwise
        kind type;
        int position; // Of the bit within the word, 0 = most significant
        int threshold = -1; // For signals of thresholds
        int pair = -1;      // For signals of pairs of state variables
    };

    struct threshold
    {
        int word;
        std::uint64_t value;
        int first_signal;
        std::vector< int > others;       // Words v with offset equalities
        std::vector< int > others_first; // Index of their first offset equality
    };

private:
    struct word_pair
    {
        int first_word;
        int second_word;
        int first_signal;
    };

    std::vector< word > _words;
    std::vector< signal > _signals;
    std::vector< int > _first;      // Index of the first signal of each word
    std::vector< int > _first_diff; // Index of the first borrow of each word (if any)
    std::vector< word_pair > _pairs;
    std::vector< threshold > _thresholds;
    std::vector< bit_pair > _bit_pairs;

    // The bits of b( w ) - K of a threshold, as far as determined, and
    // whether a( w ) >= K, resp. b( w ) >= K (if determined).
    [[nodiscard]] std::vector< std::optional< bool > > offsets( int t, std::span< const literal > b ) const;
    [[nodiscard]] std::optional< bool > at_least( int t, std::span< const literal > cube ) const;

    // The bit of the constant of a threshold at the position (0 = most significant).
    [[nodiscard]] bool threshold_bit( int t, int position ) const
    {
        const auto n = width( _thresholds[ t ].word );
        return ( ( _thresholds[ t ].value >> ( n - 1 - position ) ) & 1 ) != 0;
    }

    [[nodiscard]] int width( int word ) const { return static_cast< int >( _words[ word ].bits.size() ); }

    // The difference bits of the word on the pair of cubes, as far as the
    // cubes determine them (a bit is determined if all bits at its position
    // and less significant positions of both cubes are known).
    [[nodiscard]] std::vector< std::optional< bool > > differences( int word, std::span< const literal > a,
                                                                    std::span< const literal > b ) const;

public:
    relational_signals() = default;
    // Which signals of pairs of words to create (all if not given): cross
    // signals of words (w, v), and offset signals of (word w, threshold K,
    // other word v).
    struct pair_filter
    {
        std::function< bool( int, int ) > cross;
        std::function< bool( int, std::uint64_t, int ) > offset;
    };

    explicit relational_signals( std::vector< word > words, bool with_differences = false,
                                 std::vector< bit_pair > bit_pairs = {}, const pair_filter* filter = nullptr );

    [[nodiscard]] const std::vector< bit_pair >& bit_pairs() const { return _bit_pairs; }

    [[nodiscard]] int size() const { return static_cast< int >( _signals.size() ); }
    [[nodiscard]] bool empty() const { return _signals.empty(); }
    [[nodiscard]] const signal& get( int k ) const { return _signals[ k ]; }
    [[nodiscard]] const std::vector< word >& words() const { return _words; }
    [[nodiscard]] bool has_differences() const { return !_first_diff.empty(); }

    [[nodiscard]] int equality_index( int word, int position ) const { return _first[ word ] + position; }
    [[nodiscard]] int prefix_index( int word, int position ) const
    {
        return _first[ word ] + width( word ) + position;
    }

    // Borrows are stored from the least significant position.
    [[nodiscard]] int borrow_index( int word, int position ) const
    {
        return _first_diff[ word ] + ( width( word ) - 1 - position );
    }
    [[nodiscard]] int difference_index( int word, int position ) const
    {
        return _first_diff[ word ] + width( word ) + position;
    }

    // Is signal k one of the (not cross) signals of the word?
    [[nodiscard]] bool of_word( int k, int word ) const
    {
        return _signals[ k ].word == word && _signals[ k ].other_word < 0;
    }

    // Does signal k mention the word (possibly as one of two words)?
    [[nodiscard]] bool mentions( int k, int word ) const
    {
        return _signals[ k ].word == word || _signals[ k ].other_word == word;
    }

    [[nodiscard]] const std::vector< threshold >& thresholds() const { return _thresholds; }

    // Indices of signals of the t-th threshold.
    [[nodiscard]] int borrow_a_index( int t, int position ) const
    {
        return _thresholds[ t ].first_signal + ( width( _thresholds[ t ].word ) - 1 - position );
    }
    [[nodiscard]] int at_least_a_index( int t ) const
    {
        return _thresholds[ t ].first_signal + width( _thresholds[ t ].word );
    }
    [[nodiscard]] int borrow_b_index( int t, int position ) const
    {
        return at_least_a_index( t ) + 1 + ( width( _thresholds[ t ].word ) - 1 - position );
    }
    [[nodiscard]] int at_least_b_index( int t ) const { return at_least_a_index( t ) + 1 + width( _thresholds[ t ].word ); }
    [[nodiscard]] int offset_index( int t, int position ) const { return at_least_b_index( t ) + 1 + position; }
    // The offset prefix of the j-th other word of the threshold.
    [[nodiscard]] int offset_prefix_index( int t, int j, int position ) const
    {
        return _thresholds[ t ].others_first[ j ] + width( _thresholds[ t ].word ) + position;
    }

    // Index of the cross prefix Q_i of the n-th pair of words.
    [[nodiscard]] int cross_prefix_index( int pair, int position ) const
    {
        return _pairs[ pair ].first_signal + width( _pairs[ pair ].first_word ) + position;
    }

    // Pairs of words with cross signals, as (first word, second word).
    [[nodiscard]] std::vector< std::pair< int, int > > pairs() const;

    // Clauses defining the signals of the pair ( a( x ), b( x ) ) in the
    // given range, where a and b map a state variable x to its copies.
    // Only the signals k with include( k ), if given (their definitions
    // only refer to signals of the same pair or of single words).
    [[nodiscard]] cnf_formula define( variable_range range, const std::function< variable( variable ) >& a,
                                      const std::function< variable( variable ) >& b,
                                      const std::function< bool( int ) >& include = {} ) const;

    // The value of signal k on the pair of (partial, sorted) cubes over state
    // variables, if the cubes determine it. Borrows are never evaluated.
    [[nodiscard]] std::optional< bool > evaluate( int k, std::span< const literal > a,
                                                  std::span< const literal > b ) const;

    // A readable name of signal k, e.g. e(x:3), P(x:0..3), D(x:3) or
    // E(x,y:3), where the numbers are bit positions (0 = most significant).
    [[nodiscard]] std::string name( int k ) const;

    // All signal literals over the range determined by the pair of cubes.
    // The bits a (non-pair) signal depends on, in both copies: for each word,
    // the positions from the given one to the least significant (e.g. bit
    // i of a difference depends on bits i.. of the word only, through the
    // borrows, while a comparison or a prefix depends on the whole word).
    [[nodiscard]] std::vector< std::pair< int, int > > dependencies( int k ) const;

    [[nodiscard]] std::vector< literal > evaluate_all( variable_range range, std::span< const literal > a,
                                                       std::span< const literal > b ) const;
};
