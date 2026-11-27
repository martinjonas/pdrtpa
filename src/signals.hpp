#pragma once

#include "logic.hpp"
#include "transition_system.hpp"
#include <functional>
#include <optional>
#include <span>
#include <vector>
#include <string>
#include <format>

// Relational signals over a pair (A, B) of copies of the state variables
// (see docs/relational-signals.md). For every word with bits at positions
// 0 (the most significant one), ..., n - 1, there are
//   e_i = ( a_i <-> b_i )            (bitwise equality) and
//   P_i = e_0 /\ ... /\ e_i          (equality of the prefix down to bit i).
// Then, for example, B < A iff a_i /\ ~b_i /\ P_{i-1} for some i.
//
// Signal k is represented by the variable range.nth( k ) of a range of
// size() variables, one range per pair of copies. Within a word, equalities
// come first and prefixes follow from the most significant bit, so every
// signal is defined in terms of signals with lower indices (as required by
// the ranks of cone_slicer).
class relational_signals
{
public:
    enum class kind { equality, prefix };

    struct signal
    {
        int word;
        kind type;
        int position; // Of the bit within the word, 0 = most significant
    };

private:
    std::vector< word > _words;
    std::vector< signal > _signals;
    std::vector< int > _first; // Index of the first signal of each word

public:
    relational_signals() = default;
    explicit relational_signals( std::vector< word > words );

    [[nodiscard]] int size() const { return static_cast< int >( _signals.size() ); }
    [[nodiscard]] bool empty() const { return _signals.empty(); }
    [[nodiscard]] const signal& get( int k ) const { return _signals[ k ]; }
    [[nodiscard]] const std::vector< word >& words() const { return _words; }

    [[nodiscard]] int equality_index( int word, int position ) const { return _first[ word ] + position; }
    [[nodiscard]] int prefix_index( int word, int position ) const
    {
        return _first[ word ] + static_cast< int >( _words[ word ].bits.size() ) + position;
    }

    // Clauses defining the signals of the pair ( a( x ), b( x ) ) in the
    // given range, where a and b map a state variable x to its copies.
    [[nodiscard]] cnf_formula define( variable_range range, const std::function< variable( variable ) >& a,
                                      const std::function< variable( variable ) >& b ) const;

    // The value of signal k on the pair of (partial, sorted) cubes over state
    // variables, if the cubes determine it.
    [[nodiscard]] std::optional< bool > evaluate( int k, std::span< const literal > a,
                                                  std::span< const literal > b ) const;

    // A readable name of signal k, e.g. e(x:3) or P(x:0..3), where the
    // numbers are bit positions (0 = most significant).
    [[nodiscard]] std::string name( int k ) const;

    // All signal literals over the range determined by the pair of cubes.
    [[nodiscard]] std::vector< literal > evaluate_all( variable_range range, std::span< const literal > a,
                                                       std::span< const literal > b ) const;
};
