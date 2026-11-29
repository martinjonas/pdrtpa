#pragma once

#include "logic.hpp"
#include <vector>
#include <utility>
#include <string>
#include <optional>
#include <memory>
#include <cstdint>

// A group of state variables forming a machine word (e.g. the bits of an
// integer counter), recovered from latch names such as "x[3]". Bits are
// ordered from the most significant one. Words only serve as a vocabulary
// for lemmas (e.g. equalities of prefixes of two copies of a word), so a
// missing or wrongly ordered bit can make lemmas less useful, but never
// affects correctness.
// A candidate relation between two state variables that simulation did not
// disprove: y = x (xor negated) in the same state (delay 0), or y' = x (xor
// negated) one step later (delay 1).
struct bit_pair
{
    variable x;
    variable y;
    bool negated;
    int delay;
    bool simulated = false; // The relation held non-trivially in simulation (see --filter-pairs)
};

// The circuit of the transition relation (the cone of the property): AND
// gates in topological order and the next-state function of every state
// variable, for simulation. An operand is a literal or a constant.
struct circuit
{
    struct operand
    {
        literal lit{ variable{ 1 } };
        int constant = -1; // 0 or 1 for constants, -1 for the literal
    };

    struct gate
    {
        variable out;
        operand a;
        operand b;
    };

    std::vector< gate > gates;
    std::vector< operand > next; // By offset of the state variable

    [[nodiscard]] bool empty() const { return next.empty(); }
};

struct word
{
    std::string name;
    std::vector< variable > bits; // From the most significant one

    // Constants K such that the design compares the word against K, i.e.
    // some gate computes ( w >= K ) or its negation (unsigned).
    std::vector< std::uint64_t > thresholds = {};

    // Pairs whose relation held non-trivially in simulation from random
    // states (see --filter-pairs): words v (of the same width, later in the
    // list) with x' - x = v' - v != 0, and (threshold K, word v) with
    // v' - v = x' - K != 0 when crossing K.
    std::vector< int > simulated_cross = {};
    std::vector< std::pair< std::uint64_t, int > > simulated_offsets = {};
};

enum class var_type
{
    input,
    state,
    next_state,
    auxiliary
};

class transition_system
{
    // The transition system consists of 3 formulas. The initial formula _init
    // describes the initial states, the error formula _error describes the bad
    // states and the transition formula _trans describes the transition
    // relation. The formulas _init and _error range over state variables, and
    // _trans ranges over those as well, plus the primed (next) state variables
    // and the input variables. In addition, all three formulas might contain
    // additional auxiliary Tseitin variables.

    variable_range _input_vars;
    variable_range _state_vars;
    variable_range _next_state_vars;
    variable_range _aux_vars;

    // Since _input_vars does not contain all the variables appearing in the
    // original aiger file (some might have been removed since they are not
    // in the cone of influence of the error formula), we need to remember the
    // whole initial cube as given in the aiger file (and in the same order)
    // to print the initial state of the counterexample trace.

    std::vector< bool > _initial_cube;

    cnf_formula _init;
    cnf_formula _trans;
    cnf_formula _error;

    std::vector< word > _words;

    // For every latch of the original Aiger file (in its order): its reset
    // value (nothing if it is uninitialized) and its state variable (nothing
    // if it was removed, e.g. by the cone of influence reduction). Needed to
    // print the initial state of a counterexample, for which uninitialized
    // latches need the values chosen by the verifier.
    std::vector< std::optional< bool > > _latch_resets;
    std::vector< std::optional< variable > > _latch_vars;

    std::vector< bit_pair > _bit_pairs;
    std::shared_ptr< const circuit > _circuit;

public:
    transition_system( variable_range input_vars, variable_range state_vars, variable_range next_state_vars,
                       variable_range aux_vars, std::vector< bool > init_cube, cnf_formula init,
                       cnf_formula trans, cnf_formula error, std::vector< word > words = {},
                       std::vector< std::optional< bool > > latch_resets = {},
                       std::vector< std::optional< variable > > latch_vars = {} ) noexcept
            : _input_vars{ input_vars }, _state_vars{ state_vars }, _next_state_vars{ next_state_vars },
              _aux_vars{ aux_vars }, _initial_cube( std::move( init_cube ) ), _init{ std::move( init ) },
              _trans{ std::move( trans ) }, _error{ std::move( error ) }, _words{ std::move( words ) },
              _latch_resets{ std::move( latch_resets ) }, _latch_vars{ std::move( latch_vars ) }
    {
        assert( state_vars.size() == next_state_vars.size() );
    }

    [[nodiscard]] variable_range input_vars() const { return _input_vars; };
    [[nodiscard]] variable_range state_vars() const { return _state_vars; };
    [[nodiscard]] variable_range next_state_vars() const { return _next_state_vars; };
    [[nodiscard]] variable_range aux_vars() const { return _aux_vars; }

    [[nodiscard]] const std::vector< bool >& initial_cube() const { return _initial_cube; }

    [[nodiscard]] const cnf_formula& init() const { return _init; }
    [[nodiscard]] const cnf_formula& trans() const { return _trans; }
    [[nodiscard]] const cnf_formula& error() const { return _error; }
    [[nodiscard]] const std::vector< word >& words() const { return _words; }
    [[nodiscard]] const std::vector< std::optional< bool > >& latch_resets() const { return _latch_resets; }
    [[nodiscard]] const std::vector< std::optional< variable > >& latch_vars() const { return _latch_vars; }
    [[nodiscard]] const std::vector< bit_pair >& bit_pairs() const { return _bit_pairs; }
    void set_bit_pairs( std::vector< bit_pair > pairs ) { _bit_pairs = std::move( pairs ); }
    [[nodiscard]] const std::shared_ptr< const circuit >& get_circuit() const { return _circuit; }
    void set_circuit( std::shared_ptr< const circuit > c ) { _circuit = std::move( c ); }

    // Returns the type of the variable and its position within the respective
    // variable range.
    [[nodiscard]] std::pair< var_type, int > get_var_info( variable var ) const
    {
        if ( _input_vars.contains( var ) )
            return { var_type::input, _input_vars.offset( var ) };
        if ( _state_vars.contains( var ) )
            return { var_type::state, _state_vars.offset( var ) };
        if ( _next_state_vars.contains( var ) )
            return { var_type::next_state, _next_state_vars.offset( var ) };
        if ( _aux_vars.contains( var ) )
            return { var_type::auxiliary, _aux_vars.offset( var ) };

        assert( false && "Unreachable code reached" );
        std::unreachable();
    }
};
