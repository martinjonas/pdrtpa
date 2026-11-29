#pragma once

#include "logic.hpp"
#include "transition_system.hpp"
#include "solver.hpp"
#include "slicer.hpp"
#include "signals.hpp"
#include <vector>
#include <optional>
#include <random>
#include <tuple>
#include <map>
#include <memory>
#include <functional>
#include <unordered_map>
#include <unordered_set>
#include <set>
#include <chrono>

using cex_handle = std::size_t;

// A witness of a path, i.e. the sequence of inputs given by an in-order
// traversal of the tree. Subtrees are shared between obligations (and the
// reachability cache), hence the shared pointers.
struct witness_node
{
    std::shared_ptr< const witness_node > left;
    std::shared_ptr< const witness_node > right;
    std::optional< cube > inputs;
};

// A (potential) path segment from a concrete state s to some state in the
// target cube t. Once the segment is proven to exist, reached holds the
// concrete state in t at which the path ends and path holds its witness.
struct cex_entry
{
    cube s_state_vars;
    cube t_state_vars; // Unprimed!
    std::optional< cube > input_vars; // Only used by the root (inputs of the error formula)
    std::optional< cube > reached = {};
    std::shared_ptr< const witness_node > path = {};
};

class cex_pool
{
    std::vector< cex_entry > _entries;

public:
    // Beware that the handle is invalidated after the next call to clear!
    [[nodiscard]] cex_handle make( cube s_state_vars, cube t_state_vars, std::optional< cube > input_vars = {} )
    {
        _entries.emplace_back( std::move( s_state_vars ), std::move( t_state_vars ), std::move( input_vars ) );
        return _entries.size() - 1;
    }

    [[nodiscard]] cex_entry& get( cex_handle handle )
    {
        assert( handle < _entries.size() );
        return _entries[ handle ];
    }

    void clear()
    {
        _entries.clear();
    }
};

class proof_obligation
{
    // Declared in this order so that the defaulted comparison operator
    // orders by level primarily.
    int _level;
    cex_handle _handle;

public:
    proof_obligation( cex_handle handle, int level ) : _level{ level }, _handle{ handle }
    {
        assert( _level >= 0 );
    };

    friend auto operator<=>( const proof_obligation&, const proof_obligation& ) = default;

    [[nodiscard]] int level() const { return _level; }
    [[nodiscard]] cex_handle handle() const { return _handle; }
};

struct verifier_options
{
    // Lift middle points of obligations at levels >= 2 from full states to
    // cubes of states that no single blocked arrow excludes as middle points
    // (a heuristic, see lift_middle_point).
    bool lift_middle_points = true;

    // Remember all proven facts "s reaches r in <= 2^k steps" and answer
    // obligations (s, t, level) from them when r is in t and k <= level.
    bool cache = true;

    // Answer edge and two-step queries on the cone of influence of the
    // target cube (see cone_slicer), when the transition relation has at
    // least slice_min_clauses clauses and the cone at most slice_max_ratio
    // of them. Queries which need a model still use the full solvers.
    bool slice = true;
    std::size_t slice_min_clauses = 5000;

    // The transition relation in the structured (Tseitin) form produced by
    // the Aiger builder, which slicing requires. The relation of the system
    // given to the verifier might have been simplified, which preserves its
    // models over state, input and next-state variables, but not its
    // structure. Without it, slicing is disabled.
    const cnf_formula* structured_trans = nullptr;
    double slice_max_ratio = 0.25;

    // Allow blocked arrows to contain relational signals (equalities of
    // prefixes of two copies of a word, see docs/relational-signals.md).
    // Has no effect on systems without words.
    bool signals = false;

    // With signals, every state variable that is not a bit of a word is a
    // word of its own (its signal: the bit does not change), so that systems
    // without words get signals too.
    bool bit_signals = false;

    // With signals, relations between pairs of state variables that random
    // simulation did not disprove (y = x, y' = x, possibly negated).
    bool bit_pairs = false;

    // Keep only signals of pairs (cross and offset signals of words, pairs of
    // bits) whose relation holds non-trivially on some path: as seen in
    // simulation from random states, otherwise decided by SAT over paths of
    // one and two steps from any state.
    bool filter_pairs = false;

    // Define signals of pairs (cross and offset signals of words, pairs of
    // bits) only once the pair is learned: when its two words (resp. bits)
    // occur together in lazy_pairs_threshold blocked arrows.
    bool lazy_pairs = false;
    int lazy_pairs_threshold = 3;

    // With signals, also use the bits of the difference x' - x of every word
    // and equalities of the differences of words of the same width.
    bool difference_signals = false;

    // With difference signals, seed every new level k with the lemma
    // families that hold there: distance bounds ( x' - x < 2^( k + 1 ) ) and
    // dominance between words ( y' - y <= x' - x ).
    bool families = false;

    // Obligations at levels 1, ..., bmc_levels are decided first on an
    // unrolling of 2^level steps (each of them a step of T or a stutter):
    // paths are recorded in one go. A refutation is generalized to a
    // relational arrow relative to the level below if possible (bits of
    // words replaced by signals); otherwise the obligation is split as
    // usual. Levels whose unrolling would exceed bmc_max_literals are only
    // split.
    int bmc_levels = 0;

    // Start the search after this many steps: the error query asks for a
    // path of init_steps steps from I followed by TF[ k ], and shorter
    // counterexamples are found by bounded model checking up front.
    int init_steps = 0;

    // Run TPA on Inv( X ) /\ T /\ Inv( X' ) for a state invariant Inv that
    // is learned by relative induction from the middle points that turn
    // out to be unreachable (see learn_invariant).
    bool relative_induction = false;

    // Keep words partially in the target of counterexample candidates (the
    // error cone may contain only some bits of a word) instead of the whole
    // word; signals then handle the partial words (three-valued evaluation,
    // completion splits).
    bool partial_target = false;

    // Find counterexample candidates with TF[ k - 1 ] but solve them with
    // 2^k steps (k = depth): paths close to the bound of a level need nearly
    // exact middle points, which twice the bound avoids. A refuted candidate
    // is blocked at level k, which excludes it from TF[ k - 1 ] as well.
    bool root_slack = false;

    // Lift the sources of solved obligations by ternary simulation of their
    // paths (of at most ternary_max_steps steps): every state of the lifted
    // cube reaches the target along the same inputs, so the reachability
    // cache answers obligations from all of them.
    bool ternary_lift = false;
    int ternary_max_steps = 64;
    double ternary_budget = 2e7; // Gate evaluations per lifting
    bool debug_families = false; // Log every family candidate
    std::size_t bmc_max_literals = 4'000'000;
};

// A blocked arrow: no state in c reaches a state in d (in the number of
// steps given by its level), restricted to pairs satisfying the signal cube
// p. All three cubes are sorted, d is unprimed and p is over the signals of
// the pair ( X, X' ) (empty if signals are not used).
struct arrow
{
    cube c;
    cube d;
    cube p;
};

// A witness that some state in s has an edge (or a path of two steps, or a
// middle point) to some state in t. Both cubes are sorted, t is unprimed. The
// witness says nothing about variables that are not mentioned in it.
struct witness
{
    std::vector< literal > s;
    std::vector< literal > t;
};

class verifier
{
public:
    using result_t = std::optional< std::vector< std::vector< literal > > >;

private:
    variable_store* _store;
    verifier_options _options;
    std::default_random_engine _random;

    // We need to solve the following types of formulae:
    //   1. I(X) /\ TF[i](X, X') /\ ~P(X') in the main loop (blocking phase)
    //   2. TF[i](X, X°) /\ TF[i](X°, X') /\ s /\ t' in the
    //     - main loop (propagation)
    //     - obligation solver
    // We have a few special cases of 1 before the main loop:
    //   1a. I(X) /\ ~P(X)
    //   1b. I(X) /\ T(X, Y, X') /\ ~P(X')
    // And for proof obligations at the first level, the formula 2 refers
    // to the frame TF[0] = id(X, X') \/ T(X, Y, X'):
    //   2a. id(X, X°) /\ id(X°, X') /\ s /\ t' ~> s = t
    //   2b. id(X, X°) /\ T(X°, Y, X') /\ s /\ t' ~>
    //       s /\ T(X, Y, X') /\ t'
    //   2c. T(X, Y, X°) /\ id(X°, X') /\ s /\ t' ~>
    //       s /\ T(X, Y, X°) /\ t° ~>
    //       s /\ T(X, Y, X') /\ t' (i.e. same as 2b)
    //   2d. T(X, Y1, X°) /\ T(X°, Y2, X') /\ s /\ t'
    //       [Note the two different variants of Y!]
    // And finally the proof obligation base case:
    //   3a. s /\ id(X, X') /\ t' ~> s = t
    //   3b. s /\ T(X, Y, X') /\ t'

    solver _error_solver; // Solves I(X) /\ TF[i](X, X') /\ ~P'
    solver _one_step_solver; // Solves s /\ T(X, Y, X') /\ t'
    solver _two_steps_solver; // Solves s /\ T(X, Y1, X°) /\ T(X°, Y2, X') /\ t'
    solver _consecution_solver; // Solves s /\ TF[i](X, X°) /\ TF[i](X°, X') /\ t'

    const transition_system* _system = nullptr;
    cube _init_cube;

    variable_range _middle_state_vars; // X°
    variable_range _left_input_vars;   // Y1 = Y
    variable_range _right_input_vars;  // Y2
    variable_range _right_aux_vars;    // Needed to separate the two instances of T

    cnf_formula _left_trans; // T(X, Y1, X°)

    // Unrollings X_0, ..., X_N with N = 2^level for the obligations solved by
    // bounded model checking, built on demand.
    struct unrolling
    {
        solver slv;
        std::vector< variable_range > states; // N + 1 copies of the state variables
        std::vector< variable_range > inputs; // N copies of the input variables
        std::vector< variable > steps;        // Step i is a step of T (rather than a stutter)
    };

    std::map< int, std::unique_ptr< unrolling > > _unrollings;

    // State variables occurring in the error formula (its cone): the target
    // of a counterexample candidate needs only their values.
    std::unordered_set< int > _error_support;

    // Facts of lifted sources (see ternary_lift): every state in source
    // reaches a state in result (the values determined by ternary
    // simulation) along inputs, in at most 2^level steps.
    struct lifted_fact
    {
        cube source;
        cube result;
        int level;
        std::shared_ptr< const witness_node > path;
        std::vector< cube > inputs;
    };

    std::vector< lifted_fact > _lifted_facts;
    std::vector< std::uint8_t > _sim_values; // By variable id: 0, 1, 2 = X
    std::unordered_map< int, int > _gate_of;   // Gate index by output variable id

    [[nodiscard]] std::vector< std::uint8_t > simulate( std::span< const literal > state,
                                                        std::span< const cube > inputs );
    [[nodiscard]] std::vector< literal > lift_source( std::span< const literal > s, std::span< const cube > inputs,
                                                      const cube& t );
    void record_lifted_fact( const proof_obligation& po );
    [[nodiscard]] bool lookup_lifted_fact( const proof_obligation& po );

    // The highest level i for which I /\ TF[ i ] /\ E was found unsatisfiable.
    int _checked_level = 0;

    // Outcomes of family candidates (keyed by c, d and p) at lower levels.
    std::map< std::vector< literal >, bool > _family_outcomes;

    // Families that did not hold at a level (the relational parts p), with
    // their level-independent tags (see family_tag).
    struct pooled_family
    {
        std::vector< literal > p;
        std::vector< int > tag;
    };

    std::map< int, std::vector< pooled_family > > _family_pool;

    // Conditions (c, d) under which a family (by tag) was found to hold at
    // some level; they are tried for the same family at all levels.
    struct family_condition
    {
        std::vector< literal > c;
        std::vector< literal > d;
        std::vector< int > tag;
    };

    std::vector< family_condition > _family_conditions;
    std::set< std::vector< literal > > _family_transfers_tried;

    // The state invariant: clauses over X, each inductive relative to the
    // previous ones (and implied by I).
    std::vector< std::vector< literal > > _invariant;
    solver _ind_solver;  // Inv( X ) /\ T( X, Y, X' )
    solver _init_solver; // I( X )
    std::set< std::vector< literal > > _ind_tried;


    // The prefix of init_steps steps in the error solver: copies of the
    // state variables (the last one being X) and of the inputs, and the
    // values of the last model found.
    std::vector< variable_range > _prefix_states;
    std::vector< variable_range > _prefix_inputs;
    std::vector< literal > _prefix_initial;
    std::vector< std::vector< literal > > _prefix_rows;
    cnf_formula _right_trans; // T(X°, Y2, X')

    std::vector< std::vector< arrow > > _trace_blocked_arrows;

    // Relational signals of the pairs ( X, X' ), ( X, X° ) and ( X°, X' ).
    relational_signals _signals;
    variable_range _sig_xx{ 1, 1 };
    variable_range _sig_xm{ 1, 1 };
    variable_range _sig_mx{ 1, 1 };

    // For state variables that are bits of words: var id -> (word, position).
    std::unordered_map< int, std::pair< int, int > > _bit_position;
    std::vector< literal > _trace_activators;
    cex_pool _cexes;

    // The initial state of the last counterexample found.
    std::vector< literal > _cex_initial_state;

    // Reachability facts, keyed by the (concrete) source state. Such facts
    // are concrete and therefore remain valid forever.
    struct reach_fact
    {
        cube reached;
        int level;
        std::shared_ptr< const witness_node > path;
    };

    std::map< std::vector< literal >, std::vector< reach_fact > > _reach_cache;

    struct
    {
        long cache_hits = 0;
        long cache_facts = 0;
        long lifted_facts = 0;
        long lifted_hits = 0;
        long lifted_literals = 0; // Literals of sources removed by lifting
        long sliced_queries = 0;
        long full_queries = 0;
        long partial_edge_misses = 0;
        long relational_arrows = 0;
        long word_abstractions = 0;
        long adjacent_abstractions = 0;
        long templates_tried = 0;
        long templates_blocked = 0;
        long families_tried = 0;
        long families_blocked = 0;
        long bmc_queries = 0;
        long family_arrows = 0;
        long completion_splits = 0;
        long pairs_activated = 0;
        long family_transfers = 0;
        double bmc_time = 0;
        double bmc_first_time = 0;
        long bmc_generalization_queries = 0;
        double seed_time = 0;
        double propagate_time = 0;
        long invariant_tries = 0;
        long invariant_lemmas = 0;
        long bmc_paths = 0;
        long difference_abstractions = 0;
        long cross_abstractions = 0;
    } _stats;

    std::unique_ptr< cone_slicer > _edge_slicer;     // T( X, Y, X' ), free: X, Y
    std::unique_ptr< cone_slicer > _two_step_slicer; // T( X, Y1, X° ) /\ T( X°, Y2, X' ), free: X, Y1, Y2

    // The solver which answered the last edge (index 0) or two-step (index 1)
    // query, and its slice (nullptr for the full solver).
    solver* _answering[ 2 ] = { nullptr, nullptr };
    const cone_slicer::slice* _answering_slice[ 2 ] = { nullptr, nullptr };
    bool _last_sliced_result = false;


    [[nodiscard]] int depth() const
    {
        assert( _trace_blocked_arrows.size() <= std::numeric_limits< int >::max() );
        return static_cast< int >( _trace_blocked_arrows.size() ) - 1;
    }

    void push_frame()
    {
        assert( _trace_blocked_arrows.size() == _trace_activators.size() );

        _trace_blocked_arrows.emplace_back();
        _trace_activators.emplace_back( _store->make() );
    }

    std::span< literal > activators_from( int level )
    {
        assert( 0 <= level && level <= depth() );
        return std::span{ _trace_activators }.subspan( level );
    }

    // T(X, Y, X') -> T(X, Y, X°)
    [[nodiscard]] literal make_left_trans( literal lit ) const
    {
        const auto [ type, pos ] = _system->get_var_info( lit.var() );

        if ( type == var_type::next_state )
            return lit.substitute( _middle_state_vars.nth( pos ) );
        else
            return lit;
    }

    // T(X, Y, X') -> T(X°, Y2, X') (and right aux vars)
    [[nodiscard]] literal make_right_trans( literal lit ) const
    {
        const auto [ type, pos ] = _system->get_var_info( lit.var() );

        switch ( type )
        {
            case var_type::state:
                return lit.substitute( _middle_state_vars.nth( pos ) );
            case var_type::input:
                return lit.substitute( _right_input_vars.nth( pos ) );
            case var_type::auxiliary:
                return lit.substitute( _right_aux_vars.nth( pos ) );
            default:
                return lit;
        }
    }

    [[nodiscard]] static literal shift_literal( variable_range from, variable_range to, literal lit )
    {
        assert( from.contains( lit.var() ) );
        return lit.substitute( to.nth( from.offset( lit.var() ) ) );
    }

    [[nodiscard]] static std::vector< literal > shift_literals( variable_range from, variable_range to,
        std::span< const literal > literals )
    {
        auto lits = std::vector< literal >{};

        for ( auto lit : literals )
            if ( from.contains( lit.var() ) )
                lits.push_back( shift_literal( from, to, lit ) );

        return lits;
    }

    [[nodiscard]] literal prime( literal lit ) const
    {
        return shift_literal( _system->state_vars(), _system->next_state_vars(), lit );
    }

    [[nodiscard]] std::vector< literal > prime( std::span< const literal > literals ) const
    {
        return shift_literals( _system->state_vars(), _system->next_state_vars(), literals );
    }

    [[nodiscard]] std::vector< literal > circle( std::span< const literal > literals ) const
    {
        return shift_literals( _system->state_vars(), _middle_state_vars, literals );
    }

    [[nodiscard]] literal circle( literal lit ) const
    {
        return shift_literal( _system->state_vars(), _middle_state_vars, lit );
    }

    [[nodiscard]] std::vector< literal > unprime( std::span< const literal > literals ) const
    {
        return shift_literals( _system->next_state_vars(), _system->state_vars(), literals );
    }

    [[nodiscard]] literal unprime( literal lit ) const
    {
        return shift_literal( _system->next_state_vars(), _system->state_vars(), lit );
    }

    [[nodiscard]] std::vector< literal > uncircle( std::span< const literal > literals ) const
    {
        return shift_literals( _middle_state_vars, _system->state_vars(), literals );
    }

    [[nodiscard]] literal uncircle( literal lit ) const
    {
        return shift_literal( _middle_state_vars, _system->state_vars(), lit );
    }

    const cube& get_s( const proof_obligation& po )
    {
        return _cexes.get( po.handle() ).s_state_vars;
    }

    const cube& get_t( const proof_obligation& po )
    {
        return _cexes.get( po.handle() ).t_state_vars;
    }

    const std::optional< cube >& get_inputs( const proof_obligation& po )
    {
        return _cexes.get( po.handle() ).input_vars;
    }

    solver& get_solver_for( int level )
    {
        assert( 0 <= level && level <= depth() );

        switch ( level )
        {
            case 0:
                return _one_step_solver;
            case 1:
                return _two_steps_solver;
            default:
                return _consecution_solver;
        }
    }

    void initialize();
    result_t check();
    result_t check_trivial_cases();

    std::optional< cex_handle > get_error_cex();
    bool solve_obligation( const proof_obligation& po );
    bool solve_obligation_impl( const proof_obligation& po );
    bool lookup_reachability( const proof_obligation& po );
    void record_reachability( const proof_obligation& po );

    bool has_edge( std::span< const literal > c, std::span< const literal > d, std::span< const literal > p = {},
                   bool need_model = false );
    bool has_middle_point( std::span< const literal > c, std::span< const literal > d, int level,
                           std::span< const literal > p = {}, bool need_model = false );
    bool sliced_query( cone_slicer& slicer, int role, std::span< const literal > c, std::span< const literal > d,
                       std::span< const literal > p );

    [[nodiscard]] std::vector< literal > signal_values( std::span< const literal > s,
                                                        std::span< const literal > t ) const;
    [[nodiscard]] bool excludes_identity( std::span< const literal > c, std::span< const literal > d,
                                          std::span< const literal > p ) const;
    [[nodiscard]] bool false_under_identity( literal lit ) const;
    [[nodiscard]] std::optional< literal > signal_conflict( std::span< const literal > p_full,
                                                            std::span< const literal > p,
                                                            const struct witness& w ) const;
    [[nodiscard]] std::optional< literal > identity_breaker( std::span< const literal > p_full ) const;
    std::vector< literal > answering_core( int level, std::span< const literal > literals,
                                           const std::function< literal( literal ) >& f );
    bool answering_value( int level, variable var );
    witness last_witness( int level );

    bool has_concrete_edge( const proof_obligation& po );
    bool has_path_of_length_two( const proof_obligation& po );
    bool has_split_path( const proof_obligation& po );

    std::vector< literal > lift_middle_point( std::span< const literal > u, const cube& s, const cube& t, int level,
                                              std::span< const cube > dead_ends = {} ) const;

    auto generalize_blocked_arrow( std::span< const literal > s, std::span< const literal > t,
                                   std::span< const literal > p_full, int level )
        -> std::tuple< std::vector< literal >, std::vector< literal >, std::vector< literal >, int >;
    auto generalize_from_core( std::span< const literal > s, std::span< const literal > t,
                               std::span< const literal > p_full, int level )
        -> std::tuple< std::vector< literal >, std::vector< literal >, std::vector< literal >, int >;

    void block_arrow_at( cube c, cube d, cube p, int level, int start_from = 1 );
    void instantiate_templates( const cube& c, const cube& d, const cube& p, int level );
    void seed_families( int level );
    [[nodiscard]] relational_signals filtered_signals( const std::vector< word >& words );

    // Lazy pairs: the group of each signal (-1 for signals of single words),
    // and per group whether it is defined, what triggers it (two words, or
    // two state variables of a pair of bits) and its count of co-occurrences.
    struct pair_group
    {
        bool bits;
        int first;
        int second;
        int count = 0;
        bool active = false;
    };

    std::vector< int > _signal_group;
    std::vector< pair_group > _pair_groups;
    std::unordered_map< int, std::vector< int > > _groups_of_word;
    std::unordered_map< int, std::vector< int > > _groups_of_bit; // By variable id

    [[nodiscard]] bool signal_active( int k ) const
    {
        return _signal_group.empty() || _signal_group[ k ] < 0 || _pair_groups[ _signal_group[ k ] ].active;
    }

    void setup_pair_groups();
    void note_arrow( std::span< const literal > c, std::span< const literal > d, std::span< const literal > p );
    void activate_pair_group( int g );
    [[nodiscard]] bool family_arrow( std::span< const literal > s_full, std::span< const literal > t_full, int po_level );

    // Blocking of an obligation that s does not reach t (see the .cpp).
    // Words known partially in s or t are completed on at most this many
    // unknown bits, covering the obligation by one arrow per completion.
    static constexpr long max_completion_bits = 3;
    void block_obligation( std::span< const literal > s, std::span< const literal > t, int level );
    [[nodiscard]] auto word_completions( std::span< const literal > s, std::span< const literal > t ) const
        -> std::optional< std::vector< std::pair< std::vector< literal >, std::vector< literal > > > >;
    [[nodiscard]] bool covers_any( std::span< const arrow > arrows, std::span< const literal > s,
                                   std::span< const literal > t ) const;
    std::optional< arrow > bmc_relational_arrow( std::span< const literal > s, std::span< const literal > t, int level );
    std::optional< arrow > block_complete_obligation( std::span< const literal > s, std::span< const literal > t,
                                                      int level, bool requery = false );
    [[nodiscard]] std::vector< int > family_tag( std::span< const literal > p, int level ) const;
    void transfer_family_condition( const family_condition& condition, int level );
    bool learn_invariant( std::span< const literal > u );
    [[nodiscard]] bool is_relatively_inductive( std::span< const literal > u );
    void add_invariant( std::span< const literal > clause );
    [[nodiscard]] unrolling* get_unrolling( int level );
    [[nodiscard]] std::optional< bool > solve_by_unrolling( const proof_obligation& po );
    [[nodiscard]] std::optional< std::vector< literal > > shift_bits( std::span< const literal > lits, int word,
                                                                      int delta ) const;
    [[nodiscard]] std::optional< std::vector< literal > > shift_signals( std::span< const literal > lits, int word,
                                                                         int delta ) const;

    std::vector< std::vector< literal > > build_counterexample( cex_handle root );

    bool propagate();

    void log_trace_content() const;
    [[nodiscard]] [[maybe_unused]] bool is_state_cube( std::span< const literal > literals ) const;
    [[nodiscard]] [[maybe_unused]] bool is_input_cube( std::span< const literal > literals ) const;

public:
    explicit verifier( variable_store& store, const transition_system& system, unsigned int seed,
                       verifier_options options = {} ) :
        _store{ &store },
        _options{ options },
        _random{ seed },
        _system{ &system },
        _init_cube{ system.init().as_cube() },
        _middle_state_vars{ store.make_range( system.state_vars().size() ) },
        _left_input_vars{ system.input_vars() },
        _right_input_vars( store.make_range( system.input_vars().size() ) ),
        _right_aux_vars( store.make_range( system.aux_vars().size() ) ),
        _left_trans{ system.trans().map( [ & ]( literal l ){ return make_left_trans( l ); } ) },
        _right_trans{ system.trans().map( [ & ]( literal l ){ return make_right_trans( l ); } ) }
    {}

    verifier( const verifier& ) = delete;
    verifier& operator=( const verifier& ) = delete;

    verifier( verifier&& ) = default;
    verifier& operator=( verifier&& ) = default;

    ~verifier() = default;

    [[nodiscard]] result_t run();

    // The initial state (over state variables) of the counterexample
    // returned by run(), if any.
    [[nodiscard]] const std::vector< literal >& counterexample_initial_state() const { return _cex_initial_state; }

    // Check the learned state invariant from scratch: every clause holds
    // initially and is preserved by T assuming all clauses. Returns the
    // number of failing clauses.
    [[nodiscard]] int check_invariant() const;

    // Check the certificate of a safe result at the converged level i:
    // every arrow at levels >= i excludes identity, edges and middle points
    // of TF[ i ] o TF[ i ], and TF[ i ] excludes the error. Returns the
    // number of failures (logged).
    [[nodiscard]] int check_certificate();
    int _converged_level = -1;

    void log_stats() const;
};
