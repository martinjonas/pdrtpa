#pragma once

#include "logic.hpp"
#include "solver.hpp"
#include <functional>
#include <map>
#include <memory>
#include <span>
#include <vector>
#include <chrono>
#include <optional>
#include <algorithm>

// Cone-of-influence slicing of a circuit relation such as the transition
// relation T( X, Y, X' ) or its two-step unrolling, given as a Tseitin
// encoding.
//
// Variables are either free (state and input variables, which may take any
// value; rank 0) or defined (gates and next-state variables, rank > 0). Each
// clause is owned by (it is a part of the definition of) its variable of the
// highest rank, so ranks must order every gate above its inputs. The cone of
// a set of root variables consists of the clauses owned by the roots and,
// transitively, by the defined variables occurring in them (i.e. the fan-in,
// not the fanout). Every defined variable in the cone is then determined by
// the free variables through the clauses of the cone, and since the relation
// is total, every model of the cone extends to a model of the whole relation
// with the same values on the cone variables. Hence
//   c /\ F /\ d   is satisfiable   iff   c|V /\ cone( vars( d ) ) /\ d   is,
// where c is a cube over free variables and c|V are its literals over
// variables of the cone. Satisfiability, cores over the assumed literals and
// the values of cone variables are therefore exact.
class cone_slicer
{
public:
    // A slice with its own solver. Variables of the slice are renumbered to
    // 1, ..., k inside the solver (the solver allocates memory proportional
    // to the largest variable id), so literals have to be translated with
    // to_local when talking to it.
    struct slice
    {
        solver slv;
        std::vector< int > vars; // Sorted original ids; vars[ i ] is local variable i + 1
        std::size_t clauses = 0;

        [[nodiscard]] bool contains( variable var ) const
        {
            return std::ranges::binary_search( vars, var.id() );
        }

        [[nodiscard]] std::optional< literal > to_local( literal lit ) const
        {
            const auto it = std::ranges::lower_bound( vars, lit.var().id() );

            if ( it == vars.end() || *it != lit.var().id() )
                return {};

            return literal{ variable{ static_cast< int >( it - vars.begin() ) + 1 }, lit.positive() };
        }
    };

private:
    std::vector< std::size_t > _clause_begin; // Offsets of clauses into _literals
    std::vector< literal > _literals;
    std::vector< std::vector< int > > _owned; // var id -> indices of the clauses it owns
    std::function< int( variable ) > _rank;

    double _max_ratio;
    std::size_t _max_cached;

    // Cached slices, keyed by the sorted root variable ids. A null pointer
    // means the cone was too large to be worth slicing.
    std::map< std::vector< int >, std::unique_ptr< slice > > _cache;

    // Constraints that every slice includes (e.g. an invariant on the free
    // and the defined variables), with their variables as additional roots.
    std::vector< std::vector< literal > > _constraints;
    std::vector< int > _constraint_vars;

public:
    // Slices are only built when the cone contains at most max_ratio of all
    // clauses. At most max_cached slices are kept at once.
    cone_slicer( const cnf_formula& formula, std::function< int( variable ) > rank,
                 double max_ratio, std::size_t max_cached );

    // Returns the slice for the cone of the given roots, or nullptr if the
    // cone is too large (and the full relation should be used instead).
    slice* get( std::span< const variable > roots );

    // Replace the constraints, which then restrict the relation: the slice
    // of roots R is the constraints with the cone of R and of the variables
    // of the constraints. Every model of it extends to a model of the
    // constrained relation (the relation is total, and the constraints only
    // mention variables of the slice), so slicing stays exact. Clears the
    // cached slices.
    void set_constraints( const cnf_formula& constraints );

    [[nodiscard]] std::size_t num_clauses() const { return _clause_begin.size(); }

    struct
    {
        long builds = 0;
        long too_large = 0;
        long hits = 0;
        double build_time = 0;
    } stats;
};
