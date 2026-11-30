#pragma once

#include "aiger.hpp"
#include <string>

// Preprocessing of the AIG in the style of rIC3 (signal correspondence of
// latches and functional reduction of gates), so that pdrtpa can be compared
// with rIC3 on equally preprocessed systems:
//
// * scorr: a latch with a constant reset that is equal (or opposite) to an
//   earlier latch or a constant in all initial states, and whose equality is
//   preserved by one step (pairwise 1-induction, under the invariant
//   constraints), is replaced by it. Candidates come from simulation from the
//   initial states.
// * frts: an AND gate that is combinationally equivalent (or opposite) to an
//   earlier signal is replaced by it (SAT sweeping, candidates from random
//   simulation).
//
// The replacement redirects all uses (gates, next-state functions, the
// property and the constraints) in place. Inputs and latches (their order,
// names and resets) stay, so the cone of influence removes the replaced
// signals and witnesses still refer to the original model.
struct preprocess_options
{
    bool scorr = true;
    bool frts = true;
    double scorr_time_limit = 200; // Seconds, as rIC3
    double frts_time_limit = 1000;
    int scorr_conflicts = 1000; // Per check
    int frts_conflicts = 100;
};

struct preprocess_stats
{
    unsigned latches = 0;
    unsigned latches_merged = 0;
    unsigned gates = 0;
    unsigned gates_merged = 0;
    unsigned scorr_checks = 0;
    unsigned scorr_simulated = 0;
    unsigned scorr_sat = 0;
    unsigned scorr_unknown = 0;
    double scorr_seconds = 0;
    double frts_seconds = 0;

    [[nodiscard]] std::string to_string() const;
};

// The AIG is reencoded first if it is not.
preprocess_stats preprocess( aiger& aig, const preprocess_options& options = {} );
