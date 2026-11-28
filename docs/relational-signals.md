# Relational signals for blocked arrows (design draft)

## Problem

A blocked arrow is a pair of cubes (c, d) and the frame clause it induces is
¬(c(X) ∧ d(X')). Every clause over X ∪ X' has this form, so a frame is the
complement of a union of "rectangles" c × d. Relations that compare two
copies of a word cannot be covered by few rectangles: for x' < x over n-bit
words, the pairs (x + 1, x) form a fooling set of size 2^n, so at least 2^n
rectangles are needed — whatever predicates c and d are built from. This is
why the number of arrows per level keeps growing on the counter benchmarks
(multiphase, motivation) and the safe ones do not converge. Internal signals
of X alone (as in IC3-INN) do not help for the same reason; the vocabulary
needs signals that couple X and X'.

## Vocabulary

For every word w (bits b_{n-1} … b_0, most significant first; recovered from
latch names, see `transition_system::words`) and every ordered pair (A, B) of
state copies we use:

- e_i(A, B) = (a_i ↔ b_i) — bitwise equality,
- P_i(A, B) = e_{n-1} ∧ … ∧ e_i — equality of the prefix down to bit i
  (P_0 is equality of the whole word).

Then B < A ⟺ ⋁_i ( a_i ∧ ¬b_i ∧ P_{i+1} ), i.e. the complement of x' ≥ x is
covered by n relational cubes { a_i, ¬b_i, P_{i+1} } instead of 2^n
rectangles. Per word and pair this costs n XNOR and n − 1 AND gates.

## Lemma representation

A relational arrow is r = (c, d, p): c over X, d over X', p over signals of
the pair (X, X'). Signals are stored abstractly (word, kind, index, polarity)
and instantiated per pair of copies:

| solver              | instances needed                        |
|---------------------|-----------------------------------------|
| error               | S(X, X')                                |
| consecution         | S(X, X°), S(X°, X') for frames; S(X, X') for queries |
| edge / two-step     | S(X, X') (assumptions of drop attempts) |
| slices              | signal definitions owned by signal variables (rank above X') |

Subsumption stays syntactic over c ∪ d ∪ p.

## Changes to the algorithm

1. **Identity.** r must exclude every pair (x, x). Substituting B := A makes
   e_i and P_i true, so r excludes identity iff c and d conflict or p
   contains a negative signal literal. If neither holds, add ¬P_0 (s and t
   differ, so P_0(s, t) is false) — a single literal instead of a bit
   conflict.
2. **Generalization.** Start from s ∪ t' ∪ S(s, t) (all signal values of
   the concrete pair are assumed). Drop bit literals (c, d) before signal
   literals, so that cores which can be expressed by signals end up so. The
   edge-repair loop may also pick a falsified signal literal of S(s, t).
3. **Middle-point lifting.** With s concrete, r(s, ·) is a cube over u
   except for negative prefix literals ¬P_i, which are disjunctions; the
   greedy hitting set falsifies the cheapest conjunct (a positive literal, or
   all of u_j = s_j for j ≥ i).
4. **Propagation, obligations, reachability cache:** unchanged.

## Experiments

1. multiphase s_split_01 and motivation: arrows per level, convergence,
   solved counts; ablations e_i only vs. e_i + P_i; drop orders.
2. HWMCC'14: no symbols, hence no words and no change (check for no
   regression).

## Status and findings (first implementation, `--signals`)

Implemented as described: signals of (X, X'), (X, X°) and (X°, X') in the
solvers and slices, relational arrows (c, d, p), identity checks, exact
lifting regions and propagation. In addition, generalization tries to
replace all bits of a word in c and d by the word's signals at once ("word
abstraction"), since cores rarely contain signals on their own (signals are
implied by the bits).

On s_split_01, relational arrows appear on all levels. Almost all of them
use only bitwise equalities (prefixes are rarely kept) and state carry
facts of counters: within 2^k steps, bit i cannot change (or cannot go
0 → 1, since a reset can clear bits) while the next less significant bit
i + 1 stays the same. Note that x' ≥ x itself is *not* a valid frame lemma
(frames over-approximate reachability from all states, and from the
unreachable x = 2^n − 1 one step wraps to 0), but it is not needed.

Equalities of two bits suffice to express these facts, and facts about
*adjacent* bits imply the others by chaining, so a linear number of arrows
suffices per level (and guard combination). Generalization, however, picks
arbitrary pairs (54 % of the learned two-equality arrows were not adjacent).
Word abstraction therefore first tries adjacent candidates, direction-free
({¬e_i, e_{i+1}}) and directional (bit i's literals from s and t plus
e_{i+1}), before replacing the whole word by its signals.

Even so, only a few arrows per level become relational. A relational
candidate at level k is checked against TF[k − 1] ∘ TF[k − 1], which proves
it only if level k − 1 already contains the corresponding facts for the same
bits; relational facts are learned on demand, so lower levels usually lack
them.

**Template instantiation** addresses this: when a relational arrow is
blocked, the same pattern (bits and equality signals of a word) is tried at
all other positions of the word at the same level, and the shifted arrows
that pass the usual checks are blocked too. Results (60 s, seed 1; all
counterexamples validated by aigsim):

| set (instances)   | defaults | `--signals` | + adjacent | + templates |
|-------------------|----------|-------------|------------|-------------|
| multiphase (52)   | 18       | 20          | 21         | 20          |
| motivation (64)   | 10       | 11          | 9          | **51**      |

On motivation, the counterexamples found are 3 to 1011 steps long (median
499), found in 2.5 s (median). Complete families of carry facts make the
higher levels precise enough to find such deep counterexamples. Safe
instances are still not proven: s_split_01 (and the other multiphase
programs) need relations *between* words, e.g. "y' − y is the part of
x' − x above 5000", which facts about the bits of a single word cannot
express.

## Next steps

1. **Difference words** for relations between different words, e.g.
   x' − x = y' − y (found by the LRA interpolants of TPA on these
   benchmarks): internal signals of a subtractor, D = (x' − x) mod 2^n, with
   equalities across difference words. Pairwise bit equalities within one
   word cannot express such relations.

## Deep counterexamples (experimental: `--diff-signals`, `--families`, `--bmc=L`, `--init-steps=r`)

On synthetic 32-bit counters (bad state x = C), the default configuration
is linear in C (C = 10^5 in 11 s, 10^6 times out), as are IC3 and BMC of
rIC3. Two costs were separated: building the frames and constructing the
counterexample (one SAT round per step of the path).

* **Difference signals** (`--diff-signals`): bits of x' - x per word and
  equalities of the differences of words of the same width.
* **Lemma families** (`--families`, implies difference signals): every new
  level k is seeded with candidates checked against level k - 1:
  exact distance x' - x <= 2^k, dominance y' - y <= x' - x, the monitor
  automaton (full assignments of at most four non-word latches) and guarded
  versions of the families (guards: monitor literals or assignments).
  Outcomes are cached across levels. On counters, frames become exact and
  logarithmic (k + 1 arrows at level k).
* **Thresholds of the design**: gates depending on one word only that
  compute w >= K (unsigned) are detected by bit-parallel simulation. Their
  signals (w >= K in both states, w' - K, and D(v) = w' - K) give families
  for phases: below K, v is unchanged; K stays reached; above K, v changes
  as w; crossing K, v changes by w' - K.
* **BMC leaves** (`--bmc=L`): obligations up to level L are solved on an
  unrolling of 2^L steps with stutter steps. Refutations block the cube arrow
  of the cores; these arrows are exact but not relative, so convergence is
  only concluded above level L.
* **Shifted initial states** (`--init-steps=r`): the error query asks for an
  r-step path from I followed by TF[k]; counterexamples of at most r + 1
  steps are found by BMC up front.
* Middle-point lifting keeps all bits of words whose difference or
  threshold signals occur in an applicable arrow.

Results (60 s, all witnesses validated by aigsim), `--families --bmc=5`:
counter C = 10^6 in 18 s (10^5 in 3.2 s); two-phase models with
counterexamples of 200, 2000 and 20000 steps in 0.6, 2.0 and 5.5 s (all
time out otherwise). Multiphase: 16 of 52 (`--signals`: 21, rIC3 IC3: 25);
newly solved are unsafe s_split_06 and s_split_07. The remaining obstacle
is that frames over-approximate T^{<= 2^k} from all states: the families
need guards against wrap-around, invalid states and the reset sequence of
the benchmark encoding, and facts that hold only on reachable states are
not expressible. Next: TPA on T restricted to a relatively inductive
state invariant.

### Without guard heuristics, with relative induction (`--rel-ind`)

The guard machinery (monitor automaton, guard cubes ranked by success and
by consistency with the error states) overfitted the benchmark encoding and
was replaced by one principle: the values of words are replaced by
relational signals, and the cores decide which other bits remain as the
condition of an arrow.

* Families are only tried unguarded; the failing ones are pooled per level.
  An obligation that violates a pooled family p is blocked by ( s, t, p ),
  where only the non-word bits of s and t are kept and then reduced by cores.
* `--bmc=L` only decides obligations (and records paths). A refutation is
  generalized relative to the level below (two copies of the frames, not
  the unrolling): word bits are replaced by the arithmetic signals of the
  pair, which are reduced by cores and by dropping the least significant
  ones first. If that arrow is not relative, the obligation is split as
  usual and the level below learns the missing facts. All arrows are
  relative, so convergence is checked at every level.
* `--rel-ind`: a state invariant Inv is learned IC3-style (relative
  consecution, core shrinking, literal dropping) from middle points whose
  left half fails, and every solver and unrolling constrains every copy of
  the state variables by Inv, i.e. TPA runs on Inv /\ T /\ Inv'.

Results (60 s; 120 s on the HWMCC dev set; all witnesses validated),
`--families --bmc=5 --init-steps=2 --rel-ind`:

| set (instances)  | this | `--signals` | defaults | rIC3 IC3 |
|------------------|------|-------------|----------|----------|
| multiphase (52)  | 23   | 21          | 18       | 25       |
| motivation (64)  | 39   | 56          | 11       |          |
| HWMCC dev (20)   | 4    | 4           | 5        |          |

Newly solved multiphase instances include s_split_51 (not solved by rIC3)
and the deep unsafe ones (48, 49, 52, 54: 10002-16002 steps). The
motivation regression comes with difference signals (`--diff-signals`
alone: 36 vs. 51). On very large designs, the copies of T for
`--init-steps` and `--rel-ind` exhaust memory (Problem17, 1.7M gates).
Open: s_split_44 and 02 reach the needed level quickly, but the top-level
search re-derives the phase relations obligation by obligation.
