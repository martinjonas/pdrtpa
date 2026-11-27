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

## Known limitation and possible extension

Same-word signals express monotonicity (x' ≥ x) but not relations between
different words, e.g. x' − x = y' − y, which the LRA interpolants of TPA find
on these benchmarks. A second phase could add internal signals of small
arithmetic circuits: delta words D_x = x' − x (a subtractor) with prefix
equalities across delta words, P_i(D_x, D_y).
