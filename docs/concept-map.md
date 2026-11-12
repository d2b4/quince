# Concept map

The library's table of contents, written ahead of its content. Each
node is a subject Quince intends to cover, with its state, the
`theories/` directory it lands in, and the sources it draws on. Work is
chosen by walking this map; see
[process/selecting-sources.md](process/selecting-sources.md).

States: **present** (the node's files exist and follow the standards),
**partial** (some files exist), **defect** (files exist but violate a
standard and must be refounded before the node grows), **absent**.
Order within a section is the intended build order; later nodes depend
on earlier ones.

A node whose sources begin with "original" has no upstream proof. Its
statement list comes from the reference it names, which need not be
checked out: a session writes the statements from that reference and
proves them fresh, as the HoTT Book rows of section 2 did. Such a node is
not blocked for want of a checkout.

A row naming FormalML is re-proved: FormalML's proofs are classical and
built on Coquelicot, so a session restates them over Quince's reals and
hierarchy, with `ExcludedMiddle` as a section hypothesis where they need
it. Its license gate and ledger section are done by the first batch
that reads it.

A row's Sources cell names the node's upstream sources and the Quince
files it landed in. It does not list declarations: the files hold them,
and the ledger records each file's origin. Planning reads this map
often, so a row stays short enough to compare with its neighbours. A
Sources cell does not explain how a proof goes; the file header does.
Nor has a row a field for what is proved: the file's header says that,
under the citation check, and the row names the file.
An absent row may end with a link to its hint in [hints/](hints/README.md),
which gives a planning session the statements, a route and the
declarations to reuse. A present row keeps its link only when file
headers cite the hint as their route's record.

The map holds current state only: open defects, open foundation gaps
and each node's state. A fix deletes its defect's entry and a closed gap
its paragraph; what was fixed or closed, a review that found nothing,
and the map's revision history are recorded in commit messages, which
`git log` reads.

Revise the map when a node changes state, not on a schedule: update
the node's row. The batch's commit message records what changed.

## 0. Kernel (imported, not built)

Coq-HoTT `Basics`, `Types`, `Truncations`, `HIT`, `Colimits`,
`Modalities`, `Universes`, `Spaces`. The line is
[standards/kernel.md](standards/kernel.md). Nothing to fill.

## 1–32. The sections, one file each

Each section is one file under [concept-map/](concept-map/), so that the
map grows by small files and a session reads only the section it
works in. Every file follows the states, order and row rules above. The
reading lists of sections 22–32, with proof ideas, are under
[literature/](literature/README.md).

| Section | Directory | File |
| --- | --- | --- |
| 1. Hierarchy | `theories/Hierarchy/` | [01-hierarchy.md](concept-map/01-hierarchy.md) |
| 2. Numbers | `theories/Numbers/` | [02-numbers.md](concept-map/02-numbers.md) |
| 3. Order theory and domains | `theories/OrderTheory/` | [03-order-theory.md](concept-map/03-order-theory.md) |
| 4. Combinatorics | `theories/Combinatorics/` | [04-combinatorics.md](concept-map/04-combinatorics.md) |
| 5. Analysis | `theories/Analysis/` | [05-analysis.md](concept-map/05-analysis.md) |
| 6. Probability and statistics | `theories/StatsBook/` | [06-probability.md](concept-map/06-probability.md) |
| 7. Category theory | `theories/Categories/` | [07-category-theory.md](concept-map/07-category-theory.md) |
| 8. Experiments | `theories/Experiments/` | [08-experiments.md](concept-map/08-experiments.md) |
| 9. Algebra | `theories/Algebra/` | [09-algebra.md](concept-map/09-algebra.md) |
| 10. Number theory | `theories/NumberTheory/` | [10-number-theory.md](concept-map/10-number-theory.md) |
| 11. Linear algebra | `theories/LinearAlgebra/` | [11-linear-algebra.md](concept-map/11-linear-algebra.md) |
| 12. Topology and metric spaces | `theories/Topology/` | [12-topology.md](concept-map/12-topology.md) |
| 13. Measure theory | `theories/Measure/` | [13-measure-theory.md](concept-map/13-measure-theory.md) |
| 14. Optimisation | `theories/Optimization/` | [14-optimisation.md](concept-map/14-optimisation.md) |
| 15. Markov decision processes and reinforcement learning | `theories/MDP/` | [15-mdp.md](concept-map/15-mdp.md) |
| 16. Multilinear algebra and tensors | `theories/Tensor/` | [16-tensors.md](concept-map/16-tensors.md) |
| 17. Rewriting and the metatheory of dependent type theory | `theories/TypeTheory/` | [17-type-theory.md](concept-map/17-type-theory.md) |
| 18. Computational complexity | `theories/Complexity/` | [18-complexity.md](concept-map/18-complexity.md) |
| 19. Categorical logic and proof theory | `theories/Logic/` | [19-logic.md](concept-map/19-logic.md) |
| 20. Statistical learning theory | `theories/Learning/` | [20-learning.md](concept-map/20-learning.md) |
| 21. Theory of deep networks | `theories/DeepLearning/` | [21-deep-networks.md](concept-map/21-deep-networks.md) |
| 22. Mathematical statistics | `theories/Statistics/` | [22-statistics.md](concept-map/22-statistics.md) |
| 23. Differential calculus in normed spaces | `theories/Differential/` | [23-differential-calculus.md](concept-map/23-differential-calculus.md) |
| 24. Calculus on manifolds | `theories/Differential/` | [24-manifolds.md](concept-map/24-manifolds.md) |
| 25. Complex analysis | `theories/Complex/` | [25-complex-analysis.md](concept-map/25-complex-analysis.md) |
| 26. Fourier and harmonic analysis | `theories/Fourier/` | [26-fourier.md](concept-map/26-fourier.md) |
| 27. Functional analysis and operator theory | `theories/Functional/` | [27-functional-analysis.md](concept-map/27-functional-analysis.md) |
| 28. Partial differential equations | `theories/PDE/` | [28-pde.md](concept-map/28-pde.md) |
| 29. Synthetic and categorical differential geometry | `theories/Synthetic/` | [29-synthetic-differential-geometry.md](concept-map/29-synthetic-differential-geometry.md) |
| 30. Analytic combinatorics | `theories/AnalyticCombinatorics/` | [30-analytic-combinatorics.md](concept-map/30-analytic-combinatorics.md) |
| 31. Synthetic homotopy theory | `theories/SyntheticHomotopy/` | [31-synthetic-homotopy.md](concept-map/31-synthetic-homotopy.md) |
| 32. Coq-HoTT outside the closed core | by subject, under `theories/` | [32-coq-hott-outside-core.md](concept-map/32-coq-hott-outside-core.md) |

## Open foundation gaps, taken after defects and before new nodes

## Known defects, in the order the process takes them

IDs are stable ([reviewing.md](process/reviewing.md)).

S22-5, found by the review of section 22 (2026-11-07): seven
inequalities of the real exponential with no measure in them
(`exp_minus_one_bound`, `exp_two_abs_le`, `exp_scaled_minus_one`,
`exp_shift_bound`, `mul_exp_shift_bound`, `mul_exp_ge_neg_inv`,
`mul_exp_ge_tail`) are section 1 of `Statistics/TiltedMean`, which has
391 lines against the 250-line guideline, and `square_le_exp` (`t² ≤
4 (e^t + e^{-t})`) is in `Statistics/CramerTilt`, beside
`Analysis/Exp`'s `abs_le_exp_plus_exp_neg`. Users: `TiltedMean` alone,
and `TiltedMean` and `CramerTilt` for `square_le_exp`. A later file
needing an increment bound on `exp` would have to load Cramér's theorem.
Fix, one batch: move the eight lemmas to a new `Analysis/ExpBounds`
(importing `Exp` and the `Reals` files they use) and import it in
`TiltedMean` and `CramerTilt`; statements unchanged.

S22-6, found by the review of section 22 (2026-11-07): the algebra of
finite products `prod_range_mult`, `prod_range_all_one`,
`prod_range_pick`, `prod_range_off`, `prod_range_swap` and
`sum_range_pick` is section 1 of `Statistics/CramerTilt`, though none is
about probability, and `Analysis/InfiniteProduct`'s `prod_range_sqr` is
`prod_range_mult` at `c = a`, proved again. Users: `CramerTilt` and
`CramerLower`; `prod_range_sqr` in `InfiniteProduct` alone. Fix, one
batch: move the five product lemmas to `Analysis/InfiniteProduct`
(211 lines) or a new `Analysis/ProductRange`, `sum_range_pick` beside
them, derive `prod_range_sqr` from `prod_range_mult`, and import the
file where they are used; statements unchanged.

S14-8, found by the review of section 14 (2026-11-11): `Optimization/Smooth`'s
`descent_lemma` takes `ExcludedMiddle` only through `Analysis/FTC`'s
`increment_le_const` (by the mean value theorem), and `GradientDescent`,
`GradientDescentLinear` and `StochasticStep` take it only through
`descent_lemma`: scratch copies with an `ExcludedMiddle`-free descent lemma
admitted compile without their `ExcludedMiddle` context. Since 2026-11-07
`Differential/MeanValueCurve` bounds an increment by a continuous induction
over `Reals/Completeness`'s least upper bound and `Rle_lt_dec`, with no
excluded middle; `Optimization/` may not import `Differential/`, but the same
induction on the line, over `derivable_pt_lim`, needs only `Reals/` and
`Analysis/Derivatives`. Gains: gradient descent rows (a) and (b) lose a
hypothesis, and so may the about twenty files that import `Smooth` or
`GradientDescent` (section 21's implicit-bias files among them). Fix, one batch: prove
`increment_le_const` (and `increment_ge_const`) without `ExcludedMiddle`, in
`Analysis/FTC` outside its section or a new `Analysis/` file, by that
induction; drop the `ExcludedMiddle` contexts the scratch check named; update
headers, ledger rows and map rows (a), (b) and (a1); statements unchanged but
for the hypothesis.

S14-9, found by the review of section 14 (2026-11-11): `Optimization/GradientDescentLinear`
cites Garrigos and Gower, arXiv 2301.11235, Theorems 3.6 and 3.9 "for the
statements", without version or page; in v3 both hold for every step
`0 < γ ≤ 1/L` (pp. 17 and 18, rendered), and the file proves the step `1/L`
only, Remark 3.7's choice for 3.6, without saying so; it also states 3.9 at
any level `fs` where PL holds, not only `inf f`, a generalisation. Karimi,
Nutini and Schmidt's Theorem 1 (arXiv 1608.04636v4, p. 2, rendered) is the
step `1/L` and matches. `Optimization/Smooth` cites Nesterov's Lemma 1.2.3,
from the closed book that the backlog line of 2026-11-08 names only for
`GradientDescent`. Fix, one batch, comments and docs only: name the special
case, version and pages in the header, ledger row and map row (b); add the
remainder, every step up to `1/L` in Theorems 3.6 and 3.9, as an absent row
beside (a2); extend that backlog line to `Smooth`.
