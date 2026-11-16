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

**S5-28.** General facts about the quarter turn sit in a Beta file, and π/4's bounds are proved
three times. `Analysis/BetaWallis` (326 lines, over the guideline) opens with seven trigonometric
lemmas nothing about Beta needs to own: `sin_cos_pos`, `cos_sq_anti`, `sin_sq_mono`,
`pi_quarter_bounds` (`0 < π/4 < π/2` and `π/2 - π/4 = π/4`), `sin_cos_quarter`,
`sin_sq_quarter` and `cos_sq_quarter`. `Tan.tan_pi_quarter` and `Arctan.arctan_1` each prove
`π/4 = π/2/2` and π/4's bounds inline.

What fixing it gains: one statement of each fact, found where trigonometry is; BetaWallis falls to
about the guideline. What builds on it: nothing imports BetaWallis; `Tan` is imported by ten files,
none of which the move breaks. Fix, in one batch: move the seven lemmas to `Analysis/Tan` (169
lines, whose imports already give `cos_decreasing_02`, `sin2_cos2` and `square_le`), after
`pi_half_bounds`; prove `tan_pi_quarter` and `arctan_1` from `pi_quarter_bounds`; BetaWallis
imports them from Tan.

**S5-29.** `Complex/CExpAdd` proves `R_sum_range_minus` and `R_sum_range_plus` by induction, and
they are `Hierarchy/RangeSum`'s `sum_range_minus` and `sum_range_plus` at `R` (any ring and
semiring). Each is used once, in `Re_C_cauchy_coef` and `Im_C_cauchy_coef`.

What fixing it gains: no real copy of a ring law beside the general one. What builds on it:
nothing imports CExpAdd. Fix, in one batch: delete the two lemmas and use
`sum_range_minus` and `sum_range_plus` in their place.

**S5-30.** `Analysis/StirlingSequence` bounds the step of `stirling_log` by hand, while
`Analysis/LnRatioBounds.stirling_step_bounds` bounds the same step more sharply.
`stirling_log_step` makes `stirling_log n - stirling_log (S n)` convertibly
`stirling_step (INR (S n))`; `stirling_log_decreasing` proves it nonnegative from
`ln_one_plus_lower`, and `stirling_log_step_upper` proves it at most `1/2 (1/(n+1) - 1/(n+2))`
from `ln_one_plus_upper`, together about 45 lines, where `stirling_step_bounds` gives `0 <` and `< 1/(12 s) -
1/(12 (s + 1))` for every real `s > 0`.

What fixing it gains: one proof of the step's bounds. What builds on it: `Stirling`,
`StirlingError` and `Complexity/LogFactorial` import StirlingSequence; the two lemmas are used
only inside it (by `stirling_log_lower`, `stirling_log_cv` and `stirling_ratio_decreasing`). LnRatioBounds imports
nothing that reaches StirlingSequence. Fix, in one batch: StirlingSequence imports LnRatioBounds
and proves the two lemmas from `stirling_step_bounds` at `INR (S n)` (the upper with `1/12 ≤
1/2`), keeping their statements.

**S5-31.** The recurrence `f (x + n) = rising x n · f x` is proved by the same induction twice:
`Analysis/RisingProduct.recurrence_rising`, for an `f` with the recurrence at every regular point,
and `Analysis/GammaChordBounds.gamma_ext_rising`, for `Γ` at `x > 0`, where `gamma_ext_succ`
holds only for `x > 0`, so the first cannot give the second.

What fixing it gains: one proof, with each use an instance. What builds on it:
`gamma_ext_rising` is used by `StirlingError` and `GaussFormula`; `recurrence_rising` by
`GammaNegative`. Fix, in one batch: state the induction once in RisingProduct for a predicate `P`
closed under `x ↦ x + 1` on which `f` has the recurrence; `recurrence_rising` is its instance at
`gamma_regular` (with the closure step from its proof), `gamma_ext_rising` its instance at
`0 < x`, keeping both statements.
