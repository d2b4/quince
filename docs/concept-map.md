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

S5-24, found by the review of section 5 (2026-11-12): general laws of
`Rpower`, `ln` and `/` proved inside the files that first needed them,
some twice. `Analysis/BetaHalfLine` proves `Rpower_Rinv` (`Rpower (/ x) s
= Rpower x (- s)`), `Rinv_Rpower` (`/ x = Rpower x (- 1)`), `inv_one`
(`/ 1 = 1`) and `inv_le`, which is `Reals/Archimedean`'s
`Rinv_le_contravar` word for word; `Analysis/IteratedLogSeries`'
`rpower_neg_one` is `Rinv_Rpower` reversed; `Statistics/ChiSquared`'s
`Rpower_inv_2` (`Rpower (/ 2) s = / Rpower 2 s`) is a special case of
`Rpower_Rinv` with `Rpower x (- s) = / Rpower x s`, which no file states;
and `Analysis/GaussFormula`'s `le_of_ln_le` is the `≤` form of
`Analysis/Ln`'s `ln_lt_inv`. Gains: one statement of each law where a
search finds it, and `BetaHalfLine` shorter by about 25 lines (it has 278,
over the guideline). What builds on it: `rpower_neg_one` is used in
`IteratedLogRecipStep`, `IteratedLogTerm` and `DeepLearning/StageSuppSeries`,
`Rpower_inv_2` in `Statistics/TDensity`; the absent row The Gamma
function (d2b2) will need `Rpower` of a quotient again. Fix, one batch:
add `Rpower_inv_base`, `Rpower_neg` (`Rpower x (- s) = / Rpower x s` for
`0 < x`) and `Rpower_neg_one` to `Analysis/Rpower`, and `ln_le_inv` beside
`ln_lt_inv` in `Analysis/Ln`; move `inv_one` to `Reals/` if no lemma there
already gives it; replace the five local copies and `inv_le` by them, and
derive `Rpower_inv_2` or drop it.

S5-25, found by the review of section 5 (2026-11-12):
`Analysis/ImproperRight` (batch 154, 126 lines) repeats
`Analysis/ImproperLeft`'s section 2 and 3 with the ends exchanged:
`improper_right_unique`, `_le`, `_plus` and `_scal` are
`improper_left_unique`, `_le`, `_plus` and `_scal` step for step (a diff
with `left`/`right` and `head`/`foot` renamed differs only in which end
is fixed), and `foot` and `foot_bounds` mirror `head` and `head_bounds`.
`Analysis/Improper` (`improper_from_*`) proves the same four laws a third
time for the end at infinity. Gains: the four laws once, for any limit of
integrals as one end moves, and the next right-end lemmas (the absent
row The Gamma function (d2b2) needs an improper integral at `π/2`)
written once. What builds on it: only `Analysis/LogConvexImproper` uses
`ImproperRight`; 20 other files name `ImproperLeft`, so its
definitions stay. Fix, one batch: state the laws for a one-sided limit of
a family indexed by the moving end and its integrability proof (a
predicate such as `tends_within (P : forall c, Riemann_integrable f … ->
R) …`), prove uniqueness, order, sums and scalars there once, and make
the `improper_left_*` and `improper_right_*` laws one-line instances
without changing `is_improper_left` or `is_improper_right`; or, if
`Riemann_integrable` is closed under `t ↦ a + b - t` without continuity,
derive `ImproperRight`'s laws from `ImproperLeft`'s by that reflection.

S5-26, found by the review of section 5 (2026-11-12): two files over the
250-line guideline, each splitting by subject. `Analysis/GaussFormula`
(333 lines): section 1, the rising product `rising` with `rising_pos` and
`rising_shift` (also used by `GammaNegative`), and section 2, the bounds
of `Γ (x + n + 1)` from log-convexity, are separate from sections 3 and
4, Gauss's sequence and its limit. `Analysis/GammaNegative` (263 lines):
section 4, Gauss's formula at every regular point (`gauss_seq_pred` to
`gauss_formula_all`), is separate from the extension of `Γ` in sections
1 to 3. (`BetaHalfLine`, 278 lines, comes under the guideline by S5-24.)
Gains: files under the guideline, and `rising` importable without
Gauss's formula.
What builds on it: `GammaNegative` imports `GaussFormula`; nothing
imports `GammaNegative`. Fix, one batch: move `rising` and its two lemmas
to a new `Analysis/RisingProduct` (with `recurrence_rising` and
`rising_neq` from `GammaNegative` if they fit there), and section 4 of
`GammaNegative` to a new `Analysis/GaussFormulaAll`, with headers, ledger
rows in `Original-Analysis.md` and the map row The Gamma function (c3)
updated.

S5-27, found by the review of section 5 (2026-11-12): 21 of the 33 files
added under `Analysis/` since the last review (`c58b4ec0`) import 37
Quince modules they compile without. The candidates were the imports a
file's `.glob` never references, less tactic and instance modules
(`Ring`, `Linarith`, `Operations`, `Orders`, `Order`); each file compiled
with its whole list removed, in a scratch copy against the built tree:
`BetaHalfLine`: Abs ChainRule; `CylinderIntegral`: EuclideanNorm
Derivatives ChainRule IntegralRel ParamDerivative JointContinuity
OpenSubsets PartialIncrement Module; `CylinderPartial`: IntegralLinear;
`GammaComplex`: TrigDerivative; `GammaComplexRecurrence`: Continuity
TrigBounds; `GammaDuplication`: Exp GammaRecurrence; `GammaNegative`:
TaylorPoly; `Gronwall`: ExpDerivative; `ImproperRight`: Abs;
`IncrementBound`, `RealPoly`, `SmoothStep`: FunctionLimits each;
`IntegralPositive`: List Field Abs; `IteratedLogError`: Ln;
`IteratedLogRecipStep`: IteratedLogStep; `LogConvexImproper`: Exp Ln
ConvexFunction Inequalities; `RadialContinuity`: IntegralRel;
`RadialIntegral`: ListSum IntegralLinear; `SubstitutionOn`:
IntegralContinuous; `ProductRange`: Inequalities; `OpenSubsets`:
ModuleHom Inequalities. Gains: shorter rebuilds, and imports that say
what a file uses ([imports-and-layers.md](standards/imports-and-layers.md)).
What builds on it: a file further up that relied on one of these loads
fails once it is removed; the fix finds it in the full build. Fix, one
batch: remove the 37 imports, build, and add each to any file further up
that then fails.
