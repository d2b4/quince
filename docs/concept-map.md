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

**S26-7.** Three small lemmas in section 26 are proved again beside a copy the library
already has. `GaussL1`'s local `lintegral_translate` is, statement and proof,
`Measure/IntegralTranslateExtended`'s theorem of the same name, which landed after it
(f8d9d283); `gaussian_nonneg` is proved twice as a local lemma, in `GaussL1` and
`PlancherelLimit`, each as `Rlt_le_incl` of `GaussKernel`'s `gaussian_pos`; and `Gaussian`'s
local `two_pi_pos` repeats `Analysis/Pi`'s, which that file imports and eleven other files
in `Fourier/` use. What fixing it gains: one statement each. Nothing outside the three
files depends on the copies. Fix, in one batch: move `lintegral_translate` from
`IntegralTranslateExtended` into `Measure/IntegralTranslate`, beside `integral_translate`
(both files import it), and delete `GaussL1`'s copy, keeping its per-lemma `HasTrChoice`
binder if the universe levels ask for it (the header says some steps need another level);
put `gaussian_nonneg` after `gaussian_pos` in `GaussKernel` and delete both copies; delete
`Gaussian`'s `two_pi_pos`.

**S26-8.** Two files in section 26 run over the 250-line guideline and split by subject,
against [file-layout.md](standards/file-layout.md). `GaussL1` (548 lines): its sections 1
to 3 (lines 53 to 397: `integrable_sheared_gen`, `integrable_plane_diff`, `translate_mod`
and its bounds, `plane_iterated_cv`) are about `(x, u) ↦ h (x − e u) g (u)` for any
integrable `h` and `g` and name no Gaussian, while sections 4 and 5 are the Gaussian
smoothing in `L¹`. `TransformDecay` (308 lines): sections 1 to 3 are the transform's uniform
continuity (`fourier_transform_uniform`), section 4 the Riemann–Lebesgue lemma
(`riemann_lebesgue_line`), two results the row names apart. Users: `GaussPlane` uses
sections 1 to 3 of `GaussL1`; `GaussL2`, `PlancherelL2`, `InversionAE`, `PlancherelDamped`,
`PlancherelLimit` and `Plancherel` load `GaussL1`; `TransformDerivative`, `PlancherelDamped`
and `PlancherelLimit` load `TransformDecay`. Fix, in one batch: move `GaussL1`'s sections 1
to 3 into a file of their own (under `Measure/` if its imports stay inside that layer, as
they appear to), loaded by `GaussL1` and `GaussPlane`; split `TransformDecay` into the
uniform continuity and `Fourier/RiemannLebesgueLine`; point each user at the file it needs.

**S26-9.** Files landed in section 26 since its last review compile without imports they
name, against [imports-and-layers.md](standards/imports-and-layers.md), by the test S11-20
took: each candidate (a Quince module none of whose declared names the file mentions)
dropped from a scratch copy, and the set that compiles dropped together.
The 92 imports, by file: `CircleMeasure` (`TrigDerivative`); `CircleReflect`
(`IntegralLinear`, `IntegrableSets`); `CircleWindow` (`Abs`, `AbsTriangle`,
`TrigDerivative`, `ChangeOfVariables`, `IntegralDilate`, `TrigIntegrals`);
`DirichletQuotient` (`MeasurableMap`, `TrigIntegrals`, `FejerIntegral`); `GaussL2`
(`Derived`, `Dist`, `IntegralTranslate`, `IntegralDilate`, `ProductMeasure`,
`ProductSigmaFinite`, `Tonelli`, `LinearChange`, `ChangeOfVariables`, `ComplexFubini`);
`GaussPlane` (`Dist`, `Sequences`, `LimitAlgebra`, `DominatedConvergence`, `LpTranslate`,
`Tonelli`, `Fubini`, `LinearChange`, `ChangeOfVariables`); `Gaussian`
(`ProbabilityMeasure`); `KernelProduct` (`Projective`); `MeanPolynomial` (`Projective`);
`Multiplication` (`Integrable`, `SigmaFinite`); `Plancherel` (`AbsTriangle`, `Dist`,
`FunctionLimits`, `Multiplication`); `PlancherelDamped` (`Abs`, `AbsTriangle`,
`Archimedean`, `Sequences`, `LimitAlgebra`, `FunctionLimits`, `Exp`, `Pi`,
`IncreasingLimit`, `LpIntegrable`, `L2Inner`, `IntegralDilate`); `PlancherelL2` (`Dist`,
`Filter`, `FilterConstructions`, `FilterLimit`, `MetricLimit`, `LpSpace`, `LpModule`,
`LpSpaceComplete`); `PlancherelLimit` (`Ring`, `Abs`, `AbsTriangle`, `Dist`, `Archimedean`,
`FunctionLimits`, `Exp`, `Pi`, `IncreasingLimit`, `L2Inner`, `IntegralDilate`,
`Multiplication`); `Pointwise` (`AbsTriangle`, `Archimedean`, `MeasurableMap`,
`MeasurableInverse`); `QuotientBound` (`AbsTriangle`, `MeasurableMap`, `IntegralLinear`,
`TrigIntegrals`, `KernelProperties`); `SquareWave` (`AbsTriangle`, `FejerIntegral`);
`Transform` (`Sqrt`, `IntegralLinear`); `TransformDecay` (`MeasurableMap`);
`TransformDerivative` (`MeasurableMap`); `TranslatePairing` (`AbsTriangle`, `LimitAlgebra`,
`MeasurableMap`, `DominatedConvergence`); `TrigFunctions` (`Projective`). Only modules none
of whose names the file mentions were tried, so `Hierarchy/Notations`, `Reals/Axioms` and
imports used by name were not.
What it costs: a change to a dropped module rebuilds files that do not use it. Fix, in one
batch: remove them, rebuild, and add an import further up wherever a file relied on one
transitively.

**S26-10.** `Fourier/KernelProperties`'s header says its properties "are those of
Proposition 173" of the MIT 18.102 notes (Spring 2021, p. 83), and the citation sweep's row
in [26-fourier.md](sources/citation-sweep/26-fourier.md) marks it "matches" with
"non-negative, even and of period `2π`, and continuous". The proposition, read on the
rendered page of the full notes from the course's OCW lecture-notes page, states (1) `K_N ≥
0` and `K_N (x) = K_N (−x)` and (2) period `2π` for the Fejér kernel only: not continuity,
and nothing of the Dirichlet kernel, whose `dirichlet_even`, `dirichlet_periodic` and
`continuity_pt_dirichlet` the file also proves. The 2026-11-11 backlog line found this and
waited on the notes, which are now known to be on that page. What fixing it gains: a citation
that credits only what the source states. Fix, in one batch: the header credits
Proposition 173 (1) and (2) for `fejer_nonneg`, `fejer_even` and `fejer_periodic` and calls
the rest original steps; the sweep row and the ledger row in `Original-Analysis` say the
same; the backlog line goes.

**S26-11.** The hint for section 26's Fourier transform (b),
[hints/26-fourier.md](hints/26-fourier.md), was last edited by the batch that landed (b2)
(9d03ccb0) and still reads as a plan for it: its Route ends "What is left is (b2)", its step 5
says the extension lemma "is absent from `Topology/`", and its Obstacles say "the isometric
extension (step 5) needs a general Topology lemma that does not exist". That batch added
`Topology/IsometricExtension` (`isometric_extension_map`, `isometric_extension_at`,
`isometric_extension_iso`, for an isometry on a dense part into a complete space). The rows
left, (b3) and (b3b), are not mentioned. What it costs: a session planning (b3) reads that its
first step is missing, as S26-6's reader did for density. Fix, in one batch: rewrite the (b)
hint for (b3) and (b3b): what `IsometricExtension` and `PlancherelL2` give, what (b3) adds
(linearity of `fourier_l2_map`, the bounded linear extension of Axler's Exercise 14 of 6C),
and the obstacles that remain (no complex Hilbert space: `L2C` is real).
