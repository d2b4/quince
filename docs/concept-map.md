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


S24-4, found by the review of section 24 (2026-11-13): the strict
comparison of squares on `R` proved five times, in four sections, while
the non-strict forms each have one home (`Hierarchy/OrderedSquares`'s
`square_le` and `le_of_square_le`, `Reals/AbsTriangle`'s
`sq_le_of_abs_le`). `Differential/FDerivEuclid`'s `sqr_lt_compat`
(`0 ≤ a`, `a < b` give `a a < b b`); `Differential/CylinderAtlas`'s
`sqr_lt_of_abs_lt` (`|x| < e` gives `x x < e e`); `Topology/EuclideanCompact`'s
`lt_of_mult_self_lt` (`0 ≤ a`, `0 ≤ b`, `a a < b b` give `a < b`);
`Analysis/Sqrt`'s `abs_lt_of_sqr_lt` (`0 < e`, `x x < e e` give `|x| < e`)
and `Differential/DetMeasurable`'s `abs_lt_of_sq_lt`, the same with
`0 ≤ b`. Gains: one statement where a search finds it, and three proofs
fewer. What builds on it: `abs_lt_of_sqr_lt` is used in eleven files
(`Analysis/JointContinuityVec`, `RadialContinuity`, `RecursionBound`,
`ProductDivergent`, `Fourier/RiemannLebesgue`, `Measure/VecOpenSigma`
and five of `Differential/`), `abs_lt_of_sq_lt` in `HalfInterior` and
`ChartIntegral`, `sqr_lt_compat` in `InverseFunctionRn`,
`lt_of_mult_self_lt` in `Topology/SupContinuous`. Fix, one batch: state
the four forms once beside `sq_le_of_abs_le` (or in `Analysis/Sqrt` if
`linarith` is needed and `Reals/` cannot load it), `abs_lt_of_sqr_lt`
under `0 ≤ e`, delete the other copies and point their users there.

S24-5, found by the review of section 24 (2026-11-13): the integral of a
compactly supported top form is built twice, for an oriented atlas
(`Differential/ChartIntegral`, `PartitionIntegral`, `ManifoldIntegral`)
and for an oriented atlas with boundary (`HalfChartIntegral`,
`HalfPartitionIntegral`, `HalfIntegral`, whose headers call them "the
half-space case" of the first three). The second copies the first's
proofs step for step: the local lemmas `integrand_i`, `integrand_j` and
`top_arith` have one name in both chart files, `chart_integral_split`,
`chart_integral_swap`, `partition_integral_unique` and
`partition_integral_chart` reappear with `half_` and the same tactic
scripts, and `IntegralValue`, its `ishprop`, `_eq`, `_chart` and `_plus`
likewise. The six files have 1,197 lines. Gains: Michor's double sum
(10.3) and the choice-free integral proved once, and the absent density
row (c3) would reuse them rather than copy them a third time. What
builds on it: `StokesManifold` uses both integrals,
`DiffeoManifoldIntegral` the first. Fix, one batch: state the double sum
and the integral value once over an abstract chart integral (a function
of a chart and a form, additive over a finite list of multiples, with
one value through two charts for a form supported in their overlap), in
a new file under `Differential/`, and derive `partition_integral_unique`,
`manifold_integral` and their `half_` forms from it, deleting the copied
proofs; the chart-level files stay.

S24-6, found by the review of section 24 (2026-11-13): that being
multilinear and alternating is a proposition is proved three times, as a
`Local Lemma ishprop_form_at` with one script in
`Differential/HalfFormDeriv`, `BoundaryForm` and `ManifoldExtDeriv`
(public there), each proving `IsHProp (IsMultilinear f)` inline;
`Tensor/Multilinear` has no such instance. Gains: an instance where the
class is defined, found by `exact _`, and three proofs fewer. What builds
on it: the three lemmas' callers, one each. Fix, one batch: an instance
`ishprop_ismultilinear` in `Tensor/Multilinear` (the target a set), and
the three lemmas replaced by `exact _`.

S24-7, found by the review of section 24 (2026-11-13):
`Differential/HalfFormDeriv` has 425 lines and splits by subject: its
sections 1-3 (lines 40-240) are the derivative of a reading on a
half-open set of `R`ⁿ⁺¹ (`IsSmoothHalfReading`, `half_ext_deriv`, its
sums and support), used by `StokesHalfReading`; sections 4-5 are `half_d`
on an atlas with boundary and its naturality, used by `StokesManifold`,
as `ExtDeriv` and `ManifoldExtDeriv` are two files. Gains: the line
guideline, and `StokesHalfReading` no longer loads the atlas part. What
builds on it: those two files. Fix, one batch: move sections 4-5 to a new
file `Differential/HalfAtlasExtDeriv` with its own header and ledger row,
and point `StokesManifold` at it.

S24-8, found by the review of section 24 (2026-11-13): 263 Quince imports
in 95 of the files the section's rows name that the file compiles
without. Each file's imports whose declared names it never mentions
(modules of notations or instances among them, unlike S23-6) were removed
together from a scratch copy compiled against the built tree; where that
failed, each was removed alone, and those listed compiled alone (removed
together they may not, so the fix adds back any one a file needs). Four
single removals timed out and are not listed. `Analysis/ContinuousPartials`: Derivatives; `Analysis/VecChainRule`:
Matrix; `Differential/BoundaryChart`: ListSum EuclideanNorm CkOn
SmoothOn; `Differential/BoundaryForm`: FiniteSumRing CompactSubspace CkOn
DetFirstRow; `Differential/BoundaryOrientation`: DotProduct Derivatives
FunctionLimits PartialIncrement CkOn SmoothMap VecInsert HalfBoundary;
`Differential/BumpCover`: DotProduct OpenVec; `Differential/BumpSum`:
ClosedBall; `Differential/ChartExtDeriv`: MatrixRing ListSum FiniteSum
FiniteClosure SmoothLocal FormPartials; `Differential/ChartExtend`:
Hausdorff; `Differential/ChartIntegral`: SmoothOn;
`Differential/ChartSum`: RangeSum Compact SigmaAlgebra FormChart
Orientation BumpCover Partition; `Differential/CkOn`: ListTheory
OpenSubsets; `Differential/CkOnCompose`: DotProduct Gradient;
`Differential/ClosedBall`: RealMetric SmoothOn;
`Differential/CompactIntegrable`: SmoothOn FormChart;
`Differential/CompactSupportForm`: Derivatives IteratedPartialsOpen;
`Differential/Cotangent`: FiniteSumRing Hausdorff;
`Differential/CrossChart`: Matrix OpenVec SigmaAlgebra MeasurableMap
SmoothOn TransitionJacobian; `Differential/CylinderField`:
PartialIncrement OpenVec SmoothMap; `Differential/CylinderSmooth`:
IteratedPartialsOpen; `Differential/DeRham`: CkOn ExtDeriv;
`Differential/DeRhamPullback`: ExtDeriv; `Differential/DeRhamStar`:
OpenSubsets; `Differential/DetMeasurable`: HPropLattice
FrechetDerivative; `Differential/DiffeoIntegral`: HPropLattice OpenVec
OpenSubsets Metric CompactBox EuclideanCompact MeasureLimits ExtendedSup;
`Differential/DiffeoLsc`: HPropLattice DotProduct FrechetDerivative
ContinuityVec ContinuityDet; `Differential/DiffeoManifoldIntegral`:
CompactIntegrable; `Differential/DiffeoMeasurableEq`: HPropLattice
IntegralScaling; `Differential/ExtDeriv`: Update;
`Differential/ExtDerivExpand`: Wedge; `Differential/FormChart`: Matrix
MatrixRing Hausdorff TangentMap; `Differential/FormCutoff`: CkOn;
`Differential/FormPartials`: IteratedPartialsOpen;
`Differential/FormSums`: TaylorPoly; `Differential/Forms`: Update
TaylorPoly; `Differential/HalfAtlas`: DotProduct CkOn;
`Differential/HalfBoundary`: Derivatives PartialIncrement CkOn;
`Differential/HalfBump`: OpenVec OpenSubsets;
`Differential/HalfChartIntegral`: SigmaAlgebra HalfSpace;
`Differential/HalfForm`: Matrix HalfSpace; `Differential/HalfFormDeriv`:
PartialIncrement SmoothLocal; `Differential/HalfIntegral`: SigmaAlgebra;
`Differential/HalfInterior`: CompactBox SmoothOn ClosedBall;
`Differential/HalfJacobian`: Derivatives OpenVec;
`Differential/HalfJacobianTop`: MatrixRing FrechetDerivative
PartialIncrement CkOn; `Differential/HalfNull`: MeasurableMap;
`Differential/HalfOrientation`: VecInsert; `Differential/HalfPartition`:
OpenVec HalfSpace; `Differential/HalfPartitionIntegral`: HalfSpace
HalfHull; `Differential/HomotopyOp`: OpenSubsets IteratedPartialsOpen;
`Differential/HomotopyOpForm`: Update; `Differential/LocalSum`: OpenVec
CkOn SmoothOn; `Differential/ManifoldClosedForms`: Update Hausdorff
OpenVec PartialIncrement IteratedPartialsOpen FormPartials ExtDeriv;
`Differential/ManifoldCylinderOp`: List OpenVec CkOn ExtDeriv SmoothMap
SmoothForm ChartExtDeriv; `Differential/ManifoldDeRham`: List Hausdorff
OpenVec PartialIncrement ExtDeriv SmoothForm ChartExtDeriv;
`Differential/ManifoldDeRhamHomotopy`: OpenVec ExtDeriv Tangent;
`Differential/ManifoldDeRhamPullback`: Hausdorff OpenVec;
`Differential/ManifoldExtDeriv`: ListSum Matrix Hausdorff OpenVec
PartialIncrement IteratedPartialsOpen SmoothOn;
`Differential/ManifoldFormPullback`: Wedge;
`Differential/ManifoldIntegral`: RangeSum SigmaAlgebra FormChart
Partition; `Differential/Orientation`: Matrix ChartJacobian;
`Differential/OrientationAtlas`: PartialIncrement OpenVec OpenSubsets;
`Differential/PartitionExists`: SigmaAlgebra FormChart SmoothForm
Orientation; `Differential/PartitionIntegral`: RangeSum SigmaAlgebra
FormChart Partition; `Differential/PrependAlternating`: SymmetricGroup
WedgeOneLast; `Differential/Pullback`: Wedge IteratedPartialsOpen;
`Differential/PullbackExtDeriv`: FiniteSumTypes;
`Differential/PullbackPartials`: PartialIncrement;
`Differential/ReflectedChart`: FrechetDerivative;
`Differential/SmoothForm`: Matrix MatrixRing FiniteType FiniteClosure
PartialIncrement; `Differential/SmoothInv`: ClosedBall;
`Differential/SmoothOn`: DotProduct FrechetDerivative;
`Differential/SmoothOne`: PartialIncrement; `Differential/SmoothPlateau`:
ClosedBall; `Differential/StarContraction`: MatrixRing;
`Differential/StokesBox`: DotProduct Continuity FrechetDerivative
SigmaAlgebra MeasurableMap Measure IteratedPartialsOpen;
`Differential/StokesBoxGeneral`: DotProduct FunctionLimits Continuity
FrechetDerivative SigmaAlgebra MeasurableMap Measure Integral
IteratedPartialsOpen; `Differential/StokesBoxOn`: DotProduct
FunctionLimits Continuity SigmaAlgebra MeasurableMap Measure
IteratedPartialsOpen PullbackPartials; `Differential/StokesChain`:
VecInsert StokesBox; `Differential/StokesCube`: MatrixRing;
`Differential/StokesCubeOn`: Matrix; `Differential/StokesHalf`:
SigmaAlgebra MeasurableMap Measure Integral FormPartials ExtDerivExpand;
`Differential/StokesHalfReading`: CompactBox HalfHull HalfExtDeriv;
`Differential/TangentBasis`: OpenVec Compact Hausdorff;
`Differential/TangentChart`: OpenVec PartialIncrement RadialIntegral
Compact Hausdorff CkOn; `Differential/TangentLocal`: Compact;
`Differential/TransitionDiffeo`: Matrix OpenVec SmoothOn ChartJacobian;
`Differential/TransitionJacobian`: Derivatives SmoothOn Forms;
`Differential/VectorField`: Hausdorff; `Measure/DyadicSteps`:
MeasurableExtended; `Measure/VecOpenSigma`: HPropLattice DotProduct;
`Tensor/WedgeOne`: FiniteSum FiniteSumTypes FinArith BlockSign
PermExtend; `Tensor/WedgeOneLast`: Update FinArith; `Topology/Subspace`:
HPropLattice; `Topology/SupContinuous`: OpenVec InnerNorm.
Gains: the standard of `imports-and-layers.md`, and fewer loads in the
slowest part of the build. What builds on it: nothing. Fix, one batch
(two, split by file name, if the build runs past the bound): remove them
with a script that keeps line breaks, build each file, add back any one a
file then needs; the full build shows whether a file further up relied on
a removed load.
