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

**S13-20.** `Measure/SimpleDenseLinf`'s `nat_floor`, `0 ≤ y` giving merely some `j` with
`INR j ≤ y < INR (S j)`, proved by its own induction under the archimedean property, is
`Analysis/NatRound`'s `floor_nat_le` and `floor_nat_lt` at `j := floor_nat y`, which give
the integer untruncated and need neither `Univalence` nor `ExcludedMiddle`. Its one use is
`approx_uniform` in the same file; nothing else builds on it. What fixing it gains: one
lemma and its proof fewer, and no `strip_truncations` at the use. Fix, in one batch: import
`Analysis/NatRound` into `SimpleDenseLinf`, replace the use by `floor_nat (y * c)` with the
two lemmas (`y < INR (S j)` is `y < 1 + INR j` by `cbn [INR]`), and delete `nat_floor`.

**S13-21.** `Measure/ShearedPlane` has 389 lines against the guideline of 250, in three
sections of separate subjects: the shear on the plane, integrable (section 1, lines
52-174), and the difference on the plane with the `L¹` modulus of translation and the
iterated limit `plane_iterated_cv` (sections 2 and 3, lines 175-389). Seven files of
`Fourier/` load it (`GaussL1`, `GaussL2`, `GaussPlane`, `InversionAE`, `Plancherel`,
`PlancherelL2`, `PlancherelLimit`). What fixing it gains: two files under the guideline,
each loaded only where it is used. Fix, in one batch: move sections 2 and 3, with the
level-shifting lemmas they use (`Un_cv_relevel`, `choice_relevel`, `integral_relevel`), to
a new `Measure/ShearedPlaneLimit` over `ShearedPlane`, with its header, ledger row and map
reference, and import it in the `Fourier/` files that name its declarations.

**S13-22.** 43 imports in 14 of the 24 files added under `Measure/` since the last review
of section 13 (dc7b8581), each one removable alone with the file still compiling against
the built tree (not tested together; the other 165 files of the section were not
checked):
- `Completion`: `HPropLattice`
- `CompletionUnique`: `Universes.TruncType`, `Operations`
- `IntegralTranslateExtended`: `ExtendedReal`, `ChangeOfVariables`
- `IteratedVecSplit`: `Operations`, `FinArith`, `LebesgueBorel`
- `LebesgueDecompositionAny`: `HPropLattice`, `Order`
- `LinearLebesgue`: `Operations`
- `LinearLebesgueIntegral`: `Operations`, `HPropLattice`, `Subsets`, `DetMult`, `LinearChange`, `LinearElementary`, Stdlib's `Setoid`, `Morphisms`, `Ring`, `Field`
- `LinearSingular`: `Operations`, `Derived`, `MeasurableMap`, `Measure`, Stdlib's `Setoid`, `Morphisms`, `Ring`, `Field`
- `LinfComplex`: `Ring` (Reals)
- `SectionGenerators`: `HPropLattice`
- `SetIntegralAgree`: `Orders`, `HPropLattice`, `Derived`, `Order`, `Inequalities`, `Linarith`, `MeasurableMap`
- `ShearedPlane`: `ChangeOfVariables`
- `VecAppend`: `Operations`, `Derived`, `ExtendedSeries`, `LebesgueBorel`

What fixing it gains: each file names only the modules it uses, as S12-22's fix did for
`Topology/`; files that load these files gain nothing unless a module leaves their
closure. Fix, in one batch: drop them all, rebuild, and add back to any file further up
an import it relied on through these.
