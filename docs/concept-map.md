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

S7-16, found by the review of section 7 (2026-11-13): the import policy
of `docs/standards/imports-and-layers.md` (2026-11-06) was applied to
`theories/Categories/` only for the worst cases (`01cfca56`). The review
tested every import of a `Quince` module that a file's built `.glob`
does not reference outside its import statements, 351 imports in 137 of
the section's 198 files, each removed alone from a scratch copy compiled
against the built tree: 259 of them, in 120 files, are not needed.
Of these, 160 are `Hierarchy/Operations` or `Hierarchy/Notations` (in
82 files, `Abelian` to `ZeroObject`), and 99, in 54 files, are other
modules: `Abelian` 1 (`DirectSum`); `AbelianEpiStable` 1 (`Equalizer`); `Additive` 1 (`Monoid`); `AdjunctionComposeLaws` 1 (`NaturalTransformation`); `AdjunctionFunctorial` 1 (`NaturalTransformation`); `CartesianMorphism` 1 (`FullyFaithful`); `CategoryEquality` 2 (`Iso`, `FullyFaithful`); `Cokernel` 1 (`Terminal`); `Continuity` 1 (`NaturalTransformation`); `FourLemma` 1 (`WildCore`); `FundamentalPregroupoid` 1 (`FullyFaithful`); `GeneralAdjoint` 1 (`Graph`); `GlueExponential` 2 (`Terminal`, `BinProduct`); `GlueProducts` 2 (`Terminal`, `CartesianClosed`); `GrothendieckLaws` 1 (`FunctorCategory`); `GroupoidCategory` 1 (`FullyFaithful`); `Kernel` 1 (`Terminal`); `LaxCommaLaws` 2 (`FunctorCategory`, `CatPrecategory`); `MonoidalCoherence` 1 (`MonoidalFunctor`); `Preadditive` 1 (`AlgebraStructures`); `PresheafExponential` 3 (`FunctorCategory`, `Terminal`, `BinProduct`); `RelativeSkewMonoid` 2 (`FunctorCategory`, `SkewMonoidal`); `RelativeSkewRoundTrip` 1 (`FunctorCategory`); `SigmaUnivalent` 1 (`Functor`); `SpecialAdjoint` 2 (`Graph`, `Terminal`); `SpecialInitial` 1 (`Equalizer`); `SumCategory` 1 (`FullyFaithful`); `WildAdjointBuild` 2 (`WildProd`, `WildEquivInstances`); `WildBinCoproducts` 2 (`WildProd`, `WildProducts`); `WildBinCoproductsMonoidal` 9 (`WildProd`, `WildBifunctor`, `WildBifunctorCompose`, `WildNatTrans`, `WildBraiding`, `WildSymmetricMonoidal`, `WildProducts`, `WildBinProductsFunctor`, `WildBinProductsSym`); `WildBinProducts` 1 (`WildEquiv`); `WildBinProductsAssoc` 3 (`WildBifunctorCompose`, `WildBraiding`, `WildProducts`); `WildBinProductsMonoidal` 7 (`WildBifunctorCompose`, `WildNatTrans`, `WildBraiding`, `WildTwist`, `WildTwistMonoidal`, `WildProducts`, `WildBinProductsSym`); `WildBinProductsSym` 2 (`WildEquivInstances`, `WildProducts`); `WildBraiding` 1 (`WildProd`); `WildCoproducts` 3 (`WildProd`, `WildNatEquiv`, `WildZeroGpd`); `WildDisplayedEquivLaws` 1 (`WildGroupoid`); `WildDisplayedEquivMaps` 1 (`Category`); `WildEquiv` 1 (`WildGroupoid`); `WildEquivGpd` 1 (`WildProd`); `WildEquivInstances` 1 (`WildCore`); `WildMonoidEnriched` 4 (`WildOpposite`, `WildBifunctorCompose`, `WildNatEquiv`, `WildProducts`); `WildMonoidObject` 1 (`WildNatTrans`); `WildMonoidObjectOp` 1 (`WildNatTrans`); `WildMonoidalOp` 3 (`Category`, `WildProd`, `WildNatTrans`); `WildPType` 1 (`WildInitialTerminal`); `WildPTypeEquiv` 2 (`Category`, `WildCore`); `WildPTypeTwoOne` 2 (`Category`, `WildGroupoid`); `WildProducts` 1 (`WildProd`); `WildSymmetricMonoidal` 3 (`WildProd`, `WildNatTrans`, `WildNatEquiv`); `WildTwist` 5 (`WildProd`, `WildEquivFunctor`, `WildEquivInstances`, `WildBifunctorCompose`, `WildNatEquiv`); `WildTwistMonoidal` 3 (`WildProd`, `WildEquivInstances`, `WildBifunctorCompose`); `WildYonedaZeroGpd` 1 (`WildEquivCore`); `WildZeroGpdLimits` 2 (`WildOpposite`, `WildNatTrans`).
Imports the `.glob` references were not tested, so the count is a lower
bound. What fixing gains: smaller dependency sets, so fewer rebuilds when
a low file of `Categories/` changes, and imports that say what a file
uses. What builds on it: section 17's `TypeTheory/` and section 19's
`Logic/` load these files; removing an import from a file does not
change what files further up see, since `Require Import` does not
re-export, so no other file needs an import added. Fix, one batch, as
S17-10's was: in dependency order, remove each import alone from a
scratch copy compiled against the built tree, rebuild each file with
dune, and drop the ones it compiles without (`WildBinProducts`'s
`WildProd` test ended with status 129 and needs a rerun).
