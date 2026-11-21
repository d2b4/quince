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
hierarchy, with `ExcludedMiddle` bound where they need it
([proofs.md](standards/proofs.md), "What a theorem may assume").

The cuts' ring and order instances take `Univalence`, so most results
over the reals take it, and with it `Funext`, which it gives. A row
over the reals names only the other classes its files bind, such as
`ExcludedMiddle` or `HasTrChoice 0 nat`.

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

**The source ledger generated from the headers** (owner, 2026-11-19;
the owner's answer of 2026-11-20, evening: option (b), notes dropped).

*What is left.* Every header has its `Provenance:` line and
`scripts/ledger.py` generates the ledger's tables. The one-off
`scripts/provenance_migrate.py` is deleted by the change's last batch
([entry/mechanical-change.md](process/entry/mechanical-change.md), "The
rule"), which also fixes any header a reader finds the migration got
wrong, and rewrites the live pointers to the dropped notes ("ledger
note 144"), in the backlog's lines, section 19's map rows and the hints
(`grep -rn 'ledger note' docs/process/backlog.md docs/concept-map
docs/hints`), to name the file's header instead. The citation sweep's
records keep theirs, as records of what was read.

**One definition of a chart** (owner, 2026-11-20, evening: option
(b)).

*Goal.* Section 24's `Chart.IsChart` becomes a definition for section
23's `Differential/ModelChart.IsModelChart` at `fvec n` (its case
`E = fvec n` now, by `ischart_modelchart` and `modelchart_ischart`), and
the uses of its fields are renamed in the 67 files that import `Chart`
or `Atlas`. A mechanical change that alters only source text, by
[entry/mechanical-change.md](process/entry/mechanical-change.md), with
that file count as the owner's go-ahead. Restating `IsSmoothAtlas` as
the Banach atlas (the question's option (c)) is not asked.

## Known defects, in the order the process takes them

IDs are stable ([reviewing.md](process/reviewing.md)).

**S4-27: an import `Reals/Pow` does not use.**
- `Reals/Pow` imports `Reals/Order` and uses no name of it; a scratch
  copy without it compiles.
- 1,261 files import `Reals/Pow`, so the edit rebuilds them all for no
  change of statement.
- *Fix:* Waits: `Reals/Pow`. Drop `Order` from its `From Quince.Reals
  Require Import` line in the next batch that edits the file, and
  build the library.

**S5-33: `n + 1 = S n` stated twice.**
- `Analysis/Sequences.nat_add_1` and `Algebra/CauchyTuples.nat_add_one_r`
  both state `(n + 1)%nat = S n`, by the kernel's `nat_add_succ_r` and
  `nat_add_zero_r`. `Algebra/` may not import `Analysis/`, so the one
  statement has to go below both.
- 1,345 files import `Analysis/Sequences`; the move rebuilds them all
  for no change of statement.
- *Fix:* Waits: `Analysis/Sequences`. In the next batch that edits it,
  move the lemma, named `nat_add_one_r`, to `Hierarchy/Fin` (loaded by
  both files), delete both copies, rename the uses of `nat_add_1` in
  `Analysis/Sequences`, `MDP/Mdp` and `MDP/ChainPoisson` and of the
  Algebra copy in `Algebra/CauchyTuples` and `Algebra/Cauchy`, and build
  the library.

**S24-10: `Reals/Dist.Rdist_lt_of_bounds` proved again.**
- `Differential/IntegralCurveExists.dist_lt_of_bounds` states
  `s - h < w → w < s + h → Rdist w s < h`, which is
  `Reals/Dist.Rdist_lt_of_bounds` with its variables renamed.
- Two files import `IntegralCurveExists` (`IntegralCurveGlue`,
  `MaximalFlow`), and nothing outside the file uses the copy.
- *Fix:* delete `dist_lt_of_bounds` and use `Rdist_lt_of_bounds` at its
  two uses, in `integral_curves_agree_near`; the file already imports
  `Reals/Dist`.

**S24-11: `StokesManifold` binds `IsHSet M`, which its half atlas gives.**
- `Differential/StokesManifold`'s section context takes `` `{IsHSet M} ``,
  so `stokes_manifold` and every theorem of the file carry it, beside
  `` `{A : !IsHalfAtlas Uc phi psi Vc} ``. `IntegralCurveExists.ishset_atlas`
  proves a manifold with a smooth atlas a set, using only
  `chart_left`, `atlas_cover` and that `fvec n` is a set; a half atlas
  has the same two fields (`hchart_left`, `hatlas_cover`), so the
  hypothesis is removable.
- Nothing imports `StokesManifold`; `HalfAtlas` has 18 importers, and
  adding a lemma there rebuilds them.
- *Fix:* add `ishset_halfatlas` to `Differential/HalfAtlas`, proved as
  `ishset_atlas` is; drop `` `{IsHSet M} `` from `StokesManifold`'s
  context and supply it inside the section by a local instance that
  takes the half atlas as an instance argument (the local instance
  `ishset_index`, which uses `IsHSet M`, then takes it too).
  `stokes_manifold` loses one hypothesis; `Print Assumptions` stays the
  same.

**S24-12: forty-four imports that nothing in their file uses, in five files.**
- Each name below, removed alone from a scratch copy, compiles against
  the built tree with every declaration's printed statement unchanged,
  also under `Set Printing All`; each file's names removed together do
  too:
  - `Differential/IntegralCurve`: `Universes.TruncType`; `Orders`;
    `Laws`, `Derived`, `Inequalities`; `FiniteSum`, `FiniteSumRing`;
    `DotProduct`; `FunctionLimits`, `PartialIncrement`, `OpenVec`;
    `Tangent`.
  - `Differential/IntegralCurveExists`: `Universes.TruncType`; `Monoid`,
    `Orders`; `Laws`, `Reals/Order`; `EuclideanNorm`; `FunctionLimits`,
    `OpenVec`; `Compact`; `SmoothBump`, `PicardGlobal`.
  - `Differential/ChartField`: `Universes.TruncType`; `Monoid`,
    `Orders`; `Inequalities`; `Linarith`; `OpenVec`, `OpenSubsets`.
  - `Differential/CurveChain`: `Reals/Order`; `Linarith`; `FiniteSum`,
    `FiniteSumRing`; `SmoothOn`.
  - `Differential/LipschitzC1`: `Abs`, `Dist`; `FiniteSum`,
    `FiniteDecidable`; `ModuleHom`; `Hilbert`; `NormedInstances`,
    `BoundedLinear`; `FDeriv`.
- `Operations`, `Tangent` in `ChartField`, and `FinSets` in
  `CurveChain` and `LipschitzC1` compile away but change printed
  statements, so they stay.
- Each file has at most four importers, so the fix rebuilds little.
- *Fix:* drop the names, and add to any importer that relied on one of
  them the import it uses; build the library.
