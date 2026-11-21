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

(none)

## Known defects, in the order the process takes them

IDs are stable ([reviewing.md](process/reviewing.md)).

**S4-27: an import `Reals/Pow` does not use.**
- `Reals/Pow` imports `Reals/Order` and uses no name of it; a scratch
  copy without it compiles.
- Most of the library imports `Reals/Pow` (`scripts/importers.py`
  counts them), so the edit rebuilds it for no change of statement.
- *Fix:* Waits: `Reals/Pow`. Drop `Order` from its `From Quince.Reals
  Require Import` line in the next batch that edits the file, and
  build the library.

**S5-33: `n + 1 = S n` stated twice.**
- `Analysis/Sequences.nat_add_1` and `Algebra/CauchyTuples.nat_add_one_r`
  both state `(n + 1)%nat = S n`, by the kernel's `nat_add_succ_r` and
  `nat_add_zero_r`. `Algebra/` may not import `Analysis/`, so the one
  statement has to go below both.
- Most of the library imports `Analysis/Sequences`
  (`scripts/importers.py` counts them); the move rebuilds it for no
  change of statement.
- *Fix:* Waits: `Analysis/Sequences`. In the next batch that edits it,
  move the lemma, named `nat_add_one_r`, to `Hierarchy/Fin` (loaded by
  both files), delete both copies, rename the uses of `nat_add_1` in
  `Analysis/Sequences`, `MDP/Mdp` and `MDP/ChainPoisson` and of the
  Algebra copy in `Algebra/CauchyTuples` and `Algebra/Cauchy`, and build
  the library.

**S17-15: three facts of the face `z = r` stated in two files each.**
- `TypeTheory/UnivCompType` proves again, under other names, three
  lemmas on `cap_sieve` and `dim_inst`: `end_wk_path` is
  `KanCapRead.cap_read_map`, `end_holds` is `KanCapRead.cap_read_holds`,
  and `end_cap_holds` is `GlueIcomProblem.eq_face_holds`. Neither of
  `UnivCompType` and `KanCapRead` loads the other, and `GlueIcomProblem`
  and `UnivCompType` share only files below `cap_sieve`'s.
- Fixing it leaves one lemma per statement in the file that defines
  `cap_sieve`. `UnivCompType` has 17 importers; `cap_read_map` and
  `cap_read_holds` are used in five and four files.
- *Fix:* move `cap_read_map`, `cap_read_holds` and `eq_face_holds` into
  `TypeTheory/KanStructure` after `cap_sieve_pull`, keeping their names
  and statements (`cap_read_holds` may be proved as `eq_face_holds` at
  `r' = r`, since `KanCoe.cap_inst_holds` is above `KanStructure`);
  delete them from `KanCapRead` and `GlueIcomProblem` (with its
  `Arguments eq_face_holds` line), delete `end_wk_path`, `end_holds`
  and `end_cap_holds` from `UnivCompType` and rename their uses there.
  `KanStructure` has 129 importers, so build the library.

**S17-16: `ext_along e · ext_along e⁻¹ = id` stated twice.**
- `TypeTheory/CwFGluePiCond.ext_along_pV` and
  `TypeTheory/CwFPiMapsWk.ext_along_sect` have the same statement and
  proof, about `CwFPiMaps.ext_along`; neither file loads the other.
- Fixing it states the fact once, beside the definition; each copy has
  one use in its own file.
- *Fix:* put `ext_along_pV` in `TypeTheory/CwFPiMaps` after
  `ext_along_q` (in its section; it does not use `P`, so its arguments
  stay `M` and `e`), delete both copies, and rename the use of
  `ext_along_sect` in `CwFPiMapsWk`. `CwFPiMaps` has 21 importers.

**S17-17: transport in a family over a set stated twice.**
- `TypeTheory/Reducibility.transport_el_loop` and `transport_el_path`
  state `PresheafPiData.transport_El_loop` and `transport_El_any`, for
  `U : HSet` and `El : U -> HSet`; neither file loads the other. Each is
  `transport2 El (path_ishprop l l') w` of the kernel.
- `Reducibility` has three importers; its copies are used in
  `Reducibility`, `ReducibilityCwF`, `ReducibilityPi` and
  `ReducibilityLam`. `PresheafPiData` has 124 importers and keeps its
  lemmas.
- *Fix:* delete the two lemmas from `Reducibility` and write their uses
  as `transport2 El (path_ishprop _ _) _` (the loop at `idpath`), in
  those four files; no import changes.

**S17-18: `subst (lam_app s t) σ` stated in two sections.**
- `Complexity/ScottEncoding.subst_lam_app` and
  `TypeTheory/LambdaBetaEta.subst_lam_app_tm` state the same equation
  for the λ-signature of `TypeTheory/Binding`; `Complexity/` may import
  `TypeTheory/`, not the reverse.
- `subst_lam_app` is used on about twenty lines of `Complexity/`
  (`ScottEncoding`, `NPHardness`, `LComputable`, `ComplexityClasses`),
  the other twice in `LambdaBetaEta`.
- *Fix:* move `subst_lam_app` into `TypeTheory/Substitution`, the first
  file with both `subst` and `lam_app`, under `Funext` as now; delete
  both copies and rename the two uses in `LambdaBetaEta`. Three files
  change, and `Substitution` has 350 importers, so build the library.
