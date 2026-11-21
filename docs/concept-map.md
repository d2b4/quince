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


**S21-10: a vector sum read at one coordinate stated twice; `dot` over a range sum in an implicit-bias file.**
- `DeepLearning/StageResidual.vec_sum_range_at` and
  `DeepLearning/InContextPrecond.sum_range_at` both state
  `sum_range f N t = sum_range (fun i => f i t) N` for `f : nat -> fvec n`.
- `InContextPrecond` (in-context learning) imports
  `DeepLearning/StageQPoint`, and with it the implicit-bias chain, only
  for `StageQPoint.dot_sum_range`, `dot v (sum_range f n) = sum_range
  (fun l => dot v (f l)) n`, a fact about vectors.
- Built on them: `StageDecomposition` and `StageLogLog` use
  `vec_sum_range_at`; `StageGradSplit` uses `dot_sum_range`.
- *Fix:* a new file `LinearAlgebra/VectorRangeSum` (`DotProduct`,
  `FreeModule` and `RangeSum` are each imported by over 600 files, so
  not there) holding `vec_sum_range_at` and `dot_sum_range`; delete
  the three old declarations, import the new file in `StageResidual`,
  `StageQPoint`, `StageGradSplit`, `StageDecomposition`, `StageLogLog`
  and `InContextPrecond`, rename `sum_range_at` to `vec_sum_range_at`
  there, and drop `InContextPrecond`'s import of `StageQPoint`.

**S21-11: `matrix_apply` linear in the matrix, proved in `DeepLearning/` and again as a special case in `LinearAlgebra/`.**
- `DeepLearning/LinearAttention` proves `matrix_apply_mat_plus`,
  `_scalar`, `_neg`, `_zero`, the outer product `outer` and
  `matrix_apply_outer`, all at the reals, though none is about
  attention.
- `LinearAlgebra/SVDNorm.matrix_apply_sub`, `(M - N) v = M v - N v`,
  is `matrix_apply_mat_plus` and `matrix_apply_mat_neg` together,
  proved again because `LinearAlgebra/` may not import
  `DeepLearning/`.
- Built on them: `InContextGD`, `InContextPrecond`, `TestTimeTraining`;
  `EckartYoung` uses `matrix_apply_sub`.
- *Fix:* a new file `LinearAlgebra/MatrixApplyLinear` (`MatrixRing`
  has over 600 importers), with the six declarations over a
  commutative ring under `Funext`, as `LinearAlgebra/BlockVector`'s
  section states its lemmas, and `matrix_apply_sub` derived there from
  them; delete the copies in `LinearAttention` and `SVDNorm`, and import
  the new file where the build names them.

**S21-12: `DeepLearning/InContextGD` (324 lines) has a part on block matrices that splits by subject.**
- Its part 1, `fin_app_plus`, `fin_app_scalar`, `fin_app_zero`,
  `block` and `block_apply` (about 55 lines), is linear algebra on
  vectors in two blocks, not in-context learning, and is stated at the
  reals.
- Built on it: `InContextPrecond`.
- *Fix:* move part 1 to `LinearAlgebra/BlockVector` (23 importers),
  over its section's commutative ring, adding its import of
  `Algebra/MatrixRing` (`block_apply`'s proof needs only
  `BlockVector.dot_app` and `FinBlocks`); `InContextGD` and
  `InContextPrecond` use it from there.
