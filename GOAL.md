# Goal

The standing `/goal` for this repository, kept in the tree so any
contributor or agent can start a session on it. Run the session from
the repository root, replace `N` with a turn budget, and paste the block
under "Standing goal" after `/goal`. The sections below it are working
state the goal maintains: the batch in progress and the log of batches
landed. Edit them only through a cycle of the goal.

## Standing goal

```
In this repository, repeatedly plan and complete porting batches until no further batch can be started. One cycle is: (1) Plan. Following docs/process/selecting-sources.md and docs/process/backlog.md, choose a batch of 5 to 10 upstream files from one source already in docs/sources/ledger.md at its pinned commit, or from a new source after it passes the license gate in docs/standards/licensing.md and its license and commit are recorded there, preferring what the selection doc ranks highest that is not blocked. Read upstream from a read-only checkout outside the repository. Write the plan into GOAL.md under "Current batch" before porting: source, commit, the chosen files with upstream line counts, the file under theories/ each becomes, and one line on why. (2) Port. Port every file in the plan per docs/process/porting-workflow.md: header naming the upstream module and author and carrying the License line, _CoqProject line, ledger row with upstream line count, ported line count, and port kind. All but at most one file per batch have no Admitted; a stuck file keeps the TODO: stuck marker and a backlog line naming what was tried. Remove any backlog line the batch resolves. (3) Land. make clean && make verify exits 0; commit the batch on main with the plan in the commit message; push; move the plan from "Current batch" to one line in "Batch log". Then start the next cycle. Stopping is allowed only when the working tree is clean, main is pushed, and either (a) planning finds no batch that can be started, in which case the reason is recorded as a dated line in docs/process/backlog.md, or (b) N turns have elapsed, in which case any partial batch is committed with stuck markers and its state left in "Current batch".
```

## Current batch

Source: UniMath, commit `5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94` (read-only
checkout at `/home/dan/.cache/quince-daily/sources/unimath`). The sharp and
maximal elements cluster, which the bases batch just unblocked and which
completes the DCPO Elements directory and the BinaryProducts module, plus
the coproduct examples and Pataraia's theorem, which need nothing new.

| Upstream module (lines) | Quince file | Why |
| --- | --- | --- |
| `OrderTheory/DCPOs/Elements/Sharp.v` (227) | `theories/OrderTheory/SharpElements.v` | Sharp elements, their characterisation in a continuous DCPO, tightness and cotransitivity of the apartness on them. |
| `OrderTheory/DCPOs/Elements/Maximal.v` (467), sections 2-4 | `theories/OrderTheory/HausdorffSeparated.v` | Hausdorff separated elements, their properties, and the basis characterisation. Split for the 250-line budget. |
| `OrderTheory/DCPOs/Elements/Maximal.v` (467), sections 1 and 5-10 | `theories/OrderTheory/MaximalElements.v` | Maximal and strongly maximal elements; strongly maximal elements are sharp, maximal in a continuous DCPO, and apart exactly when separated. |
| `OrderTheory/DCPOs/Examples/BinaryProducts.v` (939), section 9 | `theories/OrderTheory/ProductScottOpen.v` | Sections and products of Scott opens in a binary product. |
| `OrderTheory/DCPOs/Examples/BinaryProducts.v` (939), section 10 | `theories/OrderTheory/ProductMaximal.v` | Strongly maximal elements of a product of continuous DCPOs are the pairs of strongly maximal elements. Completes the module. |
| `OrderTheory/Posets/PosetSum.v` (225) | `theories/OrderTheory/SumPreorder.v` | Binary and set-indexed coproducts of preorders, monotone inclusions and copairing; the order half of the two sum modules. |
| `OrderTheory/DCPOs/Examples/BinarySums.v` (755), section 1 | `theories/OrderTheory/BinarySumDirected.v` | Directed sets in a coproduct lie in one summand, with the supremum in that summand. Reproved through [is_inl]/[is_inr] in place of upstream's rewriting. |
| `OrderTheory/DCPOs/Examples/BinarySums.v` (755), sections 2-4 | `theories/OrderTheory/BinarySumDCPO.v` | The coproduct DCPO, Scott-continuous inclusions and copairing. Split for the 250-line budget. |
| `OrderTheory/DCPOs/Examples/Sums.v` (442) | `theories/OrderTheory/SumDCPO.v` | Set-indexed coproducts of DCPOs, inclusions and copairing. |
| `OrderTheory/DCPOs/FixpointTheorems/Pataraia.v` (295) | `theories/OrderTheory/Pataraia.v` | Progressive maps, the largest progressive map, the DCPO of post-fixpoints, and Pataraia's fixpoint theorem for monotone maps. |

## Batch log

One line per landed batch: date, source, files, commit.

- 2026-10-16: bring-up. All 41 initial files verified under the pinned
  toolchain, docs linked, pushed. Commit `ff402c3`.
- 2026-10-16: UniMath, 7 files (BoundedLattice, HPropLattice,
  Complement, DistributiveLattice, BooleanAlgebra, WayBelow,
  BoundedSearch), no stuck proofs. Commit `b62c0d3`.
- 2026-10-16: UniMath, 8 files (ScottContinuous, ScottContinuousMaps,
  UnitDCPO, HPropDCPO, SubDCPO, FixpointDCPO, LeastFixpoint, Heyting),
  no stuck proofs. Commit `b35f37c`.
- 2026-10-16: UniMath, 8 files (ProductDCPO, DiscreteDCPO, EqualizerDCPO,
  DepProductDCPO, Fubini, CoordinateContinuity, ScottTopology,
  ScottOpenSets), no stuck proofs. Commit `aca0616`.
- 2026-10-16: UniMath, 5 files (ExponentialDCPO, IntrinsicApartness,
  LeastFixpointMap, Combinatorics/Maybe, Combinatorics/DecSet), no stuck
  proofs. Commit `ba35dc1`.
- 2026-10-16: UniMath, 7 new files (ContinuousDCPO,
  ContinuousInterpolation, DCPOBasis, DCPOBasisMaps, AlgebraicDCPO,
  CompactBasis, ProductDCPOBasis) and basis or continuity sections
  added to ScottTopology, IntrinsicApartness, UnitDCPO, DiscreteDCPO,
  no stuck proofs. Commit `800111a`.
