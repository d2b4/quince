# Goal

The standing `/goal` for this repository, kept in the tree so any
contributor or agent can start a session on it. Run the session from
the repository root, replace `N` with a turn budget, and paste the block
under "Standing goal" after `/goal`. The sections below it are working
state the goal maintains: the batch in progress and the log of batches
landed. Edit them only through a cycle of the goal.

## Standing goal

```
In this repository, repeatedly fill gaps in docs/concept-map.md until no gap can be started. One cycle is: (1) Plan. Following docs/process/selecting-sources.md, take the highest unblocked item: a coherence defect listed in the map, then a foundation gap that blocks several nodes, then the next absent node in map order whose prerequisites are present. Read its sources from read-only checkouts outside the repository; a new source first passes the license gate in docs/standards/licensing.md and has its license and commit recorded in docs/sources/ledger.md. Write the plan into GOAL.md under "Current batch" before building: the node, its current state, the files under theories/ it becomes, the sources with their pinned commits, and one line on why. (2) Build. Define onto the existing hierarchy per docs/standards/hierarchy.md, never naming a declaration above the kernel line in docs/standards/kernel.md, following docs/process/porting-workflow.md: header with source and License line, _CoqProject line, ledger row with upstream line count, Quince line count, and port kind, and a computing Example for each new definition. At most one file per batch has Admitted; it keeps the TODO: stuck marker and a backlog line naming what was tried. Remove any backlog line the batch resolves. (3) Land. make clean && make verify exits 0; update the node's state in docs/concept-map.md; commit the batch on main with the plan in the commit message; push; move the plan from "Current batch" to one line in "Batch log". Then start the next cycle. Stopping is allowed only when the working tree is clean, main is pushed, and either (a) planning finds no gap that can be started, in which case the reason is recorded as a dated line in docs/process/backlog.md, or (b) N turns have elapsed, in which case any partial batch is committed with stuck markers and its state left in "Current batch".
```

## Current batch

- Node: known defect 2 in `docs/concept-map.md` (section 3,
  `theories/OrderTheory/`): sigma-type packaging exposed to consumers.
- Current state: `directed_set` (DirectedSets.v) and `Lub` (DCPOs.v)
  are sigma types with accessor definitions; the monotone-map DCPO
  (DepProductDCPO.v, section 5) has a sigma carrier that Pataraia.v
  projects with `.1`/`.2` and builds as pairs; `progressive_map`
  (Pataraia.v) and `DownwardClosedSubtype` (Preorders.v) are sigma
  types.
- Files: DirectedSets.v (`Record DirectedSet`), DCPOs.v (`Record Lub`),
  Preorders.v (`Record DownwardClosedSubtype`), SubDCPO.v (new section:
  the DCPO structure transported along an equivalence of carriers,
  `equiv_dcpo`), DepProductDCPO.v (`Record MonotoneMapDCPO` with
  `mm_fun`, `mm_monotone`; `monotone_map_dcpo` built on it through
  `equiv_dcpo`), Pataraia.v (`Record ProgressiveMap`); the mechanical
  rename `directed_set` to `DirectedSet` in the OrderTheory files that
  use it, and `Build_Lub` at the four sites that build a lub as a pair
  (HPropDCPO, BinarySumDirected, SubDCPO, SumDCPO).
- Sources: none new. The files keep their UniMath rows (commit
  `5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94`); the Quince line counts
  and port-kind notes of the changed rows are updated.
- Why: `docs/standards/hierarchy.md`, "Sigma types are not packaging".
  Defects 1 and 3 are blocked on the absent section-1 operation
  classes, so this is the highest unblocked item in the selection order.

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
- 2026-10-16: UniMath, 10 files (SharpElements, HausdorffSeparated,
  MaximalElements, ProductScottOpen, ProductMaximal, SumPreorder,
  BinarySumDirected, BinarySumDCPO, SumDCPO, Pataraia), no stuck
  proofs. Commit `e507bfd`.
- 2026-10-16: UniMath, 8 files (PartialOrder, MonotoneMaps,
  MonotoneMapOrder, PointedPartialOrder, PointedPartialOrderMaps,
  LiftPartialOrder, QuotientPartialOrder, SmashLowerSet), no stuck
  proofs. Commit `b6373e6`.
