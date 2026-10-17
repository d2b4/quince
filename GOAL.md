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

- Node: section 1, "Order predicates: `IsPreOrder`, `IsPartialOrder`,
  `IsTotalOrder`, `IsStrictOrder`, apartness"; the next absent node in
  map order whose prerequisites (the operation classes) are present,
  and the one that frees `Combinatorics/EquivRelClosure` from
  `HoTT.Classes`.
- State: absent. `OrderTheory/Preorders` uses the kernel's `PreOrder`
  over an explicit relation and `OrderTheory/PartialOrder` is a record
  restating the laws; `EquivRelClosure` imports Coq-HoTT's `EquivRel`.
- Files: `theories/Hierarchy/Orders.v` (`IsEquivRel` over an explicit
  relation, `IsPreOrder`, `IsPartialOrder` with set-ness derived,
  `IsTotalOrder` with mere totality, `IsStrictOrder` with asymmetry
  derived; each a proposition) and `theories/Hierarchy/Apartness.v`
  (`IsApart`, `IsTightApart` with set-ness derived, the tight apartness
  of a type with decidable paths). `LatticeOrder.v` gains the
  `IsPartialOrder` instance of the lattice order; `EquivRelClosure.v`
  switches to `IsEquivRel`. The record in `OrderTheory/PartialOrder`
  becomes a listed defect for the next cycle.
- Sources: Coq-HoTT `Classes.interfaces.orders`, `canonical_names`
  (`EquivRel`) and `abstract_algebra` (`IsApart`) at the pinned commit
  `fd312335d7949eb2b29aa33ad8552d5f49018a32` (gated 2026-10-17).
- Why: no defect or foundation gap is unblocked (the kernel line waits
  on this node and on migration step 3; finite sums on Lists; the
  rationals' order on its tooling blocker), so the map's next absent
  node is taken.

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
- 2026-10-16: coherence defect 2 (section 3): directed sets, lubs,
  downward closed subtypes, the monotone-map DCPO carrier and
  progressive maps refounded as records with named projections
  (DirectedSets, DCPOs, Preorders, SubDCPO with `equiv_dcpo`,
  DepProductDCPO, Pataraia; 31 files touched by the rename), no stuck
  proofs. Commit `c1088bb`.
- 2026-10-17: section 1 node "Operation classes and notations" (kernel
  migration step 1). Coq-HoTT `canonical_names` re-proved as
  `Hierarchy/Operations` and `Hierarchy/Notations`; 31 files switched
  off `HoTT.Classes` (27 StatsBook, Reals/Axioms, Ring, Order,
  Experiments/SpecEquiv), 4 remain (Reals/Construction x3,
  EquivRelClosure); kernel-line warning added to the standards script;
  no stuck proofs. Commit `6c55b19`.
- 2026-10-17: coherence defect 1 (section 1): the seven lattice files
  refounded as `IsX` classes over `Meet`, `Join`, `Top`, `Bot` and
  moved to `Hierarchy/` (Lattice, LatticeOrder, BoundedLattice,
  HPropLattice, Complement, DistributiveLattice, BooleanAlgebra,
  Exponential, Heyting), Bool and HProp instances, no stuck proofs.
  Commit `747db3f`.
- 2026-10-17: section 5 transcendental stubs, original, 6 files
  (Reals/Inequalities, Reals/Pow, Analysis/Exp, Ln, Rpower, Sqrt): exp
  and ln stubbed with six axioms, the identities the statistics line
  uses derived, sqrt, pow and Rpower defined; no stuck proofs. Commit
  `179dff1`.
