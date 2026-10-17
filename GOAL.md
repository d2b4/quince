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

- Node: section 2, "Rationals (b): Q as a quotient of pairs of
  integers; ring and decidable field"; absent, the next node in map
  order, prerequisites (`Numbers/Int`, `IntRing`, the kernel's
  `Colimits.Quotient`) present.
- State: absent. `Reals/Construction/Rationals` builds Q on Coq-HoTT's
  `FracField` above the kernel line; it is replaced by (c), not
  repaired.
- Files: `theories/Numbers/Rationals.v` (fractions with positive
  denominators, their equivalence as an `IsEquivRel`, `Q` as the
  kernel's set quotient, addition, multiplication and negation by
  `Quotient_rec2`), `theories/Numbers/RationalsRing.v` (the ring laws
  by quotient induction and `int_ring`, the commutative ring
  `iscommutativering_Q`; split from Rationals.v at the file-size
  limit) and `theories/Numbers/RationalsField.v` (decidable paths by
  a Boolean test descended to the quotient, the inverse by sign
  cases, the decidable field `isdecfield_Q` with no axiom; a field and
  an integral domain under Funext). The cancellation lemma it needs is
  `intdom_mult_cancel_l` in `Hierarchy/Ring.v`, the lowest layer that
  states it.
- Sources: Coq-HoTT `Classes.implementations.field_of_fractions` at
  the pinned commit `fd312335d7949eb2b29aa33ad8552d5f49018a32` (gated
  2026-10-17), for the construction and statement list; the
  quotient-respect proofs are by `int_ring`.
- Why: no coherence defect is unblocked until (c); the foundation gaps
  are blocked; this is the map's next absent node.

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
- 2026-10-17: section 1 node 2, order predicates and apartness, 2 new
  files (Hierarchy/Orders, Apartness), the lattice order an
  `IsPartialOrder`, EquivRelClosure off `HoTT.Classes`; no stuck
  proofs. New defect: `OrderTheory/PartialOrder` restates the laws.
  Commit `20c8e5b`.
- 2026-10-17: section 3 defect, the `PartialOrder` record refounded
  on `IsPartialOrder` (OrderTheory/PartialOrder, `make_partial_order`;
  `ispartialorder_of_laws` in Hierarchy/Orders; five consumers
  touched); no stuck proofs. New defect: the `DCPO` record restates
  the laws. Commit `8ca71ca`.
- 2026-10-17: section 3 defect, the `DCPO` record refounded on
  `IsPartialOrder` (OrderTheory/DCPOs, `make_dcpo`, `dcpo_rel`
  typeclass-opaque; ten constructor sites in nine files renamed); no
  stuck proofs. Commit `9e00549`.
- 2026-10-17: section 1 node 4, algebra predicates, 3 new files
  (Hierarchy/Monoid, Ring, Field): semigroup through decidable field
  as propositions, the two-element ring and field as examples; no
  stuck proofs. Commit `beaeb46`.
- 2026-10-17: section 1 node 5, ordered algebra, 1 new file
  (Hierarchy/OrderedRing) and Reals/Axioms refounded on one structure
  axiom `IsArchimedeanField R` (nine axioms, from twenty-seven); the
  Stdlib-named laws projected; no stuck proofs. Commit `41c8924`,
  with `91cd615` bringing Axioms.v under the line limit.
- 2026-10-17: section 1 node 6, structure records, 2 new files
  (Hierarchy/OrderStructures, AlgebraStructures), twenty-nine records
  with Bool and Unit examples; no stuck proofs. Commit `5d08099`.
- 2026-10-17: section 2 node 1, the naturals on the hierarchy, 1 new
  file (Numbers/Nat) and the `Numbers/` layer; semiring, orders,
  apartness, initiality of `of_nat`, distance; no stuck proofs.
  Commit `a79d544`.
- 2026-10-17: section 2 node 2, the integers on the hierarchy, 2 new
  files (Numbers/Int, IntOrder): commutative ring, integral domain,
  strictly ordered ring with trichotomy; no stuck proofs. Commit
  `4a991a4`.
- 2026-10-17: section 2 rationals (a), 1 new file (Numbers/IntRing):
  Stdlib `ring` for `Int` through a decidable Prop equality, and
  `Reals/Ring` freed of its `Req_paths` axiom the same way; no stuck
  proofs. Commit `a8f022a`.
