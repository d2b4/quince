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
checkout at `/home/dan/.cache/quince-daily/sources/unimath`). The
`OrderTheory/Posets` directory: partial orders, monotone and strict maps,
lifting and quotients, in the vocabulary the DCPO files already use.
Chosen over the Combinatorics modules because those depend on
StandardFiniteSets, whose Coq-HoTT counterpart ([Fin]) differs in shape,
and over IdealCompletion, which needs propositional resizing.
`Posets/Subposets.v` (53) is left out: its one theorem is aborted upstream.

| Upstream module (lines) | Quince file | Why |
| --- | --- | --- |
| `OrderTheory/Posets/Basics.v` (203) | `theories/OrderTheory/PartialOrder.v` | The partial-order record, accessors, and the unit, product, dependent-product, equalizer, Boolean and discrete orders. |
| `OrderTheory/Posets/MonotoneFunctions.v` (355), sections 1-3 | `theories/OrderTheory/MonotoneMaps.v` | Monotone maps between partial orders, their set, equality of orders through monotone identities, the standard examples. |
| `OrderTheory/Posets/MonotoneFunctions.v` (355), section 4 | `theories/OrderTheory/MonotoneMapOrder.v` | The partial order of monotone maps with evaluation and currying. Split for the 250-line budget. |
| `OrderTheory/Posets/PointedPosets.v` (529), sections 1-5 | `theories/OrderTheory/PointedPartialOrder.v` | Bottom elements, pointed partial orders, strict monotone maps, equality of pointed orders, examples. |
| `OrderTheory/Posets/PointedPosets.v` (529), sections 6-8 | `theories/OrderTheory/PointedPartialOrderMaps.v` | Equalizers, dependent products and function spaces of pointed partial orders. Split for the 250-line budget. |
| `OrderTheory/Posets/LiftPoset.v` (169) | `theories/OrderTheory/LiftPartialOrder.v` | Adding a bottom to a partial order; the comonad structure on pointed orders. |
| `OrderTheory/Posets/QuotientPoset.v` (534), sections 1, 2 and 4 | `theories/OrderTheory/QuotientPartialOrder.v` | Collapsing a downward closed set to a point, through Coq-HoTT's set quotient; the general quotient by an equivalent relation proved once, the canonical one derived. |
| `OrderTheory/Posets/QuotientPoset.v` (534), section 3 | `theories/OrderTheory/SmashLowerSet.v` | The lower set of the smash product of pointed partial orders. Small, kept apart so the quotient file fits the budget. |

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
