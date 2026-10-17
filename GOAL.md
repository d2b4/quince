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
checkout at `/home/dan/.cache/quince-daily/sources/unimath`). The basis and
continuity cluster, which the backlog ranks highest among UniMath
candidates because it unblocks the basis sections of several already
ported modules.

| Upstream module (lines) | Quince file | Why |
| --- | --- | --- |
| `OrderTheory/DCPOs/Basis/Continuous.v` (541), sections 1-4 and 8 | `theories/OrderTheory/ContinuousDCPO.v` | Continuous DCPOs as structure and property, order and way-below characterisations, structure from property. |
| `OrderTheory/DCPOs/Basis/Continuous.v` (541), sections 5-7 | `theories/OrderTheory/ContinuousInterpolation.v` | Nullary, unary and binary interpolation. Split for the 250-line budget. |
| `OrderTheory/DCPOs/Basis/Basis.v` (620), sections 1-5 | `theories/OrderTheory/DCPOBasis.v` | Bases of a DCPO, bases versus continuity structures, approximation and interpolation via a basis. |
| `OrderTheory/DCPOs/Basis/Basis.v` (620), sections 6-8 | `theories/OrderTheory/DCPOBasisMaps.v` | Scott-continuous maps determined and ordered by their values on a basis; extension of a monotone map on the basis. Split for the 250-line budget. |
| `OrderTheory/DCPOs/Basis/Algebraic.v` (250) | `theories/OrderTheory/AlgebraicDCPO.v` | Compact elements, algebraic DCPOs as structure and property, algebraic implies continuous. |
| `OrderTheory/DCPOs/Basis/CompactBasis.v` (420) | `theories/OrderTheory/CompactBasis.v` | Compact bases, their relation to bases and algebraicity, unique extension of maps from a compact basis. |
| `OrderTheory/DCPOs/Core/ScottTopology.v` (491), section 6 | `theories/OrderTheory/ScottTopology.v` (extended) | Way-below upper sets are Scott open in a continuous DCPO; the section left out when the module was first ported. |
| `OrderTheory/DCPOs/Core/IntrinsicApartness.v` (254), continuous-DCPO parts | `theories/OrderTheory/IntrinsicApartness.v` (extended) | Specialisation coincides with the order, and non-specialisation is witnessed by an approximant, in a continuous DCPO. |
| `OrderTheory/DCPOs/Examples/Unit.v` (149), section 5 | `theories/OrderTheory/UnitDCPO.v` (extended) | Basis and continuity structure of the unit DCPO. |
| `OrderTheory/DCPOs/Examples/Discrete.v` (323), section 4 | `theories/OrderTheory/DiscreteDCPO.v` (extended) | Basis and continuity structure of the discrete DCPO. |
| `OrderTheory/DCPOs/Examples/BinaryProducts.v` (939), section 8 | `theories/OrderTheory/ProductDCPOBasis.v` | Way-below in a product is componentwise; the product of two bases is a basis. Section 9 and 10 wait for the Maximal module. |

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
