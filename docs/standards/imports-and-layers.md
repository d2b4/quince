# Imports and layers

## Import order

1. `From HoTT Require Import ...` lines, most general first
   (`Basics`, `Types`, then `Truncations`, then specific spaces), from
   the kernel directories of [kernel.md](kernel.md) only.
2. `From Quince.<Subject> Require Import ...` lines, in dependency
   order (`Hierarchy` first, the file's own layer last).
3. `Import`, `Open Scope`, `Local Set` lines. A file that uses the
   operation notations writes `Local Open Scope hierarchy_scope.` here.

**One module per import line** (owner, 2026-11-20), for example
`From Quince.Reals Require Import Order.`, and the same for `Import`
and `Export`. A script that edits imports then edits whole lines: three
of the bugs in [builds.md](../process/pitfalls/builds.md) came from
editing lines with several names. `scripts/check_standards.py` fails
on an import command a batch adds that names more than one module;
existing lines pass until a batch rewrites them.

Always `From X Require Import Y`, never a bare `Require Import Y`: the
bare form resolves against the load path and can silently pick a
different library. Use `Require Export` only in a file whose purpose is
to re-export (a facade), and say so in its docstring.

## Import exactly what the file uses

Each import names a module whose declarations, notations, instances or
tactics the file uses, and nothing else (owner, 2026-11-06). An
import a file does not need adds its whole subtree to every file above
it, so that a change low in the graph rebuilds files it cannot affect.
It also hides a real need: a file that relies on a module loaded only
through another file's unneeded import breaks when that import goes.

- A new file starts from the imports it fails without, not from a
  neighbour's list.
- Remove an import only when nothing in the file uses it (owner,
  2026-11-18). A file that still compiles without an import may use it
  through another file's; that import stays. Imports that are used are
  not pruned. `scripts/prune_imports.py` finds such imports in one
  directory, keeping a removal only when every module there prints the
  same; it serves review batches that come across needless imports,
  and is not run across the library (owner, 2026-11-20, night: the
  trial on `Optimization/` was enough).
- An unused import in an existing file that many files import is not
  removed in a batch of its own
  ([reviewing.md](../process/reviewing.md), "Cosmetic findings").
- A `Require Export` line in a facade is not judged this way: it serves
  the files that import the facade, so those decide whether it stays.
- After removing an import, build the whole library, not only the edited
  file. Where a file further up breaks, add the import to that file.

## No Stdlib

The library is compiled with `-noinit`, so Rocq's `Init` prelude is not
loaded and Stdlib's notions of `eq`, `nat`, and `list` conflict with
Coq-HoTT's. No file imports from Rocq's standard library (`Stdlib`,
`Coq` or `Corelib`), in the `From ... Require` form or the qualified
`Require Import Stdlib.X` form, on one line or several, and the script
rejects every such import. `theories/dune` does not put `Stdlib` on the
load path either, so such an import also fails to build (2026-11-20). Ring and field identities are proved as paths by `cring_paths`
and `cfield_paths` (`Hierarchy/CRingTactic`, `Hierarchy/CFieldTactic`).

## Layer order

Lower layers never import higher ones. The script enforces every row,
`StatsBook/`'s too: no reason for leaving it out was ever recorded
(owner, 2026-11-20).

| Layer (directory) | May import from |
| --- | --- |
| `Hierarchy/` | HoTT, `Hierarchy/` (its own files, as every layer imports its own) |
| `Reals/` | HoTT, `Hierarchy/`, `Combinatorics/`, `Numbers/`, `Reals/` |
| `Combinatorics/` | HoTT, `Hierarchy/`, `Combinatorics/` |
| `Numbers/` | HoTT, `Hierarchy/`, `Combinatorics/`, `Numbers/` |
| `OrderTheory/` | HoTT, `Hierarchy/`, `OrderTheory/` |
| `Analysis/` | HoTT, `Hierarchy/`, `Combinatorics/`, `Reals/`, `Algebra/`, `LinearAlgebra/`, `Analysis/` |
| `StatsBook/` | HoTT, `Hierarchy/`, `Reals/`, `Combinatorics/`, `Analysis/`, `StatsBook/` |
| `Categories/` | HoTT, `Hierarchy/`, `Combinatorics/`, `Categories/` |
| `Algebra/` | HoTT, `Hierarchy/`, `Combinatorics/`, `Numbers/`, `OrderTheory/`, `Categories/`, `Algebra/` |
| `NumberTheory/` | HoTT, `Hierarchy/`, `Combinatorics/`, `Numbers/`, `Algebra/`, `NumberTheory/` |
| `LinearAlgebra/` | HoTT, `Hierarchy/`, `Combinatorics/`, `Reals/`, `Algebra/`, `LinearAlgebra/` |
| `Topology/` | HoTT, `Hierarchy/`, `Combinatorics/`, `Reals/`, `Analysis/`, `Algebra/`, `LinearAlgebra/`, `Categories/`, `Topology/` |
| `Measure/` | HoTT, `Hierarchy/`, `Combinatorics/`, `Reals/`, `Analysis/`, `Algebra/`, `LinearAlgebra/`, `Topology/`, `Measure/` |
| `Probability/` | HoTT, `Hierarchy/`, `Combinatorics/`, `Reals/`, `Analysis/`, `Topology/`, `Measure/`, `Probability/` |
| `Statistics/` | HoTT, `Hierarchy/`, `Combinatorics/`, `Reals/`, `Analysis/`, `Algebra/`, `LinearAlgebra/`, `Topology/`, `Measure/`, `Probability/`, `Optimization/`, `Complex/`, `Fourier/`, `Statistics/` |
| `Optimization/` | HoTT, `Hierarchy/`, `Reals/`, `Analysis/`, `Algebra/`, `LinearAlgebra/`, `Topology/`, `Measure/`, `Probability/`, `Optimization/` |
| `MDP/` | HoTT, `Hierarchy/`, `Combinatorics/`, `Reals/`, `Analysis/`, `LinearAlgebra/`, `Topology/`, `Measure/`, `Probability/`, `Optimization/`, `MDP/` |
| `Learning/` | HoTT, `Hierarchy/`, `Combinatorics/`, `Reals/`, `Analysis/`, `Algebra/`, `LinearAlgebra/`, `Topology/`, `Measure/`, `Probability/`, `Optimization/`, `Learning/` |
| `Tensor/` | HoTT, `Hierarchy/`, `Combinatorics/`, `Reals/`, `Analysis/`, `Algebra/`, `LinearAlgebra/`, `Tensor/` |
| `DeepLearning/` | HoTT, `Hierarchy/`, `Combinatorics/`, `Reals/`, `Analysis/`, `Algebra/`, `LinearAlgebra/`, `Topology/`, `Measure/`, `Probability/`, `Optimization/`, `Learning/`, `Tensor/`, `DeepLearning/` |
| `TypeTheory/` | HoTT, `Hierarchy/`, `Combinatorics/`, `OrderTheory/`, `Categories/`, `TypeTheory/` |
| `Complex/` | HoTT, `Hierarchy/`, `Combinatorics/`, `Reals/`, `Analysis/`, `Algebra/`, `LinearAlgebra/`, `Topology/`, `Complex/` |
| `Functional/` | HoTT, `Hierarchy/`, `Combinatorics/`, `Reals/`, `Analysis/`, `Algebra/`, `LinearAlgebra/`, `Topology/`, `Measure/`, `Probability/`, `Tensor/`, `Complex/`, `Functional/` |
| `Differential/` | HoTT, `Hierarchy/`, `Combinatorics/`, `Reals/`, `Analysis/`, `Algebra/`, `LinearAlgebra/`, `Categories/`, `Topology/`, `Measure/`, `Tensor/`, `Functional/`, `Differential/` |
| `Fourier/` | HoTT, `Hierarchy/`, `Combinatorics/`, `Reals/`, `Analysis/`, `Algebra/`, `LinearAlgebra/`, `Topology/`, `Measure/`, `Probability/`, `Complex/`, `Functional/`, `Fourier/` |
| `PDE/` | HoTT, `Hierarchy/`, `Combinatorics/`, `Reals/`, `Analysis/`, `Algebra/`, `LinearAlgebra/`, `Topology/`, `Measure/`, `Probability/`, `Complex/`, `Functional/`, `Differential/`, `Fourier/`, `PDE/` |
| `Synthetic/` | HoTT, `Hierarchy/`, `Combinatorics/`, `Numbers/`, `Algebra/`, `Categories/`, `Synthetic/` |
| `SyntheticHomotopy/` | HoTT, `Hierarchy/`, `Combinatorics/`, `Numbers/`, `Algebra/`, `Categories/`, `SyntheticHomotopy/` |
| `AnalyticCombinatorics/` | HoTT, `Hierarchy/`, `Combinatorics/`, `Numbers/`, `Algebra/`, `NumberTheory/`, `Reals/`, `Analysis/`, `LinearAlgebra/`, `Topology/`, `Measure/`, `Probability/`, `Complex/`, `Statistics/`, `AnalyticCombinatorics/` |
| `Complexity/` | HoTT, `Hierarchy/`, `Combinatorics/`, `Numbers/`, `Reals/`, `Analysis/`, `Algebra/`, `Topology/`, `Categories/`, `TypeTheory/`, `Complexity/` |
| `Logic/` | HoTT, `Hierarchy/`, `Combinatorics/`, `OrderTheory/`, `Categories/`, `TypeTheory/`, `Logic/` |
| `Experiments/` | anything; nothing imports `Experiments/` |

**`Numbers/Linarith` from the analysis layers.** `Analysis/`, and every
layer that may import `Analysis/`, may also import `Numbers/Linarith`
and no other file of `Numbers/`, so that the tactic `linarith` proves
the linear inequalities over `R`. `Linarith` depends only on
`Hierarchy/`, the kernel and the `Numbers/` files of the rationals and
the tactic, so this makes no cycle. A file that calls it also imports
`Hierarchy/OrderedRing`, whose instances give `R` its ordered field.

**`StatsBook/` imports neither `Measure/` nor `Probability/`** (owner,
2026-11-19): a StatProofBook row that needs them is proved in
`Probability/` ([selecting-sources.md](../process/selecting-sources.md)).

**`Synthetic/` imports neither `Reals/` nor `Analysis/`,** so no file
there can reach the classical reals; it imports `Numbers/` whole, for
the constructed reals.

**Characteristic functions live in `Statistics/`,** not `Probability/`,
because `Fourier/` imports `Probability/`.

**Changing the table.** Add a row when adding a directory. A new edge
is allowed when the lower layer does not import the higher one, even
through other layers; the commit message that adds it says which
definitions the edge is for. A dependency that would create a cycle
means the shared part belongs in a lower layer, not that the table
needs an exception. `git log -S'<the row>' --
docs/standards/imports-and-layers.md` finds the commit that added an
edge, with its reason.

## Why

`-noinit` makes a wrong import an error at a distance: the file that
imports Stdlib's `List` compiles, and the file three layers up that
mixes HoTT and Stdlib `list` fails with a confusing unification error.
Checking imports at the source is cheaper than debugging the consumer.
