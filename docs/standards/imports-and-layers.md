# Imports and layers

## Import order

1. `From HoTT Require Import ...` lines, most general first
   (`Basics Types`, then `Truncations`, then specific spaces), from the
   kernel directories of [kernel.md](kernel.md) only.
2. `From Quince.<Subject> Require Import ...` lines, in dependency
   order (`Hierarchy` first, the file's own layer last).
3. Stdlib tactic-support imports, only from the allow-list below.
4. `Import`, `Open Scope`, `Local Set` lines. A file that uses the
   operation notations writes `Local Open Scope hierarchy_scope.` here.

Always `From X Require Import Y`, never a bare `Require Import Y`: the
bare form resolves against the load path and can silently pick a
different library. Use `Require Export` only in a file whose purpose is
to re-export (a facade), and say so in its docstring.

## Import exactly what the file uses

Each import names a module whose declarations, notations, instances or
tactics the file uses, and nothing else (owner decision, 2026-11-06). An
import a file does not need adds its whole subtree to every file above
it, so that a change low in the graph rebuilds files it cannot affect.
It also hides a real need: a file that relies on a module loaded only
through another file's unneeded import breaks when that import goes.

- A new file starts from the imports it fails without, not from a
  neighbour's list.
- When in doubt, remove the import and compile the file, or a scratch
  copy of it against the built tree, which takes seconds. A file that
  still compiles does not need the import.
- A `Require Export` line in a facade is not judged this way: it serves
  the files that import the facade, so those decide whether it stays.
- After removing an import, build the whole library, not only the edited
  file. Where a file further up breaks, add the import to that file.

## Stdlib allow-list

The library is compiled with `-noinit`, so Rocq's `Init` prelude is not
loaded and Stdlib's notions of `eq`, `nat`, and `list` conflict with
Coq-HoTT's. The only Stdlib modules a file may import are the ones the
`ring` and `field` tactics need:

```
Setoid Morphisms Ring_theory Field_theory Ring Field InitialRing
```

The script rejects any other `From Stdlib Require`. To use another
Stdlib module, first add it here with the reason, then to the script.

## Layer order

Lower layers never import higher ones. The script enforces every row
except `StatsBook/`.

| Layer (directory) | May import from |
| --- | --- |
| `Hierarchy/` | HoTT |
| `Reals/` | HoTT, Stdlib allow-list, `Hierarchy/`, `Reals/` |
| `Combinatorics/` | HoTT, `Hierarchy/`, `Combinatorics/` |
| `Numbers/` | HoTT, Stdlib allow-list, `Hierarchy/`, `Combinatorics/`, `Numbers/` |
| `OrderTheory/` | HoTT, `Hierarchy/`, `OrderTheory/` |
| `Analysis/` | HoTT, Stdlib allow-list, `Hierarchy/`, `Combinatorics/`, `Reals/`, `Algebra/`, `LinearAlgebra/`, `Analysis/` |
| `StatsBook/` | HoTT, `Hierarchy/`, `Reals/`, `Combinatorics/`, `Analysis/`, `StatsBook/` |
| `Categories/` | HoTT, `Hierarchy/`, `Combinatorics/`, `Categories/` |
| `Algebra/` | HoTT, `Hierarchy/`, `Combinatorics/`, `Numbers/`, `OrderTheory/`, `Categories/`, `Algebra/` |
| `NumberTheory/` | HoTT, `Hierarchy/`, `Combinatorics/`, `Numbers/`, `Algebra/`, `NumberTheory/` |
| `LinearAlgebra/` | HoTT, Stdlib allow-list, `Hierarchy/`, `Combinatorics/`, `Reals/`, `Algebra/`, `LinearAlgebra/` |
| `Topology/` | HoTT, `Hierarchy/`, `Combinatorics/`, `Reals/`, `Analysis/`, `Algebra/`, `LinearAlgebra/`, `Categories/`, `Topology/` |
| `Measure/` | HoTT, `Hierarchy/`, `Combinatorics/`, `Reals/`, `Analysis/`, `Algebra/`, `LinearAlgebra/`, `Topology/`, `Measure/` |
| `Probability/` | HoTT, Stdlib allow-list, `Hierarchy/`, `Combinatorics/`, `Reals/`, `Analysis/`, `Topology/`, `Measure/`, `Probability/` |
| `Statistics/` | HoTT, Stdlib allow-list, `Hierarchy/`, `Combinatorics/`, `Reals/`, `Analysis/`, `Algebra/`, `LinearAlgebra/`, `Topology/`, `Measure/`, `Probability/`, `Optimization/`, `Complex/`, `Fourier/`, `Statistics/` |
| `Optimization/` | HoTT, Stdlib allow-list, `Hierarchy/`, `Reals/`, `Analysis/`, `Algebra/`, `LinearAlgebra/`, `Topology/`, `Measure/`, `Probability/`, `Optimization/` |
| `MDP/` | HoTT, Stdlib allow-list, `Hierarchy/`, `Combinatorics/`, `Reals/`, `Analysis/`, `LinearAlgebra/`, `Topology/`, `Measure/`, `Probability/`, `Optimization/`, `MDP/` |
| `Learning/` | HoTT, Stdlib allow-list, `Hierarchy/`, `Combinatorics/`, `Reals/`, `Analysis/`, `Algebra/`, `LinearAlgebra/`, `Topology/`, `Measure/`, `Probability/`, `Optimization/`, `Learning/` |
| `Tensor/` | HoTT, Stdlib allow-list, `Hierarchy/`, `Combinatorics/`, `Reals/`, `Analysis/`, `Algebra/`, `LinearAlgebra/`, `Tensor/` |
| `DeepLearning/` | HoTT, Stdlib allow-list, `Hierarchy/`, `Combinatorics/`, `Reals/`, `Analysis/`, `Algebra/`, `LinearAlgebra/`, `Topology/`, `Measure/`, `Probability/`, `Optimization/`, `Learning/`, `Tensor/`, `DeepLearning/` |
| `TypeTheory/` | HoTT, `Hierarchy/`, `Combinatorics/`, `OrderTheory/`, `Categories/`, `TypeTheory/` |
| `Complex/` | HoTT, Stdlib allow-list, `Hierarchy/`, `Combinatorics/`, `Reals/`, `Analysis/`, `Algebra/`, `LinearAlgebra/`, `Topology/`, `Complex/` |
| `Functional/` | HoTT, Stdlib allow-list, `Hierarchy/`, `Combinatorics/`, `Reals/`, `Analysis/`, `Algebra/`, `LinearAlgebra/`, `Topology/`, `Measure/`, `Probability/`, `Tensor/`, `Complex/`, `Functional/` |
| `Differential/` | HoTT, Stdlib allow-list, `Hierarchy/`, `Combinatorics/`, `Reals/`, `Analysis/`, `Algebra/`, `LinearAlgebra/`, `Categories/`, `Topology/`, `Measure/`, `Tensor/`, `Functional/`, `Differential/` |
| `Fourier/` | HoTT, Stdlib allow-list, `Hierarchy/`, `Combinatorics/`, `Reals/`, `Analysis/`, `Algebra/`, `LinearAlgebra/`, `Topology/`, `Measure/`, `Probability/`, `Complex/`, `Functional/`, `Fourier/` |
| `PDE/` | HoTT, Stdlib allow-list, `Hierarchy/`, `Combinatorics/`, `Reals/`, `Analysis/`, `Algebra/`, `LinearAlgebra/`, `Topology/`, `Measure/`, `Probability/`, `Complex/`, `Functional/`, `Differential/`, `Fourier/`, `PDE/` |
| `Synthetic/` | HoTT, `Hierarchy/`, `Combinatorics/`, `Numbers/`, `Algebra/`, `Categories/`, `Synthetic/` |
| `SyntheticHomotopy/` | HoTT, `Hierarchy/`, `Combinatorics/`, `Numbers/`, `Algebra/`, `Categories/`, `SyntheticHomotopy/` |
| `AnalyticCombinatorics/` | HoTT, Stdlib allow-list, `Hierarchy/`, `Combinatorics/`, `Numbers/`, `Algebra/`, `NumberTheory/`, `Reals/`, `Analysis/`, `LinearAlgebra/`, `Topology/`, `Measure/`, `Probability/`, `Complex/`, `Statistics/`, `AnalyticCombinatorics/` |
| `Complexity/` | HoTT, `Hierarchy/`, `Combinatorics/`, `Numbers/`, `Reals/`, `Analysis/`, `Algebra/`, `Topology/`, `Categories/`, `TypeTheory/`, `Complexity/` |
| `Logic/` | HoTT, `Hierarchy/`, `Combinatorics/`, `OrderTheory/`, `Categories/`, `TypeTheory/`, `Logic/` |
| `Experiments/` | anything; nothing imports `Experiments/` |

`Complexity/` (since 2026-10-30) imports the numbers, reals and
analysis for asymptotic bounds, `Topology/` for the `eventually` filter,
`Categories/` for the cost monad, and `TypeTheory/` for the machine
model's syntax with binding. No layer imports `Complexity/`, so the row
makes no cycle.

`Logic/` (since 2026-10-30) imports `TypeTheory/` for the terms of a
first-order signature, which are section 17's syntax with binding, and
the layers `TypeTheory/` may import, for the categorical logic of
section 19. No layer imports `Logic/`, so the row makes no cycle.

`Algebra/` may import `Categories/` (since 2026-10-22) so that the
precategory of a signature's algebras, and later the wild categories
that short exact sequences of abelian groups are built over, are
stated onto section 7's `PreCategory`. `Categories/` imports no
`Algebra/`, so this makes no cycle.

`Statistics/` and `Optimization/` may import `Algebra/` (since
2026-10-18) because the matrices and their transpose that
`LinearAlgebra/` works over are defined there.

`Analysis/` may import `Combinatorics/`, `Algebra/` and
`LinearAlgebra/` (since 2026-10-18) for calculus on `R`ⁿ, whose
vectors, finite sums and linear maps are section 9's `fvec`, section
4's `sum_fin` and section 11's dot product. None of the three imports
`Analysis/`, so this makes no cycle.

`Topology/` may import `Combinatorics/`, `Algebra/` and
`LinearAlgebra/` (since 2026-10-18) for inner product spaces, which
are section 9's modules, for `R`ⁿ as a Hilbert space over section 11's
dot product, and for section 4's finite sums of vectors. None of the
three imports `Topology/`, so this makes no cycle.

`Measure/` may import `Algebra/` (since 2026-10-19) so that the space
`Lᵖ`, which it builds over any measure, is one of section 9's modules
and `L²` one of section 12's Hilbert spaces. `Algebra/` imports no
measure theory, so this makes no cycle.

`Measure/` and `MDP/` may import `LinearAlgebra/` (since 2026-10-20)
because inner product spaces, which `L²` and its users name, are
defined there over any ordered field. Both already depended on
`LinearAlgebra/` through `Topology/`, and `LinearAlgebra/` imports
neither, so this makes no cycle.

`Measure/` may import `Combinatorics/` (since 2026-10-20) so that
`Measure/LpComplete` takes its least witness from Quince's
`Combinatorics/BoundedSearch` rather than Coq-HoTT's `Misc`, a re-prove
directory, which the kernel-line check found once it read dune's
resolved dependencies. `Measure/` already depended on `Combinatorics/`
through `Analysis/`, and `Combinatorics/` imports no measure theory, so
this makes no cycle.

`Probability/` may import `Topology/` (since 2026-10-19) so that the
Stone-Weierstrass theorem, whose first step uses the Weierstrass
approximation theorem proved in `Probability/` through Bernstein
polynomials, can state compactness and continuity on a metric space.
`Probability/` already depended on `Topology/` through `Measure/`, and
`Topology/` imports no probability, so this makes no cycle.

`Optimization/` may import `Measure/` and `Probability/` (since
2026-10-20), and so `Topology/`, which both import, so that stochastic
gradient descent can take expectations of its random iterates over a
probability space. None of the three imports `Optimization/`, so this
makes no cycle.

`MDP/` may import `Optimization/` (since 2026-10-20) so that policy
gradient methods use section 14's convexity and second-derivative
tests and its gradient descent rates. Everything `Optimization/`
imports was already below `MDP/` (`Algebra/` through
`LinearAlgebra/`), and `Optimization/` imports no `MDP/`, so this
makes no cycle.

`TypeTheory/` (since 2026-10-20) imports `Combinatorics/` for the
paths of `GraphPaths`, which are its reduction and conversion, and
`OrderTheory/` for well-founded relations, which are termination. Neither
imports `TypeTheory/`, so this makes no cycle. It imports `Categories/`
(since 2026-10-21) for functor algebras, so that syntax is an initial
algebra; `Categories/` imports only `Hierarchy/` and `Combinatorics/`,
so this makes no cycle either.

`Algebra/` may import `OrderTheory/` (since 2026-11-14) for
well-founded relations, which are the chain conditions on submodules
(`Algebra/ModuleCompositionExists`). `OrderTheory/` imports only HoTT
and `Hierarchy/`, so this makes no cycle.

`Categories/` may import `Combinatorics/` (since 2026-10-21) so that a
diagram's shape is `Combinatorics/Graph`'s `PreGraph`, the graphs that
`GraphPaths` and section 17's reduction use, rather than a second graph
record. `Combinatorics/` imports only `Hierarchy/`, so this makes no
cycle.

Seven layers were added on 2026-10-21 with sections 22 to 30 of the
concept map, each importing only layers below it, so none makes a
cycle. `Complex/` sits above `Topology/` and below `Functional/`, so
that `C` is a normed field. `Functional/` imports `Probability/` for
the Weierstrass approximation theorem, which its continuous functional
calculus uses, and `Tensor/` for multilinear maps. `Fourier/` imports
`Probability/` for the Weierstrass and Stone-Weierstrass rows, which
live there, and the standard normal's expectations (`Probability/NormalTrig`); so characteristic functions are section 22's row, in
`Statistics/`, not `Probability/`. `Statistics/` gains `Topology/` and
`Measure/` (compactness, Radon-Nikodym), `Optimization/` (convex
functions, for large deviations), and `Complex/` and `Fourier/`
(characteristic functions); none of them imports `Statistics/`.
`Synthetic/` imports neither `Reals/` nor `Analysis/`, so no file there
can reach the axiomatic reals; it imports `Numbers/` whole, for
section 2's constructed reals, which section 29's row (0) shows are not
a Kock-Lawvere line.

`DeepLearning/` was added on 2026-11-01 with section 21's first row. It
sits above `Learning/` and `Tensor/`, for networks over section 16's
arrays and section 20's generalisation bounds; neither imports it, so
it makes no cycle.

`AnalyticCombinatorics/` may import `Measure/` and `Statistics/`
(since 2026-11-17, at the owner's request) for section 30's limit
laws: the quasi-powers theorem reaches convergence in distribution by
Lévy's continuity theorem, `Statistics/LevyContinuity`, whose
statements use `Measure/`'s measurable maps. No layer imports
`AnalyticCombinatorics/`, so this makes no cycle.

`Analysis/`, and every layer that may import `Analysis/` (`Topology/`,
`Measure/`, `Probability/`, `Statistics/`, `Optimization/`, `MDP/`,
`Tensor/`, `DeepLearning/`, `Complex/`, `Functional/`, `Differential/`,
`Fourier/`, `PDE/`, `AnalyticCombinatorics/`), may also
import `Numbers/Linarith` and no other file of `Numbers/` (since
2026-10-18), so that the tactic `linarith` proves the linear
inequalities over `R`. `Linarith` depends only on `Hierarchy/`, the
kernel and the `Numbers/` files of the rationals and the tactic, none of
which imports a layer above `Hierarchy/`, so this makes no cycle; a
file that calls it also imports `Hierarchy/OrderedRing`, whose instances
give `R` its ordered field.

Add a row when adding a directory. A dependency that would create a
cycle means the shared part belongs in a lower layer, not that the table
needs an exception.

## Why

`-noinit` makes a wrong import an error at a distance: the file that
imports Stdlib's `List` compiles, and the file three layers up that
mixes HoTT and Stdlib `list` fails with a confusing unification error.
Checking imports at the source is cheaper than debugging the consumer.
