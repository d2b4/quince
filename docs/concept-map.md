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

**The import-pruning trial** (owner, 2026-11-20, evening; the instance
part of the trial was withdrawn the same evening, since one script will
convert every global instance in a batch of its own).

*Blocked:* it waits until the batch that converts the global instances
to `#[export]` has landed (owner, 2026-11-20, evening), since pruning
before then would test imports against instances that are active
without them. Selection passes over it until then.

*What it is.* First, a committed and tested script for the method of
the backlog line of 2026-11-12 ("needless imports outside `MDP/`"): the
candidates are the Quince imports that a file's `.glob` never references,
counting what they re-export; a removal is kept only when `Set Printing
All. Print Module`, and `Print` of each transparent definition, run from
a file that only `Require`s the module, is byte-identical; files go in
dependency order. It writes imports one module per line as it rewrites
them ([imports-and-layers.md](standards/imports-and-layers.md)). Then a
trial on one directory, its file count stated first: prune its imports
with the script, and convert no instance.

*What it reports.* The imports removed (and any added), the files
touched and the build time, put to the owner under "Questions for the
owner" in the [backlog](process/backlog.md), with the options of a
library-wide run or stopping. Nothing outside the trial directory
changes before the answer. The work is a mechanical change
([entry/mechanical-change.md](process/entry/mechanical-change.md)).

## Known defects, in the order the process takes them

IDs are stable ([reviewing.md](process/reviewing.md)).

**S4-27: an import `Reals/Pow` does not use.**
- `Reals/Pow` imports `Reals/Order` and uses no name of it; a scratch
  copy without it compiles.
- 1,261 files import `Reals/Pow`, so the edit rebuilds them all for no
  change of statement.
- *Fix:* Waits: `Reals/Pow`. Drop `Order` from its `From Quince.Reals
  Require Import` line in the next batch that edits the file, and
  build the library.

**S5-33: `n + 1 = S n` stated twice.**
- `Analysis/Sequences.nat_add_1` and `Algebra/CauchyTuples.nat_add_one_r`
  both state `(n + 1)%nat = S n`, by the kernel's `nat_add_succ_r` and
  `nat_add_zero_r`. `Algebra/` may not import `Analysis/`, so the one
  statement has to go below both.
- 1,345 files import `Analysis/Sequences`; the move rebuilds them all
  for no change of statement.
- *Fix:* Waits: `Analysis/Sequences`. In the next batch that edits it,
  move the lemma, named `nat_add_one_r`, to `Hierarchy/Fin` (loaded by
  both files), delete both copies, rename the uses of `nat_add_1` in
  `Analysis/Sequences`, `MDP/Mdp` and `MDP/ChainPoisson` and of the
  Algebra copy in `Algebra/CauchyTuples` and `Algebra/Cauchy`, and build
  the library.

**S18-11: imports nothing in the file uses, in five Complexity files.**
- `Complexity/AkraBazziTheorem1`, `MasterTheorem`, `MasterCase1` and
  `MasterCase2` import `Reals/Order`, and `Complexity/AkraBazziPerturbed`
  imports `Complexity/LeightonLemma2`; no `.glob` of theirs references a
  declaration of the module, and neither module declares an instance,
  notation, hint or tactic. Scratch copies of `AkraBazziTheorem1`,
  `MasterTheorem` and `AkraBazziPerturbed` without the import compile.
- No file imports the five, so the fix rebuilds only them.
- *Fix:* drop `Order` from the four `From Quince.Reals Require Import`
  lines and `LeightonLemma2` from `AkraBazziPerturbed`'s Complexity
  line, writing each changed import line one module per line; build the
  five files and the library.

**S18-12: the Cook–Levin row blocked twice in the backlog.**
- `docs/process/backlog.md` has the lines of 2026-11-17 and 2026-11-19
  for section 18's Cook–Levin row, both saying it needs a Turing
  machine model and a compiler from functions to L-terms; the second
  adds that rows (b3) of "A reasonable machine model" ask for the same
  model.
- *Fix:* delete the line of 2026-11-17, keeping the later one.
