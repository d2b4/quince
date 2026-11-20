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

**The source ledger generated from the headers** (owner, 2026-11-19; a
gap by the owner's answer of 2026-11-20).

*Goal.* Each header is the single source of its file's provenance
(source, pinned commit, license and kind), and a script in `make
verify` generates the ledger from the headers or checks it against
them, so that a rename or a move costs no ledger edit. No row of the
ledger's licensing content is lost.

*What is left.* The trial found that every row's licensing content
can be checked against its header, and `scripts/check_standards.py`
now does that. Generating the ledger from the headers would put a
provenance line, or the notes as well, into every header. That
waits on the owner's answer to the question of 2026-11-20 in the
backlog, and until then this gap is blocked.

## Known defects, in the order the process takes them

IDs are stable ([reviewing.md](process/reviewing.md)).

**S16-12: imports the files do not use, in `Tensor/` and `Analysis/GradientProduct`.**
- 30 imports in 15 files: `Tensor/Backprop` imports
  `Analysis/FrechetDerivative`; `ExteriorLift` imports
  `Algebra/QuotientRing`, `Algebra/AlgebraOver` and
  `Tensor/MultilinearExpand`; `ExteriorPowerRec` imports
  `Algebra/KernelImage` and `LinearAlgebra/LinearMap`; `ExteriorTop`
  imports `Algebra/RingHom`, `Algebra/AlgebraOver`, `Tensor/Multilinear`
  and `Tensor/AlternatingDet`; `HessianArray` imports
  `Analysis/Derivatives` and `Analysis/DirectionalDerivative`;
  `HigherDerivative` imports `Hierarchy/Orders`,
  `Analysis/FrechetDerivative`, `Analysis/DirectionalDerivative`,
  `Tensor/TensorArray` and `Tensor/MultilinearExpand`;
  `IteratedDirectional` imports `Hierarchy/Orders` and
  `Analysis/FrechetDerivative`; `StochasticGraph` imports
  `Hierarchy/Orders`; `TensorAlgebra` imports `Algebra/Submodule`;
  `TensorUniversal` imports `Hierarchy/Monoid` and
  `LinearAlgebra/LinearMap`; `VectorJacobian` imports `Analysis/Exp`;
  `Wedge` imports `Hierarchy/Group`; `WedgeOne` imports
  `Hierarchy/Monoid`, `Hierarchy/Ring` and `Hierarchy/FinEquiv`;
  `WedgeOneLast` imports `Hierarchy/FinNat`; `Analysis/GradientProduct`
  imports `Analysis/FrechetDerivative`. (`Wedge`, `WedgeOne` and
  `WedgeOneLast` are section 24's rows' files, in the same directory.)
- Each file compiles with its list removed, against the built tree; its
  `.glob` references none of the modules; `Print` of every declaration
  of the file under `Set Printing All`, from a file that `Require`s it
  without importing anything, names no constant of these modules, so no
  instance of theirs is used either; none of them declares a global
  notation or tactic, or re-exports another module.
- Nothing builds on the imports; the fix gains files that name only what
  they use (decisions, item 8 of 2026-11-18 (late)). Every file has fewer
  than 100 importers (`Wedge` the most, 97).
- *Fix (one batch):* drop the imports, and add them to any file further
  up that relied on them; the full build is the check.

**S16-13: `Tensor/TensorArray` imports `Hierarchy/Monoid`, which it does not use.**
- Tested as S16-12's files were. 152 files import `TensorArray`.
- *Fix:* Waits: `Tensor/TensorArray`. Drop the import.

**S16-14: `Tensor/IteratedPartials` imports `Hierarchy/Orders`, which it does not use.**
- Tested as S16-12's files were. 122 files import `IteratedPartials`.
- *Fix:* Waits: `Tensor/IteratedPartials`. Drop the import.

**S16-15: `Analysis/OpenVec` imports `Hierarchy/Orders`, which it does not use.**
- Tested as S16-12's files were; row (b′) names the file. 178 files
  import `OpenVec`.
- *Fix:* Waits: `Analysis/OpenVec`. Drop the import.

**S16-16: `Analysis/PartialIncrement` imports `Analysis/Continuity`, which it does not use.**
- Tested as S16-12's files were; row (b′) names the file
  (`rpartial_local`). 203 files import `PartialIncrement`.
- *Fix:* Waits: `Analysis/PartialIncrement`. Drop the import.

**S16-17: `Algebra/Transpositions` imports `Hierarchy/Operations`, `Monoid` and `AlgebraStructures`, which it does not use.**
- Tested as S16-12's files were; row (a) of the top exterior power
  names the file. 106 files import `Transpositions`.
- *Fix:* Waits: `Algebra/Transpositions`. Drop the three imports.
