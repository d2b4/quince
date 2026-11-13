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
hierarchy, with `ExcludedMiddle` as a section hypothesis where they need
it. Its license gate and ledger section are done by the first batch
that reads it.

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

## Known defects, in the order the process takes them

IDs are stable ([reviewing.md](process/reviewing.md)).

S4-21, found by the review of section 4 (2026-11-12):
`Combinatorics/SchroederBernstein`'s section 2 (König's construction:
`schroeder_bernstein_map`, `isinj_schroeder_bernstein_map`,
`hasnonperfectfiber_not_perfect_image`, `schroeder_bernstein_section`,
`schroeder_bernstein_sect`, `isequiv_schroeder_bernstein_map`, about 75
lines) is `Combinatorics/SchroederBernsteinWLPO`'s section `Decided`
(`schroeder_bernstein_decided_map` to
`isequiv_schroeder_bernstein_decided_map`) with the decisions taken by
`LEM`: the proofs of the map's injectivity, its section and the
equivalence match step for step, and only the fiber lemma differs,
deciding `HasNonPerfectFiber` by `LEM` where the decided one decides
the fiber of `f`. Gains: one construction, the
classical theorem an instance of the decided one. What builds on it:
only `SchroederBernsteinWLPO` imports `SchroederBernstein`, and no other
file names the section's declarations. Fix, one batch: move the section
`Decided` (with `IsInjective` hypotheses, decidable fibers of `f` and a
decision on perfect images) into `SchroederBernstein` in place of section
2, prove `schroeder_bernstein` from `isequiv_schroeder_bernstein_decided_map`
with the decisions `LEM (hfiber f b) _` and `LEM (IsPerfectImage f g a) _`,
drop the LEM-only lemmas, and update both headers, the ledger rows and
the map rows Cardinality (c) and (c2).

S4-22, found by the review of section 4 (2026-11-12): 32 of the 104
files under `Combinatorics/` import 53 Quince modules they compile
without: `Hierarchy/Notations` in 21 files, `Combinatorics/FiniteSum` in
6, `Hierarchy/ListTheory` and `Combinatorics/ListSum` in 4 each,
`Hierarchy/RangeSum` and `Hierarchy/Monoid` in 3 each, and 12 others.
The candidates were the Quince imports a file's `.glob` never
references, counting re-exports (`Combinatorics/NatNormalize`, imported
for the tactic `nat_norm`, which `.glob` does not record, left out); each
file was compiled in a scratch copy against the built tree with its
whole list removed, and where that failed, one module at a time. Kernel
imports were not checked. The per-file lists are in the message of the
commit `Review: section 4 (Combinatorics)` of this date. Gains: the
files import what they use
([imports-and-layers.md](standards/imports-and-layers.md)). What builds
on them: most of the library above `Combinatorics/`, so the fix rebuilds
nearly everything once. Fix, one batch, by the method of the backlog
line of 2026-11-12 on needless imports: remove them in dependency order
over a scratch copy of the tree, keep a removal only when `Set Printing
All. Print Module` of the module, and `Print` of each transparent
definition, stay byte for byte the same, add the import to any file
further up that then fails, check the kernel imports the same way, and
run `make verify`.

S4-23, found by the review of section 4 (2026-11-12): the library has
four insertion sorts by a boolean order, `cinsert_nat`/`csort_nat`
(`Combinatorics/MonomialSort`), `nxp_ins`/`nxp_sort`
(`Combinatorics/NatNormalize`), `insert_term`/`sort_terms`
(`Algebra/CRingNormal`) and the generic `ins_by`/`sort_by`
(`Combinatorics/NatNormalComplete`, section 1), and six lemmas
(`cinsert_nat_by`, `csort_nat_by`, `nxp_ins_by`, `nxp_sort_by`,
`insert_term_by`, `sort_terms_by`) prove the first three instances of the
fourth. The lemmas about `MonomialSort`'s orders (totality, antisymmetry
and transitivity of `cnat_leb` and `mono_leb`, `NatNormalComplete`
section 2; `mono_eqb_refl` and `mono_eqb_cases`, `CRingNormalComplete`
section 1) sit in the completeness files, not beside the definitions,
and `MonomialSort`'s header still says that sorting is canonical on
permutations is not proved and that only `mono_eqb_eq` is. Gains: one
sort, as S2-17's `MonomialSort` intended; the order lemmas where a later
user of the orders finds them. What builds on it: `nat_norm`,
`cring_paths` and `linarith` compute with these sorts, so every file
using them rebuilds. Fix, one batch: put `ins_by` and `sort_by` in
`MonomialSort` and define the three concrete sorts by them at their
orders, deleting the six bridging lemmas; move `NatNormalComplete`'s
sections 1 and 2 (but the bridging lemmas) and the two `mono_eqb`
lemmas into a new file `Combinatorics/MonomialOrder` over
`MonomialSort` and `Permutation`; correct `MonomialSort`'s header.
Should the files that run the three tactics build measurably slower,
keep the concrete Fixpoints and their bridging lemmas, and do only the
move and the header.

S4-24, found by the review of section 4 (2026-11-12):
`Algebra/CRingNormalComplete` has 586 lines, over twice the guideline of
[file-layout.md](standards/file-layout.md), in six parts on separate
subjects: the order on terms and cancelling an inserted opposite pair
(sections 1–2, about 195 lines), the relation `zperm` (section 3,
about 110 lines), products of lists of terms (section 4, about 175
lines), and `cx_equiv` with completeness (sections 5–6, about 60
lines). Gains: files of one subject each, the definitions `zperm` and
`cx_equiv` heading their own files. What builds on it: no file imports
it. Fix, one batch, after S4-23 (which removes the `mono_eqb` lemmas
from it): split it into four files along those lines, each with its
header and ledger row, and name all four in the map row Semiring
normalisation (b2).
