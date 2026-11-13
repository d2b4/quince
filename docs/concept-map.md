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

S6-33, found by the review of section 6 (2026-11-13): two lemmas about
one group's sum of squared errors are each proved twice.
`StatsBook/FstatRsqInv`'s `const_fit_min` (`tss y <= sse c y`, where
`tss y` is `sse (mean y) y`) is `MeanMinimizesSse`'s
`mean_minimizes_sse`, and its `const_fit_unique`
(`sse c y = tss y -> c = mean y`) is `Anova1OlsUnique`'s `sse_eq_mean`,
added by batch 201; all four rest on `StatsLibList`'s `sse_decomp_mean`.
Stating each once gains one lemma that a later least-squares file
finds by `Search`. Built on: `FstatRsqInv`'s `const_rss_tss` and
`rsq_fstat_data`; `Anova1OlsUnique`'s `anova1_ols_rss_eq` and
`anova1_ols_unique`. Fix, one batch: move `sse_eq_mean` into
`MeanMinimizesSse` beside `mean_minimizes_sse`, and have `FstatRsqInv`
and `Anova1OlsUnique` use the two; drop `const_fit_min` and
`const_fit_unique` (or keep them as one-line restatements through
`tss`); no other statement changes.

S6-34, found by the review of section 6 (2026-11-13): the sample mean
of a sequence `x 0, ..., x (n - 1)` is defined twice in `StatsBook/`.
`StatsLibRange`'s `range_mean f n` (equal to `sum_range f n / INR n` by
`range_mean_sum`) and `range_sse c f n` (`range_sse_sum`) are
`CorrSampZ`'s `smean x n := sum_range x n / INR n` and its `dev_ss x n`,
the sum of squares about `smean x n`, defined a second time with the
same lemmas (`sqrt_dev_ss` beside `range_sse_decomp_mean`'s family).
One definition gains the range lemmas for `CorrSampZ`'s `svar_unb`, `ssd`
and `zscore`, and one name for D/mean-samp over sequences. Built on:
`CorrSampZ`'s `corr_samp_z`, and `WaldMomeEst`, which imports it. Fix,
one batch: define `smean` as `range_mean` and `dev_ss` as
`range_sse (smean x n) x n` (or replace them), import `StatsLibRange` in
`CorrSampZ`, and keep every statement of `CorrSampZ` and `WaldMomeEst`.

S6-35, found by the review of section 6 (2026-11-13): five of section
6's six files added since the last review import modules they compile
without (each removed alone from a scratch copy compiled against the
built tree): `StatsBook/CorrSampZ` HoTT's `Types`; `FstatRsqInv` and
`LogregProb` `Types` and `Hierarchy.Operations`; `Anova1OlsUnique`
`Types`, `Operations`, `Combinatorics.ListSum` and `Reals.Inequalities`;
`Anova1FolsRepara` `Types`, `Spaces.Nat.Core`, `Hierarchy.ListTheory`,
`Operations`, `Reals.Order` and `StatsBook.Anova1Ols`. The two Anova
files, from batch 201, copied a neighbour's list against
`docs/standards/imports-and-layers.md`. Removing them gains smaller
rebuilds. Built on: `WaldMomeEst` imports `CorrSampZ`; nothing imports
the rest. Fix, one batch: remove each, compiling after each removal,
since two may be needed together; then build the library.

S6-36, found by the review of section 6 (2026-11-13): the backlog line
of 2026-11-05 on section 22's Bayesian inference (c), Doob's theorem,
asks for two rows, "an infinite product of probability measures and the
Lévy upward theorem (`E(g | F_n) → E(g | F_∞)`)", as section 6 or 13
rows; no map file holds either, so (c) and (d) wait on rows that do not
exist. Adding them gains a gap the selection rules can take. Built on:
section 22's Bayesian inference (c) and (d). Fix, one batch: add the two
absent rows to section 6 after Martingales, with their sources (Durrett,
*Probability: Theory and Examples*, 5th edition, is named in the backlog
for this material), point Bayesian inference (c) at them, and drop the
backlog line.
