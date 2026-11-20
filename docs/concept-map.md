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

**The audit's run time** (owner, 2026-11-18).

*Goal.* `make verify` finishes inside `scripts/verify.py`'s bound after
a change to one file, and a timeout loses no finished work.

*State.* The assumption audit is one dune action over twelve shards
(`audit/dune`), rerun whole after any change under `theories/`; it
takes most of the bound: about 500 s of 570 after one new leaf file,
and the twelve shards timed alone took 616 s (2026-11-14). The
measurements are in `git log -p -- docs/process/backlog.md`.

*What is left.* A plain `make build` skips the audit
(`@@theories/default`). Each shard gets its own rule, still built one
at a time (`audit/dune` explains the memory limit), so a timeout keeps
the shards that finished. Shards are cut on a stable key, so a new
theorem file does not shift every boundary.

**One checks batch** (owner, 2026-11-18).

*Goal.* The checks catch what the review of 2026-11-18 found they miss.

*What is left.* Each with a fixture in the checks' tests:
`scripts/check_standards.py` catches `Monomorphic Axiom`, `Parameter`,
`Conjecture` and multi-line Stdlib imports;
`scripts/check_assumptions.py` also audits `Corollary` and
`Proposition`; the concept map's State cells are validated; and
`Stdlib` is removed from `theories/dune` if the build allows it.

**The source ledger generated from the headers** (owner, 2026-11-19; a
gap by the owner's answer of 2026-11-20).

*Goal.* Each header is the single source of its file's provenance
(source, pinned commit, license and kind), and a script in `make
verify` generates the ledger from the headers or checks it against
them, so that a rename or a move costs no ledger edit. No row of the
ledger's licensing content is lost.

*What is left.* A trial in a scratch copy first: can every row be read
from, or moved into, its header, and which rows carry what a header has
no place for? Land it if mechanical, in one or two batches; otherwise
what does not fit goes to the owner.

## Known defects, in the order the process takes them

IDs are stable ([reviewing.md](process/reviewing.md)).

**S15-18: `Funext` bound beside `Univalence`, which gives it.**
- Declarations take both a `Funext` and a `Univalence` hypothesis: a
  section's `` Context `{Funext} `` and the declaration's own
  `` `{ua : Univalence} ``, which the cuts brought to every result over
  `R`. Coq-HoTT's instance `Univalence_implies_Funext` gives the first
  from the second. The script `scripts/s15_18_funext.py` (its
  `rewrite --dry-run`) fits 67 files left, with 117 `Funext` binders,
  most in `Complex/` (13), `Probability/` (11), `Statistics/` (9),
  `Optimization/` (9) and `LinearAlgebra/` (9).
- Every statement over them carries a needless hypothesis, and a caller
  must supply both; each new file copies the pattern.
- *Fix:* a mechanical change ([entry/mechanical-change.md](process/entry/mechanical-change.md)):
  the count over every remaining file came before the first batch under
  that rule, which allows two (owner, 2026-11-20), so the 67 files left
  go in one batch, which deletes the script. The script's docstring
  gives the steps: `rewrite` removes `Funext` from the section
  `Context`s whose section names `Univalence` and from the binders of
  declarations that bind it; `funext-only` and `give` give
  `` `{Funext} `` to the declarations that took it without
  `Univalence`; the build finds the rest, with their kinds in
  [instances-cuts.md](process/pitfalls/instances-cuts.md); `compare`
  sorts `About` before and after, where only the dropped binder, binder
  names and binder order may differ, and no declaration may come to take
  `Univalence`.

**S15-19: map rows and headers on `Funext` and `Univalence` that the files no longer match.**
- Section 15's rows Markov decision processes (a), (b1), (b3) and (c)
  say some results are "also under `Funext`" (or "under `ExcludedMiddle`
  and `Funext`"), and the headers of `MDP/BellmanPolicy`, `BellmanOptimal`
  and `QValues` say "under [Funext]"; every theorem of those files takes
  `Univalence`. Of the section's 84 present rows, 57 name `ExcludedMiddle`
  (or, for mass functions (a), "no `ExcludedMiddle`") and not
  `Univalence` while their files' theorems bind it, and 21 others
  name it. Section 5's `MultiIdentity` "(under `Funext`)" and "with
  `Funext` for Gauss's formula" are of the same kind.
- Nothing builds on the notes; the fix gains rows that say what the files
  take, after S15-18 or before it.
- *Fix (one batch):* add to the map's preamble that results over the reals
  take `Univalence` through the cuts, so that a row names the other
  classes; delete the `Funext` and `Univalence` clauses of section 15's
  and section 5's rows that it covers, and the three headers' `[Funext]`
  sentences, checking each against `About` of the files' theorems.
