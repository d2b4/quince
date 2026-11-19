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

**The Dedekind cuts as the reals** (owner, 2026-11-16; the decisions
on it are in [decisions.md](process/decisions.md), 2026-11-16 to
2026-11-19).

*Goal.* `R` is the type of Dedekind cuts (`Numbers/Cuts`), a
definition, with no axiom of the reals. A theorem that needs excluded
middle takes the kernel's `ExcludedMiddle` as its own hypothesis, and
one that does not, does not; no global instance of it, and no module
sealing `R` behind a signature.

*State.* `Reals/Dedekind` defines `R` and every name `Reals/Axioms` and
`Reals/Completeness` gave; those two files declare nothing and re-export
it, and `audit/allowed-axioms.txt` lists only the kernel's axioms
(`docs/standards/proofs.md`, "Axioms"). Its structure is split: the ring,
the strict order, the ordered ring and `archimedes` take at most
`Univalence`; `Rinv`, the decidable, ordered and Archimedean field,
`Rlt_trichotomy` and `completeness` take both hypotheses.
`scripts/check_assumptions.py` fails a theorem that takes
`ExcludedMiddle` without using it, unless `audit/lem-exceptions.txt`
lists it. The constructive route,
[reals-constructive-route.md](plans/reals-constructive-route.md), is
paused after its piece 1, and `Rle` stays "`<` or `=`" (owner,
2026-11-19). Files bind `lem` and `ua` by the rule of the decision of
2026-11-19 (later), "narrow the dissolving of sections": remove only the
`Section Classical` block; each declaration binds what the section gave
it, read from `About` before the change; inner sections and their
`Context`s stay, but for the binders that name a definition taking the
hypotheses, which move onto the section's declarations with them; the
callers get their arguments in the new order. The traps of that work are
in the pitfalls, under instance search, notations, universes,
unification and rewriting.

*What is left.*

1. The `Section Classical` blocks, removed by that rule; `git ls-files
   'theories/*.v' | xargs grep -l 'Section Classical'` lists the files.
2. The five sections of `Fourier/` whose `Context` binds `lem` and `ua`
   by name beside a binder that needs them (`Fejer`, `Parseval`,
   `PartialSums`, `Periodic`, `PeriodicExtend`), left for the owner's
   question on inner sections, which that decision answered: the
   classical binders, and the binders naming such a definition, move onto
   the declarations.
3. The map rows that note "no `ExcludedMiddle`" outside section 25
   (`grep -rn 'no .ExcludedMiddle.' docs/concept-map/`), each checked
   against its theorems' bindings on the cuts and reworded where a
   decision in `R` makes it false, as S25-7's fix did for section 25.

*Done when* all three are: then this entry and the gap's sentence in
item 3 of [selecting-sources.md](process/selecting-sources.md) are
deleted.

## Known defects, in the order the process takes them

IDs are stable ([reviewing.md](process/reviewing.md)).

**S26-13.** Ten hint files prescribe sections that bind excluded middle or
univalence in a `Context`, as "L10 to L18 sit in a section with `` `{Univalence}
`{ExcludedMiddle} `{HasTrChoice 0 nat} ``" (`docs/hints/26-fourier.md`, line 796):
78 places, in the hints of sections 5, 6, 13, 21, 22, 23, 24, 25, 26 (lines 340, 796,
1099, 1323, 2529) and 32. Since the decisions of 2026-11-18 and 2026-11-19
(`docs/standards/proofs.md`, "never bound across a whole file"; "bind per
declaration") each declaration binds them itself, so a session that follows such a
hint writes what the gap "The Dedekind cuts as the reals" is undoing. Found by the
review of section 26 on 2026-11-19.

What fixing it gains: hints that agree with the standards. What builds on it: every
absent row whose hint has such a section. Fix: one small batch: a line in
`docs/hints/README.md` saying that a hint's section binders `ExcludedMiddle` and
`Univalence` are bound per declaration instead, and the 78 places reworded to name
the other binders only (the line alone keeps them stale; rewording keeps them right
with no line to remember).

**S26-14.** 711 files under `theories/` carry the line `From HoTT Require Import
ExcludedMiddle Types.Universe.` while another of their `From HoTT` lines already
imports both `ExcludedMiddle` and `Types` (which re-exports `Types.Universe`), so the
line imports nothing; 1,277 files carry it, added by the gap "The Dedekind cuts as
the reals" (it is in `Measure/Fubini` from step (6), `3ce66628`). `Measure/Fubini`,
the audit's file, compiles without it under a 2G cap with `fubini`'s `About` and
`Print Assumptions` unchanged. Found by the review of section 26 on 2026-11-19.

What fixing it gains: imports that say what each file uses
(`docs/standards/imports-and-layers.md`). What builds on it: nothing; each file is
independent. Fix: one batch: delete the line where another `From HoTT` line names
both `ExcludedMiddle` and `Types` (or `HoTT`), and in the other 566 files merge what
the line adds into the file's main `From HoTT` line; the build is the check.

**S26-15.** `Fourier/GaussL1` (line 49, `ismeasure_prod_lebesgue`) and
`Fourier/GaussPlane` (line 38, `ismeasure_prod_lebesgue2`) each declare a local
instance `IsMeasure (prod_measure lebesgue lebesgue)` by
`ismeasure_prod_measure_sf lebesgue lebesgue exhaustion_lebesgue`, the instance
`Measure/ShearedPlane` declares at line 60; both files import `ShearedPlane`, and
`Measure/ShearedPlaneLimit` (line 42) reuses it by `#[local] Existing Instance
ShearedPlane.ismeasure_prod_lebesgue`. Found by the review of section 26 on
2026-11-19.

What fixing it gains: the instance stated once. What builds on it: nothing outside
the three files. Fix: one small batch: replace both copies by the `Existing
Instance` line, as `ShearedPlaneLimit` has, and fix any use of the copies' names.
