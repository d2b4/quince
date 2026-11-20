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
2026-11-19). No file has a `Section Classical` block any more: each
declaration outside an inner section binds `lem` and `ua` itself, and an
inner section whose `Context` needs them binds them at the start of that
`Context` (decision of 2026-11-19 (night); `scripts/dissolve_classical.py`
did the last 21 files). The traps of that work are in the pitfalls, under
instance search, notations, universes, unification and rewriting.

*What is left.*

1. The map rows that note "no `ExcludedMiddle`" outside section 25
   (`grep -rn 'no .ExcludedMiddle.' docs/concept-map/`), each checked
   against its theorems' bindings on the cuts and reworded where a
   decision in `R` makes it false, as S25-7's fix did for section 25.

*Done when* it is: then this entry and the gap's sentence in
item 3 of [selecting-sources.md](process/selecting-sources.md) are
deleted.

## Known defects, in the order the process takes them

IDs are stable ([reviewing.md](process/reviewing.md)).

**S2-19: the reals described as axioms.** Since 2026-11-18 `R` is the
Dedekind cuts of `Reals/Dedekind`, and `Reals/Axioms` and
`Reals/Completeness` declare nothing.
- *Map rows:* section 2's rows "Reals, axiomatic", "Reals, axiomatic
  (b)", "Reals, constructed (e)", "Reals, constructed (f)" and "Ring and
  field tactic bridge" still describe a structure axiom, an axiom of
  completeness discharged "in the model", a record "inhabited by the
  axioms", and Stdlib's `ring` through the allow-list. No row names
  `Reals/Dedekind` or `Reals/Positivity`.
- *Docstrings:* 21 files call `R` "the axiomatic reals" or cite "the
  axioms of Reals/Axioms" (`grep -rlE 'axiomatic reals|axioms of
  (Reals/)?Axioms' theories`): `Reals/` Archimedean, Dedekind, Derived,
  Inequalities, Model, Order and Ring; `Hierarchy/` AlgebraStructures and
  OrderedRing; `Numbers/LinarithTests`; `Analysis/` AnalyticIdentity,
  FrechetDerivative, ImproperComplex, IncrementBound, IntermediateValue,
  OpenVec, RealsUncountable and VectorBounds; `Complex/CImproperDerivative`;
  `LinearAlgebra/` EuclideanNorm and InnerProductNorm.
- *The model:* `Reals/Model`'s `R_model` is no longer "the axioms" as a
  model. It is `cuts_model` (`Numbers/CutsModel`) at `R`, and nothing
  imports the file. `Hierarchy/CompleteField`'s and
  `Numbers/CutsModel`'s headers still call it the other inhabitant.
- *Gain:* the map and the headers say what the files prove. Every file
  over `R` builds on it, but the fix changes no statement.
- *Fix (one batch):* reword the five rows, adding `Reals/Dedekind` and
  `Reals/Positivity` to them. Reword the 21 headers and the two that
  name `Reals/Model`, in headers and comments only. Delete
  `Reals/Model` and its ledger row, or keep it reworded as `R`'s model.

**S2-20: imports the files do not use.**
- `Reals/Dedekind` imports `Hierarchy/OrderedField` and
  `Numbers/CutsField`; `Reals/Positivity` imports `Hierarchy/OrderedRing`.
- Each file compiles with that import removed, and its printed terms
  (`Set Printing All`) name no constant of the module.
- *Fix (one batch):* drop the three imports, and add them to any file
  further up that relied on them; the build is the check.

**S2-21: two `Reals/` files over the line guideline that split by
subject.**
- `Reals/Dedekind` has 562 lines in four sections: the type and its
  operations (lines 64–277), the structure's parts and the `Hint Cut`
  list (278–402), the laws of `Raxioms.v` (403–505) and completeness
  (506–562).
- `Reals/MinMax` has 299 lines; its sections 6 and 7, on clamping to an
  interval (lines 203–283), are a subject of their own.
- *Gain:* files a session can read by subject. Every file over `R`
  loads `Reals/Dedekind`, through `Reals/Axioms`.
- *Fix (one batch):* split `Reals/Dedekind` by its sections, with
  `Reals/Axioms` and `Reals/Completeness` re-exporting the parts. For
  example, completeness could go into `Reals/Completeness` if no file
  that imports only `Reals/Axioms` uses it. Move clamping out of
  `Reals/MinMax` into a file of its own, imported by the files that use
  `clamp`.

