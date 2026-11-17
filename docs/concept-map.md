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

**No proof through Rocq Stdlib's `Prop`** (owner, 2026-11-16). No file
under `theories/` imports `Stdlib`, and no proof goes through a
`Prop`-valued equality (`Req`, `Qeq`, `Ieq`, `deq`) or Stdlib's `ring` and
`field`; statements do not change. Why: so that a checker for a type
theory without `Prop` could recheck Quince's proofs. It comes before
absent rows though it blocks no node. Steps, each a batch with
`make verify` passing:
(1) ring: `cring_paths` (`Hierarchy/CRingTactic`) covers `ring_paths`,
`q_ring`, `int_ring` and `lra_ring`, timed against them on sample files
(done 2026-11-16: with each replaced by `cring_paths`, or `lra_ring` by
`cring_hyp`, every user of `q_ring` (21 files), `int_ring` (10) and
`lra_ring` (1) and 24 users of `ring_paths` compile, at most 16% slower
(`Measure/CondExpL1Laws`, 5.3 s to 6.2 s) except
`MDP/SampleBudgetBound`, 61 s and 2.10 GB before, 75 s and 2.16 GB
after; one call takes 0.97 s against `ring_paths`' 0.94 s);
(2) field: a path-valued replacement for `field_paths`, `q_field` and
`field_lra` that leaves nonzero side conditions as disequalities in
`Type`, timed likewise (done 2026-11-16: `cfield_paths` and `cfield_lra`
in `Hierarchy/CFieldTactic`, for any `IsDecField`. Run before each call,
`cfield_paths` proved the equation at all 109 calls of `field_paths`,
`q_field` and `field_lra` in 39 sampled files, in 0.82 s in total
against their 1.03 s, and `cfield_lra` closed all 66 calls of
`field_lra` in 20 files. Its side goal is one product of `t <> 0` over
the distinct factors `t` of inverted subterms, with numerals as written
(`1 + 1 + 1 + 1 <> 0` where `field` leaves `2 * 2`), so scripts that
discharge it change in step (3));
(3) migrate section by section (begun 2026-11-16: `CRingTactic`,
`CFieldTactic` and the three modules they need, `CRingNormal`,
`MonomialSort` and `Monomial`, moved to `Hierarchy/`, which every layer
may import; the eight files of `Reals/` that called `ring_paths`,
`field_paths` or `field_lra` call `cring_paths`, `cfield_paths` and
`cfield_lra`; the 33 files of `Numbers/` and `Algebra/` that called
`q_ring`, `q_field` or `int_ring` call `cring_paths` and `cfield_paths`,
so those three have no user outside their own files; `Analysis/` calls
`cring_paths`, `cfield_paths` and `cfield_lra` only (2026-11-17: 180
files had called `ring_paths`, 117 `field_paths` or `field_lra`), imports
no Stdlib module, and keeps `Reals/Ring` in 9 files for
`R_decidable_paths`, `Rinv_l_left` and `Rmult_plus_distr_r`; `StatsBook/`
likewise (2026-11-17: 80 files had called `ring_paths`, `field_paths` or
`field_lra`, two `lra_ring` or Stdlib's `ring`), keeping `Reals/Ring` in
2 files for `R_decidable_paths` and `Rinv_l_left`, and
`LinearAlgebra/SymmetricIdempotent` calls `cring_paths`; `Topology/`
likewise (2026-11-17: 27 files had called `ring_paths`, `field_paths` or
`field_lra`), and none of its files imports `Reals/Ring`; `Measure/`
likewise (2026-11-17: 94 files had called `ring_paths`, `field_paths` or
`field_lra`, and 22 imported Stdlib's `Setoid`, `Morphisms`, `Ring` or
`Field`), keeping `Reals/Ring` in 8 files for `Rinv_l_left` and
`Rmult_plus_distr_r`; `Complex/` likewise (2026-11-17: 43 files had
called `ring_paths`, `field_paths` or `field_lra`, and 11 imported Stdlib
modules), and none of its files imports `Reals/Ring`; `Probability/`
likewise (2026-11-17: 109 files had called `ring_paths`, `field_paths`
or `field_lra`, and 2 imported Stdlib modules), keeping `Reals/Ring` in
3 files for `Rinv_l_left`; `Statistics/` likewise (2026-11-17: 56
files had called `ring_paths` or `field_paths`, none `field_lra` or a
Stdlib module), and none of its files imports `Reals/Ring`;
`DeepLearning/` likewise (2026-11-17: 60 files had called `ring_paths`
or `field_paths`, none `field_lra` or a Stdlib module), keeping
`Reals/Ring` in 1 file for `Rmult_plus_distr_r`, and discharging the
side goals `t <> 0` with `positivity` in 27 files; `Fourier/`,
`Optimization/`, `Functional/` and `Experiments/` likewise (2026-11-17:
60 files had called `ring_paths`, `field_paths` or `field_lra`, none a
Stdlib module), keeping `Reals/Ring` in 6 files of `Fourier/` for
`Rinv_l_left`; the other layers above `Analysis/` remain);
(4) delete the
`Prop` parts of `Reals/Ring`, `Reals/Order`, `Numbers/RationalsTactic`,
`Numbers/IntRing` and `Numbers/DecFieldTactic` once nothing uses them;
(5) a check under `scripts/` fails on any `Stdlib` import under
`theories/`, and `docs/standards/imports-and-layers.md` drops its
exception for the ring and field modules.

**The Dedekind cuts as the reals** (owner, 2026-11-16, relayed by
another session; taken after "No proof through Rocq Stdlib's `Prop`"
closes, and changing nothing before then). `R` becomes the type of
cuts (`Numbers/Cuts`), a definition; `Reals/Axioms` and
`Reals/Completeness` declare no axiom, and their entries leave
`audit/allowed-axioms.txt` and the allow-list of
`scripts/check_standards.py`. A theorem that needs excluded middle takes
the kernel's `ExcludedMiddle` as a hypothesis, and one that does not,
does not; no global instance of it, and no module sealing `R` behind
today's signature (the owner rejected that). Present already:
`isconstructivereals_cut` (`Numbers/CutsConstructiveReals`) and
`cuts_model` (`Numbers/CutsModel`, under `ExcludedMiddle` and
`Univalence`). Suggested first batch: one file giving today's classical
names from `cuts_model`, and one small file ported onto it, checking
universes (`Cut` lies above the rationals) and the instances and
`Hint Cut` list of `Reals/Axioms`. Done when the audit lists no axiom
of the reals and the Axioms paragraph of `docs/standards/proofs.md`
says so.

## Known defects, in the order the process takes them

IDs are stable ([reviewing.md](process/reviewing.md)).

**S19-10.** Unused imports in 25 of the 45 files of section 19's rows added to
`Logic/` since 2026-11-13, 71 in all. Each was found by the file's `.glob`, which
references no declaration of the module, then removed alone from a scratch copy
compiled against the built tree under a 2G cap, and `Print Module` of the copy
compared with that of the unchanged file: identical for each. The files, with the
imports each compiles without: `FibredModel` (Hierarchy.FinSets, Hierarchy.Orders,
TypeTheory.Binding, TypeTheory.Substitution, Logic.HyperdoctrineLaws,
Logic.FibredPreorder); `FibredModelStructure` (Hierarchy.FinSets,
TypeTheory.Substitution, Logic.TermInterp, Logic.ClassifyingFibration);
`FibredPreorder` (Categories.FunctorUnitors); `FirstOrderFibration`
(Hierarchy.Orders, Categories.CartesianMorphism); `IndexedFibration`
(Hierarchy.HPropLattice); `LocaleSetTripos` (Hierarchy.Notations, Hierarchy.Orders,
Hierarchy.LatticeOrder, Categories.Category, Logic.GenericPredicate);
`RegularClassCat` (Logic.RegularCompose); `RegularClassLimits` (Hierarchy.FinBlocks,
TypeTheory.Binding, TypeTheory.Substitution, Categories.Category,
Categories.FullyFaithful, Logic.RegularFunctional); `RegularClassRegular`
(Hierarchy.FinBlocks, TypeTheory.Binding, Categories.FullyFaithful,
Categories.Terminal, Logic.RegularFunctional); `RegularClasses`
(Logic.RegularBlock); `RegularFibration` (Hierarchy.Operations, Categories.Functor,
Categories.BinProduct, Categories.Fibration, Logic.SubobjectPullback,
Logic.SubobjectImage); `RegularKernelCoeq` (Categories.Terminal, Logic.RegularEpi);
`RegularMereTransfer` (Categories.Terminal, Categories.Equalizer,
Categories.Coequalizer, Categories.MonicEpi); `RegularSimple`
(Logic.SubobjectStable); `SetIndexedTripos` (Hierarchy.Orders);
`SetTriposHyperdoctrine` (Hierarchy.Notations, Hierarchy.Orders,
Logic.HeytingPreorder); `SigmaCompletenessFull` (Hierarchy.FinSnoc,
Logic.TarskiModel); `SortedRegularCalculus` (Hierarchy.ListPairs); `SortedSemantics`
(Hierarchy.Notations, Logic.SubobjectImage, Logic.SubobjectStable,
Logic.ExtensionSquare); `SortedSoundness` (Hierarchy.ListPairs,
Categories.Terminal); `SortedSubstitution` (Hierarchy.FinSets, Categories.Terminal,
Logic.SubobjectImage, Logic.SubobjectStable); `SubobjectFibres`
(Hierarchy.Operations, Hierarchy.Orders, Categories.Functor,
Categories.CartesianMorphism, Categories.Fibration); `SubobjectFullyFaithful`
(Categories.FullyFaithful, Categories.MonicEpi); `SubobjectReflection`
(Hierarchy.Notations); `UniversalForce` (TypeTheory.Substitution). Seventeen other
imports the `.glob` does not reference are needed (notations, instances, `Fin`):
among them `Hierarchy.FinSets` in most of the `Sorted*` files, `TermSet` in
`ClassifyingFibration`, `Subsets` in `IndexedFibration` and `FormDec` in
`NdSequentEnum`. HoTT's modules were not checked. Found by the review of section 19
on 2026-11-17.

What fixing it gains: imports that say what each file uses, as
docs/standards/imports-and-layers.md asks. What builds on it: most of these files
are leaves; `SortedSemantics`, `SortedSubstitution`, `FibredPreorder` and
`IndexedFibration` are loaded by a few files each. Fix, in one batch, as S17-13's
fix did: remove the imports of each file together, compare the printed statements of
each changed file (pitfalls, "Instance search: missing or wrong instances"), add the
import to each file further up that then fails, and check HoTT's imports of the same
files the same way.
