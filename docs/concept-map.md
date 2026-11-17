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
`R_decidable_paths`, `Rinv_l_left` and `Rmult_plus_distr_r`; the layers
above `Analysis/` remain);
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

S20-8, found by the review of section 20 (2026-11-17): the 35 files of
`theories/Learning/` that the review of 2026-11-13 did not test import by
import (it tested the seven of S20-7) compile without 201 of their imports,
each removed alone from a scratch copy compiled against the built tree;
only `Learning/UCB` needs all of its own. The import policy of
`docs/standards/imports-and-layers.md` (2026-11-06) came after most of them
were written. Most common: `Hierarchy.Operations` (in 29 files),
`Truncations.Core`,
`Hierarchy.HPropLattice`, and `Reals.Derived`, `Ring` and `Order` in the
bandit files. By file, 34 of them: `ETCDecomposition` 4
(`Truncations.Core`, `Hierarchy.Operations`, `Reals.Order`,
`Learning.UCB`); `ETCEntry` 6 (`Truncations.Core`,
`Hierarchy.HPropLattice`, `Reals.Derived`, `Reals.Ring`, `Reals.Order`,
`Analysis.FiniteArgmax`); `ETCStack` 5 (`Types`, `Hierarchy.Operations`,
`Reals.Derived`, `Reals.Ring`, `Reals.Order`); `ExploreCommit` 16
(`Truncations.Core`, `Hierarchy.Operations`, `Hierarchy.HPropLattice`,
`Hierarchy.Subsets`, `Reals.Derived`, `Reals.Archimedean`,
`Numbers.Linarith`, `Analysis.Exp`, `Combinatorics.FiniteSum`,
`Combinatorics.FiniteSumRing`, `Combinatorics.ListSum`,
`Measure.Integrable`, `Measure.MeasureMonotone`, `Measure.IndicatorReal`,
`Probability.LebesgueExpectation`, `Probability.MarkovIntegral`);
`FiniteAgnostic` 2 (`Hierarchy.Operations`, `Hierarchy.HPropLattice`);
`FiniteRealizable` 1 (`Hierarchy.Operations`); `GhostSigns` 21
(`Truncations.Core`, `Hierarchy.Operations`, `Hierarchy.HPropLattice`,
`Hierarchy.Subsets`, `Hierarchy.Projective`, `Reals.AbsTriangle`,
`Combinatorics.FiniteTypes`, `Combinatorics.FiniteClosure`,
`Combinatorics.FiniteSum`, `Combinatorics.FiniteSumTypes`,
`Combinatorics.FiniteSumRing`, `Measure.Measure`, `Measure.Integrable`,
`Measure.IndicatorReal`, `Probability.ProbabilityMeasure`,
`Probability.LebesgueExpectation`, `Probability.FiniteSpace`,
`Probability.Expectation`, `Probability.Independence`,
`Probability.IndependentSample`, `Learning.FiniteAgnostic`);
`GrowthDeviation` 31 (`Hierarchy.Operations`, `Hierarchy.HPropLattice`,
`Hierarchy.Subsets`, `Hierarchy.RangeSum`, `Hierarchy.Projective`,
`Combinatorics.ListSum`, `Combinatorics.FiniteClosure`,
`Combinatorics.FiniteSum`, `Combinatorics.FiniteSumRing`,
`Measure.SigmaAlgebra`, `Measure.SigmaGenerated`, `Measure.MeasurableMap`,
`Measure.Borel`, `Measure.Measure`, `Measure.MeasurableReal`,
`Measure.Integrable`, `Measure.ExtendedSeries`, `Measure.IntegralScaling`,
`Measure.IntegrableFinite`, `Measure.ExtendedSup`,
`Measure.MeasurableExtended`, `Measure.SequenceSigma`,
`Probability.ProbabilityMeasure`, `Probability.LebesgueExpectation`,
`Probability.FiniteSpace`, `Probability.Independence`,
`Probability.IndependentSample`, `Probability.FiniteLebesgue`,
`Probability.MarkovIntegral`, `Learning.FiniteAgnostic`,
`Learning.SymmetrisationGhost`); `Hedge` 2 (`Types`,
`Hierarchy.Operations`); `PACBayesLinear` 1 (`Hierarchy.Operations`);
`PACBayesMcAllester` 1 (`Hierarchy.Operations`); `Rademacher` 6
(`Truncations.Core`, `Hierarchy.Operations`, `Hierarchy.HPropLattice`,
`Hierarchy.Subsets`, `Combinatorics.ListSum`, `Measure.ExtendedReal`);
`RademacherContract` 4 (`Hierarchy.Operations`, `Hierarchy.CompleteField`,
`Reals.Completeness`, `Combinatorics.FiniteSum`); `RademacherConvex` 6
(`Hierarchy.List`, `Hierarchy.Operations`, `Hierarchy.CompleteField`,
`Hierarchy.HPropLattice`, `Combinatorics.FiniteSum`,
`Probability.FiniteSpace`); `RademacherLinear` 2 (`Hierarchy.Operations`,
`Measure.ExtendedReal`); `RademacherMassart` 4 (`Truncations.Core`,
`Hierarchy.Operations`, `Reals.Abs`, `Combinatorics.FiniteClosure`);
`RademacherSet` 4 (`Hierarchy.Operations`, `Reals.Order`,
`Reals.Inequalities`, `Combinatorics.FiniteSum`); `RademacherSetOps` 2
(`Hierarchy.Operations`, `Probability.FiniteSpace`); `Representativeness`
14 (`Truncations.Core`, `Hierarchy.Operations`, `Hierarchy.HPropLattice`,
`Hierarchy.Subsets`, `Measure.ExtendedReal`, `Measure.IndicatorReal`,
`Probability.LebesgueExpectation`, `Probability.IndependentSample`,
`Probability.SubGaussian`, `Probability.SampleBlock`,
`Probability.Expectation`, `Learning.SignAverage`,
`Learning.SymmetrisationBlock`, `Learning.SymmetrisationGhost`);
`SauerPolynomial` 2 (`Hierarchy.Operations`, `Hierarchy.Monoid`);
`SignAverage` 2 (`Hierarchy.Operations`, `Combinatorics.FiniteClosure`);
`SignBoundedDiff` 3 (`Hierarchy.Operations`, `Combinatorics.FiniteSum`,
`Probability.FiniteSpace`); `SignMassart` 3 (`Hierarchy.Operations`,
`Combinatorics.FiniteClosure`, `Probability.FiniteSpace`); `StackRegret` 7
(`Hierarchy.Operations`, `Reals.Derived`, `Reals.Order`,
`Reals.Inequalities`, `Reals.Abs`, `Combinatorics.FiniteSum`,
`Probability.FiniteLebesgue`); `StackRun` 2 (`Types`, `Reals.Order`);
`Symmetrisation` 13 (`Truncations.Core`, `Hierarchy.Operations`,
`Hierarchy.Orders`, `Hierarchy.HPropLattice`, `Hierarchy.Subsets`,
`Reals.MinMax`, `Measure.FiniteMeasure`, `Measure.SigmaGenerated`,
`Measure.Integral`, `Measure.ExtendedArith`, `Probability.VarianceSum`,
`Probability.SampleBlock`, `Probability.IndependentProduct`); `UCBCounts`
10 (`Hierarchy.RangeSum`, `Hierarchy.Operations`, `Hierarchy.HPropLattice`,
`Hierarchy.Subsets`, `Reals.Derived`, `Reals.Ring`, `Reals.Order`,
`Reals.Inequalities`, `Numbers.Linarith`, `Learning.ExploreCommit`);
`UCBDecomposition` 11 (`Truncations.Core`, `Hierarchy.Operations`,
`Reals.Ring`, `Reals.Order`, `Reals.Inequalities`, `Reals.Archimedean`,
`Reals.Abs`, `Combinatorics.FiniteSum`, `Combinatorics.FiniteSumRing`,
`Probability.VarianceSum`, `Probability.FiniteLebesgue`); `UCBEntry` 6
(`Truncations.Core`, `Hierarchy.RangeSum`, `Hierarchy.Operations`,
`Hierarchy.HPropLattice`, `Reals.Ring`, `Reals.Order`); `UCBGapFree` 2
(`Hierarchy.Operations`, `Probability.FiniteLebesgue`); `UCBLocal` 4
(`Types`, `Reals.Derived`, `Reals.Ring`, `Reals.Order`); `UCBRegret` 1
(`Hierarchy.Operations`); `UCBTails` 2 (`Hierarchy.HPropLattice`,
`Learning.ExploreCommit`); `VcDimension` 1 (`Hierarchy.Notations`). What
builds on them: the rest of `Learning/` and four files of `DeepLearning/`,
which rebuild whenever any module of these subtrees changes. Fix, one
batch: as S20-7's fix (`c6358ed0`), in dependency order remove each listed
import, compiling the file against the built tree after each removal and
building it with dune before the next file (an import needed only with
another removed stays); then build the library, adding an import to any
file further up that breaks, and compare the printed statements of each
edited file's theorems before and after (pitfalls, "Instance search:
missing or wrong instances").
