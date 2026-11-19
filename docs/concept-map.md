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

**The Dedekind cuts as the reals** (owner, 2026-11-16, relayed by
another session; open since the gap "No proof through Rocq Stdlib's
`Prop`" closed on 2026-11-18). `R` becomes the type of
cuts (`Numbers/Cuts`), a definition; `Reals/Axioms` and
`Reals/Completeness` declare no axiom, and their entries leave
`audit/allowed-axioms.txt` and the allow-list of
`scripts/check_standards.py`. A theorem that needs excluded middle takes
the kernel's `ExcludedMiddle` as a hypothesis, and one that does not,
does not; no global instance of it, and no module sealing `R` behind
today's signature (the owner rejected that). Present already:
`isconstructivereals_cut` (`Numbers/CutsConstructiveReals`) and
`cuts_model` (`Numbers/CutsModel`, under `ExcludedMiddle` and
`Univalence`). Step (1), 2026-11-18: `Reals/Dedekind` gives every name
of `Reals/Axioms` and `Reals/Completeness` at `R := Cut`, with the
instance of `Cut` at which every universe is `Set` (the cuts' structure
needs it; `R` lies just above `Set`), `R` opaque to instance search, and
the inverse, the structure, its parts with the same `Hint Cut` list,
and `completeness` taking both hypotheses as instance arguments;
`Experiments/SpecEquiv` moved onto it with a section `Context`, and
`cring_paths`, `cfield_paths` and `linarith` work there. The layer
table lets `Reals/` import `Numbers/`. Step (2), 2026-11-18:
`Reals/Dedekind` is monomorphic, its operations read off the type of
`R_structure` (polymorphic ones failed under a section `Context` over
`R`), and the 13 other files of `Reals/` hold their statements in a
`Section Classical` over `ExcludedMiddle` and `Univalence`, unused while
`R` is the axioms; a trial with `Reals/Axioms` and `Reals/Completeness`
reduced to `Require Export Dedekind` compiled all of them. Step (3),
2026-11-18: the 9 files of `LinearAlgebra/` and the 233 of `Analysis/`
on `Reals/` hold their statements in the same section (a lemma's own
`` `{ExcludedMiddle} `` dropped for the section's, two instances of it
failing to unify; `Analysis/Complex`'s instances defined in the section
and declared after it). The trial showed what the axioms had hidden,
and `Reals/Dedekind` now meets it: `strip_truncations`
stripped a hypothesis `0 < e`, the cuts' order being `merely`, so `Rlt`
is a record around it (primitive projections) with the structure carried
to it by univalence; the structure is opaque, as the axiom was; and
`cbn` unfolded `x / 2` before `linarith` (`Arguments ... : simpl never`).
An elaboration whose first unification fails can go on unfolding the
transparent cut operations and run out of memory where the axioms failed
at once (`Opaque` does not stop it); such a step gets its unknowns
given explicitly (pitfall in `tactics-unification.md`; `Analysis/PowLimit`
had two). Step (4), 2026-11-18: the kernel too unfolded them first, at a
`Qed` of `Analysis/GeometricInterpolation`, and `Strategy 1000` in
`Reals/Dedekind` makes it unfold them last; with two more steps fixed
(`ExpBounds`, `IteratedLogTerm`) the trial compiles all 242 files of
`LinearAlgebra/` and `Analysis/` on `Reals/`. Opaque operations, equal to
the cuts' by a path, were the owner's call; he took them on 2026-11-18
(step (11)). Step (5), 2026-11-18: the
52 files of `Topology/`, 60 of `Complex/`, 13 of `Functional/`, 25 of
`Tensor/` and 22 of `Complexity/` on `Reals/` in the same section, and
the trial compiles all of them on the cuts (fixes: `clear - lem ua`,
top-level `Arguments` as `#[global] Arguments` inside the section, named
binders `` `{em : ExcludedMiddle} `` dropped, one qualified
`Axioms.archimedes` and one positional `@` call; pitfall in
`instances-missing.md`). Step (6), 2026-11-18: the 187 files of
`Measure/` on `Reals/` in the same section, and the calls into them
from other directories given the renamed binders (`(H := m)` for
`(H1 := m)`) or arguments by name; the trial compiles 182 of them on the
cuts (fixes: `HasTrChoice0` given by name to the Tonelli and Fubini
lemmas, a `transport` in `SimpleRep`, arguments by name). Not yet:
`ContinuousDense`, whose two lemmas fix universes of `lebesgue` at two
global levels of Reals/Dedekind (backlog), and the four files of
`Measure/` and 12 of `Fourier/` on it. Step (7), 2026-11-18: the 110
files of `StatsBook/` and the 140 of `Probability/` on `Reals/` in the
same section, and the trial compiles all of them on the cuts (fixes:
`HasTrChoice0` by name and `pose proof ismeasure_lebesgue` before the
Tonelli and limit theorems, `linarith` for an `assumption` the cuts'
universes defeat, `DensityMeasure.integral_piece_cv` through
`lebesgue_riemann` rather than a lemma that fixes `lebesgue`'s universes,
arguments by name). Step (8), 2026-11-18: the 13 files of
`Optimization/` and the 165 of `MDP/` on `Reals/` in the same section,
and the trial compiles all of them on the cuts (fixes: `clear - lem ua`
for `clear` and `clear - h ...`, `fsum_nonneg` for a rewrite with
`fsum_zero`, `SoftmaxRate`'s notation `softmax_iter` outside the section,
`is_upper_bound_pred` for a qualified `Completeness.is_upper_bound`,
arguments by name). Step (9), 2026-11-18: the 66 files of
`Statistics/`, the 41 of `Learning/` and the 65 of `DeepLearning/` on
`Reals/` in the same section; the trial compiles 167 of them on the cuts
(fixes: `clear - lem ua` throughout, arguments by name). Not yet:
`Statistics/BetaLaw`, `GammaLaw`, `GaussianLinear` and `GaussianVector`,
whose lemmas' statements fix universes at different global levels of
`Reals/Dedekind`, as `ContinuousDense`'s do (backlog), and `MLENormal` on
them. Step (10), 2026-11-18: the 173 files of `Differential/` on
`Reals/` in the same section, and the trial compiles all of them on the
cuts (fixes: two `Example`s whose `Build_HProp`s differ in the order's
proof of being a proposition, closed by `path_ishprop`; a `transport`
along `clamp_dist` in `StokesBoxOn` that ran out of memory, made a
`pose proof` and a rewrite; arguments by name). Step (11), 2026-11-18,
by the owner's decision of that day (docs/process/decisions.md):
`R0`, `R1`, `Rplus`, `Rmult` and `Ropp` are opaque constants, read off
an opaque pair with its path to the cuts' operations (`path_R0` ...
`path_Ropp`), and the structure is carried along it; `Rinv` is
unchanged, since it takes excluded middle. The trial over every ready
file (3,230) compiles on the cuts, `Statistics/MLENormal` with an
instance given by hand. Opacity did not remove the out-of-memory
elaboration of `Analysis/PowLimit` (backlog). The owner's answer on
sections, 2026-11-18 (docs/process/decisions.md): "Per theorem,
strictly". The `Section Classical` of steps (1)-(10) is replaced by a
binding on each theorem that needs excluded middle, directory by
directory, as further steps; a theorem that needs only `Univalence`
takes only that, and `Fourier/` is made ready the same way.
Step (12), 2026-11-18: `bound` and `completeness` of `Reals/Dedekind`
are universe polymorphic, as the axioms were (`completeness` opaque, so
its proof's universes stay private); monomorphic, they had fixed every
predicate's universe at one global level. The trial then compiles 22
of the 23 files of `Measure/` and `Statistics/` that steps (6) and (9)
held back or that rest on those, 3,251 files in all
(`BetaLaw` and `GammaLaw` with `measurable_real_scal` given by hand,
search for it running out of memory). Not yet:
`Measure/ShearedPlaneLimit`, whose local lemmas' statements fix levels of
`lebesgue` that `ShearedPlane`'s relevel lemmas do not reach (backlog).
Step (13), 2026-11-18: 33 of the 40 files of `Fourier/` bind
`` `{lem : ExcludedMiddle} `{ua : Univalence} `` per theorem, each
declaration taking what a trial over a `Section Classical` discharged to
it on the cuts (all but 15, on `nat` indices, take both); the anonymous
binders of their sections' `Context`s are gone, except in the five
sections whose `Context` names a classical definition (`periodic`,
`continuity_pt`, `IsLp circle_measure`, `pi`: `Fejer`, `Periodic`,
`PeriodicExtend`, `PartialSums`, `Parseval`), which bind both by name,
pending the owner's question on inner sections. The trial compiles the
33 on the cuts (fixes: `Transform`'s and `Inversion`'s unknowns given,
pitfall in `tactics-unification.md`). Not yet: `GaussL2`, which a
universe pin stops as it stops `ShearedPlaneLimit`, the four
`Plancherel` files on it, and `GaussL1` and `InversionAE` on
`ShearedPlaneLimit` (backlog). Step (14), 2026-11-18: `Reals/Model`
binds both per theorem, each of its four declarations using both on the
cuts, and compiles there. Step (15), 2026-11-18:
`Measure/ShearedPlaneLimit` compiles on the cuts, its theorem's
`IsIntegrable` passed to `section_cv` through `integrable_relevel`
(`Measure/ShearedPlane`: a dilation read at one choice binder's levels,
then a translation by `0` giving the output at another's, so the
input's and output's levels of `lebesgue` are independent), with
`choice_lift` (moved to `Measure/ShearedPlane` from `Fourier/GaussL2`)
lowering the choice to the level the output needs; `Fourier/GaussL1`
and `Fourier/InversionAE` bind both per theorem (every declaration
names `lebesgue`) and compile there, `InversionAE`'s
`fourier_inversion_aux` passing its instances through the same lemma.
Step (16), 2026-11-18: `Fourier/GaussL2` compiles on the cuts, its
notation `ll` building the `IsLp` inline from `islp_two_of_square` and
`integrable_relevel` (a lemma's statement would fix its levels), and
`GaussL2`, `Plancherel`, `PlancherelDamped`, `PlancherelL2` and
`PlancherelLimit` bind both per theorem (all but `PlancherelLimit`'s
`pair_path`, which takes neither, by the trial) and compile there:
every file on `Reals/Axioms` now compiles on the cuts.
Step (17), 2026-11-18: the switch. `Reals/Axioms` and
`Reals/Completeness` declare nothing and re-export `Reals/Dedekind`;
the ten `R` entries left `audit/allowed-axioms.txt` and the assumption
audit's groups, the allow-list of `scripts/check_standards.py` is
empty, and the 55 names `scripts/duplicate_names.txt` listed for the
two copies are gone. The whole library (3,295 files) compiles on the
cuts, and the audit's 4,425 theorems rest only on the kernel's axioms
(2,655 on excluded middle, 2,821 on univalence).
Step (18), 2026-11-18: the split of `Reals/Dedekind`. Constructive:
the commutative ring, the strict order, the ordered and strictly
ordered ring (a new `Hierarchy/LtOrEqOrderedRing`: a constructive
ordered field is a strictly ordered ring under "`<` or `=`"),
`R1_neq_R0`, the ring and order laws, `INR_add` and `archimedes` take
at most `Univalence`, `Rlt_trans` and `Rlt_irrefl` nothing. Classical:
`Rinv`, the decidable, ordered and Archimedean field, `Rlt_trichotomy`
and `completeness` take both, built over the constructive instances,
each instance defined as a projection of the one above it as on the
axioms (pitfall in `tactics-unification.md`; one file,
`Probability/PairAverage`, given the instance by name). Tried in a
scratch copy first; the audit's theorems on excluded middle went from
2,655 to 2,577 of 4,425, on univalence unchanged at 2,821 (backlog,
with the command). The stable `Rle` was not tried (backlog).
Step (19), 2026-11-18: the check of item 3 of the split request.
`scripts/check_assumptions.py` fails a theorem whose assumptions name
`ExcludedMiddle.ExcludedMiddle` but not `ExcludedMiddle.LEM`, unless
`audit/lem-exceptions.txt` lists it with a reason, and fails an entry
there that names no such theorem; fixtures in
`scripts/test_check_assumptions.py`. Of 4,425 theorems it found two,
`MDP/PmfExpectation`'s `pmf_expect_ret` and `pmf_expect_bind`, both
listed: their statements name `pmf_ret` and `pmf_bind`, which use
excluded middle (`pmf_ret` through `Rlt_0_1`, proved by trichotomy),
while their proofs do not, and `Print Assumptions` follows the proof
term only. The per-theorem binders of `Fourier/` all use it.
Step (20), 2026-11-18: the constructive route's plan,
`docs/plans/reals-constructive-route.md`, with the addendum's counts
from a new `scripts/lem_conclusions.py`: of 2,575 theorems using
excluded middle, 949 conclude a stable statement, but 2,378 use it in
their statement, through 1,059 distinct classical definitions (`Rinv`
415, `Rabs` 406, `measurable_R` 394, which rests on `Rabs` through
`Rdist`), so stable goals alone free at most 197. Pieces: the stable
`Rle` trial; classical proofs of constructive facts (`Rlt_0_1`);
`Rabs`, `Rmax`, `Rmin` from the cuts' maximum; division by an apart
element; `linarith` on stable goals; the measures later.
Step (21), 2026-11-19: piece 0, the scratch trial of a stable `Rle`
(`cut_le`, read off the cuts' structure), recorded in the plan's
section "Piece 0: the trial". Of the 1,433 files that depend on
`Reals/Dedekind`, 90 needed a change (157 lines), almost all by a
scripted rewrite of three kinds (a split of `x ≤ y` by excluded
middle, `inl`/`inr` into ≤, hypothesis names); 4 needed more (the
`RealsModel` record fixes "`<` or `=`"; two unification failures that
the new instance chain causes; a `linarith` after `cbn in *`). The
strictly ordered ring at a stable `≤` needs Markov's principle, so it
takes excluded middle and the constructive layer would carry a
pseudo-ordered ring instead. No theorem is freed by the change alone;
4 more take excluded middle. Per the addendum, `Rle` stays and the
owner is asked (backlog, 2026-11-19).
Step (22), 2026-11-19: piece 1, first part. Instance search under an
`ExcludedMiddle` in context reached the strictly ordered ring through
`R_archimedean_field`; a second `Hint Cut` stops it, with the
constructive monoids, group, order laws and `Rle_ishprop` as instances
of `Reals/Dedekind`, and `Rlt_0_1` from the constructive ring. Theorems
taking excluded middle 2,577 → 2,537; `audit/lem-exceptions.txt` is
empty. Counts and the 10 lemmas of `Reals/` still proved by trichotomy
in the plan's section "Piece 1, first part".
Step (23), 2026-11-19: piece 1, second part. `Reals/Dedekind` gives
`Rmult_pos_apart` (a positive product's first factor is apart from 0)
and `Rpos_inverse`, with at most `Univalence`; from them
`Inequalities.Rmult_lt_reg_l`, `Rmult_le_reg_l`, `Rmult_le_reg_r`, the
new `Rmult_eq_reg_l`, and `AbsTriangle.sqr_lt_compat` and
`lt_of_sqr_lt` are constructive. Theorems taking excluded middle
2,537 → 2,536; counts in the plan's section "Piece 1, second part".
Step (24), 2026-11-19: piece 3's measurement
(`lem_conclusions.py --divisors`): of the 407 statements that apply
`R_inv`, 128 divide only by evidently positive divisors, and 7 of them
name no other classical definition. Pieces 2–4 gain little before
piece 0; the owner is asked (backlog, 2026-11-19).
Owner decisions, 2026-11-19 (docs/process/decisions.md, "pause the
constructive route"): the route pauses after piece 1, its plan marked
paused with its final counts; `Rle` stays "`<` or `=`", so the trial's
three questions need no answer; every remaining `Section Classical`
block is dissolved now into per-theorem bindings, batched as sessions
judge, guarded by step (19)'s check; and a scratch trial gives
`path_cut` (`Numbers/Cuts`) a propositional-extensionality class
`PropExt` (with an instance from `Univalence`) and `Funext` in place of
`Univalence`, with counts before and after, landed if mechanical and
otherwise recorded in the backlog for the owner.
Step (25), 2026-11-19: the first of the dissolved sections. The 103
files of `StatsBook/` whose only section is `Section Classical`, with
its one `Context`, bind per declaration what the section discharged to
it (read from `About`'s `Arguments` before the change; `About` before
and after agrees on all 331 statements): 200 take both hypotheses, 79
only `Univalence`, 52 neither; 44 files drop the `ExcludedMiddle`
import they no longer use. 1,286 files still hold a `Section
Classical`; 186 more are as simple (Analysis 99, Complex 16,
DeepLearning 14, Complexity 12, Reals 12, Measure 12, and a few
elsewhere), and the rest have inner sections whose `Context` needs the
hypotheses.
Step (26), 2026-11-19: the `PropExt` trial, landed for the cuts of
`Numbers/` only (`Hierarchy/PropExt`); `Reals/Dedekind` keeps
`Univalence`, and what broke there went to the owner (answered: step (28)).
Step (27), 2026-11-19: the simple sections outside `Analysis/`,
`Reals/` and `Measure/` dissolved as in step (25): 62 files (`Complex/`,
`DeepLearning/`, `Complexity/`, `Probability/`, `MDP/`, `Differential/`,
`Learning/`, `Tensor/`, `Topology/`, `Experiments/`, `Optimization/`),
each declaration binding what `About` showed the section discharged to
it (of 650: 478 both, 69 only `Univalence`, 103 neither). `About` before
and after agrees on every one but `Tensor/VectorBackprop`'s eliminator
`vexpr_rect`, which now takes the two as parameters, explicitly, as an
eliminator does; `Build_Density` and `VectorBackprop`'s constructors
keep them implicit by an `Arguments` line. Left as simple: `Analysis/`
99, `Reals/` 12, `Measure/` 12.
Step (28), 2026-11-19, by the owner's decision of that day
(docs/process/decisions.md, "unwind the `PropExt` trial"): step (26)
undone, the cuts of `Numbers/` on `Univalence` again and
`Hierarchy/PropExt` removed; the finding is in
`docs/plans/reals-constructive-route.md`.
Step (29), 2026-11-19: the simple sections of `Reals/` (12 files) and
`Measure/` (12) dissolved as in step (27), in one batch so the library
rebuilt once: of 365 declarations, 242 bind both hypotheses, 90 only
`Univalence`, 1 only `ExcludedMiddle` (`Measure/Borel`'s `borel_closed`)
and 32 neither; `About` before and after agrees on every one.
`Reals/Sum` drops its `ExcludedMiddle` import. Left as simple:
`Analysis/` 99.
Step (30), 2026-11-19: the last simple sections, the 99 of `Analysis/`,
dissolved likewise: of 1,100 declarations, 845 bind both hypotheses,
111 only `Univalence` and 144 neither; `About` before and after agrees on
every one and on the records `ExpModel` and `LnModel` (neither takes the
hypotheses); 3 files drop the `ExcludedMiddle` import. 1,100 files still
hold a `Section Classical`, each with an inner section; in 88 of them
(`Analysis/` 49, `Complex/` 28, `Measure/` 7, others 4) the only `Context`
is the hypotheses', the inner sections declaring none.
Step (31), 2026-11-19: those 88 dissolved likewise, the inner sections
left in place: of 899 declarations, 855 bind both hypotheses, 14 only
`Univalence` and 30 neither; `About` before and after agrees on every one
but `Analysis/GammaChordBounds`' `gamma_ext_lower` and `gamma_ext_upper`,
whose section `Let`s became local definitions in their proofs, so each
has fewer universes and the same statement. `Measure/VecSigma`'s
`@is_vec_cylinder n` became `@is_vec_cylinder _ _ n`. 1,012 files still
hold a `Section Classical` with inner sections; in 5 of them (two inner
sections each) the only `Context` is still the hypotheses'.
Step (32), 2026-11-19: those 5 dissolved likewise, and both blocks of
`Reals/Positivity`, whose Examples took the inner section's variables and
now bind each the ones they use, in the order the section gave them: of
62 declarations, 51 bind both hypotheses, 7 only `Univalence`, 3 only
`ExcludedMiddle` and 1 neither; `About` before and after agrees on every
one but 9 of `Positivity`'s Examples, which no longer take the universe
the section's `P : nat -> Type` gave them all. 1,006 files still hold a
`Section Classical`; in each, an inner section has a `Context` of its
own, which, kept in the inner section, would come before the hypotheses
in the declarations' arguments, where it now comes after.
Step (33), 2026-11-19: the inner sections' `Context`s moved onto the
declarations too, in the section's order after the hypotheses, so that
`About` is unchanged: in 184 files whose inner sections hold only
`Context`s and declarations (`Analysis/` 50, `Differential/` 39,
`Probability/` 13, `DeepLearning/` 12, `Measure/` 11, `Tensor/` 11, others
58), each declaration binds the hypotheses and the section variables
`About`'s `Arguments` line showed it took, a section's own anonymous
instance named as there (`` `{H : Funext} ``), and each later use inside the
section applies it to the explicit ones (1,367 uses). Of 1,991
declarations, 1,308 bind both hypotheses, 252 only `Univalence`, 13 only
`ExcludedMiddle` and 418 neither; 1,113 bind section variables. `About`
before and after agrees on every one up to universes (256 have fewer, 6
more); 6 files drop the `ExcludedMiddle` import. Left for later: 822
files, among them 6 whose `About` changed under this method (an anonymous
generalized binder, pitfall in `universes-diagnosis.md`), 169 that failed
to compile under it (the commonest errors: "Unbound and ungeneralizable
variable" in a generalized binder, "The reference ... was not found",
and a missing `HasTrChoice 0 nat` instance), and those with inner
`Let`s, `Fixpoint`s, `Notation`s, instances or nested sections.
Step (34), 2026-11-19: the same in 58 more files (`Probability/` 18,
`Differential/` 14, `Statistics/` 9, `Learning/` 7, `Topology/` 5, `MDP/` 4,
`Analysis/` 1), an anonymous generalized section binder now moved with
each variable it generates named as `About` named it
(`` {H : Measurable X} `{H0 : !IsSigmaAlgebra X} ``; pitfall in
`universes-diagnosis.md`), 439 uses inside the sections applied. Of 441
declarations, 370 bind both hypotheses, 31 only `Univalence`, 5 only
`ExcludedMiddle` and 35 neither; 336 bind section variables; `About`
before and after agrees on every one up to universes (284 have fewer).
Left: 764 files; of the 175 this step rewrote, 81 failed to compile, 6
compiled with `About`'s generated names changed, and 30 (29 of `Measure/`,
`Probability/Independence`) compiled but, with fewer universes, broke
`Fourier/PlancherelL2` and `Probability/QuotientDensity` downstream; all
117 were restored.
Step (35), 2026-11-19, by the owner's decision of that day (later;
docs/process/decisions.md, "narrow the dissolving of sections"): the
moves of steps (33) and (34) reverted in 145 of their 242 files, each
now its version before the step with only the classical block removed
and `lem` and `ua` bound on each declaration that took them, read from
`About`; inner sections and their `Context`s stay, so a declaration of
an inner section takes its section variables before `lem` and `ua`.
Counted by re-running the step's method on each file's earlier version
(Statistics/TDensity not countable so): before, 242 files, 1,442
declarations binding section variables, 1,780 uses made explicit; after,
97 files (96 counted), 603 and 888: those that failed to compile under
the rule, most because an inner `Context` names a definition that takes
the hypotheses (the decision's exception, not yet applied), and three
whose callers broke (`MDP/PmfExpectation`, `PmfSeries`,
`StationaryNorm`); three other callers fixed by giving an
explicit argument (pitfall in `instances-missing.md`). Left: those 97
and the 764 files with a `Section Classical`, by the new rule.
Step (36), 2026-11-19, by that rule: in 205 of those 764 files (`Measure/`
42, `MDP/` 33, `Topology/` 26, `DeepLearning/` 21, `Differential/` 20,
`Statistics/` 15, others 48) the classical block removed and each
declaration that took `lem` or `ua` binding them itself (1,891 both, 315
only `Univalence`, 20 only `ExcludedMiddle`, 506 neither); inner
sections, their `Context`s, `Local Notation`s and `Let`s stay. Fourteen
callers in other files given their arguments in the new order (`@foo X
... _ _`, `rewrite (foo _)`; pitfall in `instances-missing.md`). Left:
559 files, those whose inner `Context` names a definition that takes the
hypotheses (the exception, to be applied), those with a `Variables`
command or a `Record` or `Class` that takes the hypotheses, and five
whose callers broke (`Probability/BinomialMoments`, `MDP/StochasticPolicy`,
`Learning/StackRun`, `Measure/MeasureAgree`, `Measure/SequenceSigma`).
Step (37), 2026-11-19, the decision's exception: in 118 of those 559
files (`Measure/` 45, `Probability/` 26, `Differential/` 13,
`Statistics/` 13, `MDP/` 12, others 9) the classical block removed, and
each inner `Context` that names a definition taking the hypotheses
(found by `About` on its identifiers), with any later `Context` of its
section naming its variables, moved onto that section's declarations
with `lem` and `ua` (173 `Context`s; 798 declarations take their
variables, 1,213 uses inside those sections given them); every other
inner `Context` stays. Of the files' declarations, 959 bind both
hypotheses, 78 only `Univalence`, 2 only `ExcludedMiddle`, 155 neither.
Put back: 40 that failed to compile, each at a step of a proof (not yet
examined one by one; `Probability/SampleSwap` among them keeps only one
call given its explicit arguments in the new order),
`Measure/WithDensity` (its build was killed for memory), and `Measure/DerivableIntegral` and
`Measure/CaratheodoryMeasure`, whose moved `{X : Type}` or
`` `{HasTrChoice 0 nat} `` gave each lemma its own universe and broke
unchanged callers (pitfall in `universes-measures.md`). Left: 441 files
with a `Section Classical`; of the 557 the step examined, 307 were not
rewritten (a `Local Notation` or `Let` naming a moved variable 183, a
moved `Context` in a nested section 58, an anonymous binder kept before
a moved one 31, a `Record` or `Class` taking the hypotheses 20, other
15) and 89 had no `Context` flagged; two have a `Variables` command.
Step (38), 2026-11-19, the exception by binder: in 81 of those 441
files (`Differential/` 32, `Measure/` 20, `Probability/` 13, `MDP/` 7,
others 9) the classical block removed, and of each inner `Context` only
the binders whose type names a definition taking the hypotheses, with the
later binders of the section naming their variables, moved onto the
section's declarations with `lem` and `ua` (114 binder groups; 541
declarations take them, 642 uses inside those sections given them); the
rest of each `Context` stays, so a `Local Notation` over a variable such
as `P` still works. Of the files' declarations, 922 bind both
hypotheses, 72 only `Univalence`, 8 only `ExcludedMiddle`, 89 neither.
45 calls in 25 other files given their arguments in the new order
(kept section variables first, then `lem`, `ua` and the moved binders),
read from each declaration's arguments before the change. Put back: 118
files that failed to compile (several in chains in `MDP/`: Jaakkola,
Tsitsiklis, sample complexity), and `Measure/DerivableIntegral` and
`Measure/CaratheodoryMeasure`, which again broke callers by universes. Left: 360
files with a `Section Classical`; of the 439 the step examined, 147 were
not rewritten (a moved binder in a nested section 57, a `Local
Notation` or `Let` naming a moved variable 44, a `Record` or `Class`
taking the hypotheses 20, a section variable not matched to `About` 15,
other 11) and 91 had no binder flagged.
Step (39), 2026-11-19, the decision's item 2 on the 97 files step (35)
left: each file's version before step (33) or (34) (with the later
caller fixes in three of them), transformed as in step (38), and where
an inner `Context` still failed at its own line for want of an instance
that takes the hypotheses (`Measurable R` under `IsMeasurableMap`,
`Funext` under `IsC1DiffeoOn`, `lem` under `Rdist`, `is_open`,
`continuity_pt`, `cont3_at`, `ln`), that whole `Context` moved too. 67
files rewritten (`Differential/` 20, `Probability/` 16, `Analysis/` 11,
others 20): 202 binder groups moved, 264 declarations take them, 302
uses given them; of the files' declarations 483 bind both hypotheses, 76
only `Univalence`, 2 only `ExcludedMiddle`, 63 neither. 26 more files
come out of the same transformation with their present text unchanged:
every inner `Context` in them names such a definition, so the move of
step (33) or (34) is what the exception asks. 18 uses in 11 other files
given an explicit argument (`rewrite (dot_loss_grad _)`,
`(pmf_expect_sum_range _)`, `(chain_expect_minus _)`; pitfall in
`instances-missing.md`). Counted by step (35)'s method: before, 96 files
counted, 603 declarations binding section variables, 888 uses made
explicit; after, 4 files left as steps (33) and (34) made them, 35 and
27 (`MDP/PmfExpectation` and `MDP/PmfVariance`, whose lemmas, once
bound per declaration, leave an instance goal at `rewrite` in a chain of
unchanged `MDP/` callers; `MDP/TsitsiklisLemma3` and
`Differential/DeRhamPullback`, whose own later sections call a moved
lemma in the old order), and the 26 files the exception keeps, 128 and
235 (25 counted; `Statistics/TDensity` is not countable so).
Step (40), 2026-11-19, item 1 with the exception, on the 359 files with
a `Section Classical` (all but `Measure/DerivableIntegral` and
`Measure/CaratheodoryMeasure`): as in step (38), and, as in step (39),
an inner `Context` that failed at its own line for want of an instance
taking the hypotheses moved whole (23 of the files landed needed it).
29 files rewritten (`Probability/` 7, `Differential/` 5, `MDP/` 4,
others 13): 193 binder groups moved, 178 declarations take them, 282
uses given them; of the files' declarations 313 bind both hypotheses,
18 only `Univalence`, 2 only `ExcludedMiddle`, 59 neither. 12 uses in 7
other files given their arguments in the new order. Not rewritten: 151
the script skips (a moved binder in a nested section 57, a `Local
Notation` or `Let` naming a moved variable 44, a `Record` or `Class`
taking the hypotheses 26, a section variable not matched to `About` 15,
an `Existing Instance` of a moved declaration 7, other 2), and 176
that did not compile so: a `Let` whose body needs the hypotheses (a
section without them cannot hold it), a later section calling a moved
lemma in the old order, chains of `MDP/` files (Jaakkola, Tsitsiklis,
Q-learning) each failing at its own `Context`, and the files whose
lemmas, once bound per declaration, leave an instance goal at `rewrite`
in unchanged callers (`Probability/BinomialMoments`, `WeakLaw`,
`MDP/StochasticPolicy`, `Learning/StackRun`). Left: 332 files with a
`Section Classical`.
Step (41), 2026-11-19, the same rule on those 332 files less the two
above, with the moves refined to the binder: each file compiled alone,
and where an inner `Context` failed at its own line only the binder
group the error's environment points at moved, not the whole `Context`
(67 of the files landed needed it); a `Let` whose body needs the
hypotheses binds those its error names (20 in 16 files); a file's own
later uses of a moved lemma given their arguments in the new order (23).
88 files rewritten (`MDP/` 34, `Differential/` 10, `Probability/` 9,
`Learning/` 9, others 26): 328 binder groups moved, 345 declarations
take them, 375 uses given them; of the files' declarations 744 bind
both hypotheses, 83 only `Univalence`, 84 neither. 139 uses in other
files given their arguments in the new order, 17 rewrites in 5 files
given the explicit arguments before the hypotheses. Put back: 7 files
whose callers apply their lemmas positionally through a `Local
Notation` or a `refine` whose holes change order (`Analysis/DermanSacks`,
`DermanSacksCore`, `Complexity/AkraBazziPerturbedSteps`,
`Probability/QuotientMap`, `MDP/DvoretzkyExtended`,
`JaakkolaUnbounded`, `TsitsiklisMomentBound`), and 2 by universes
(`Differential/DiffeoOpen`, `DiffeoOpenEq`). Not rewritten otherwise:
174 the script skips (a moved binder in a nested section 69, a `Local
Notation` naming a moved variable 47, a `Record` or `Class` taking the
hypotheses 24, other 34), 3 the script cannot read (`Variables`), and
56 that do not compile alone. Left: 244
files with a `Section Classical`.
Step (42), 2026-11-19, as step (41) with the script extended to nested
sections (a declaration in an inner section takes the enclosing
sections' variables first, as `About` gives them), on the 233 files
left less the nine put back in step (41): 32 files rewritten, all of
them skipped before for a nested section (`Probability/` 10,
`Statistics/` 4, `Measure/` 4, others 14); 104 binder groups moved, 185
declarations take them, 188 uses given them; of the files'
declarations 347 bind both hypotheses, 21 only `Univalence`, 3 only
`ExcludedMiddle`, 23 neither; 20 uses in 17 other files given their
arguments in the new order. Not rewritten: 122 the script skips (a
`Local Notation` naming a moved variable 55, a `Record` or `Class`
taking the hypotheses 26, an `Existing Instance` of a moved declaration
8, other 33), 3 it cannot read, and 76 that do not compile alone (20 of
them nested, each at a different proof step). Left: 212 files with a
`Section Classical`.
Step (43), 2026-11-19, as step (42) with one more rewrite: a `Local
Notation` naming a moved binder takes the moved binders it names as
leading parameters, and its uses in the section pass them. Run on the
55 files skipped for such a notation: 34 rewritten (`MDP/` 15,
`Differential/` 14, others 5), with 68 notations given parameters and
145 binder groups moved; 23 other files given arguments in the new
order, three of them by hand (bullets after a `refine` reordered in
`Analysis/BetaHalfLine` and `BetaWallis`; a call with a named argument
in `MDP/TsitsiklisTruncation`). Not rewritten: 16 that do not compile
alone and 5 the script still skips (3 notations with parameters the
rewrite does not settle in `MDP/OptimalVarianceBound`, `RuleLossBound`
and `SampleBudgetPolicyIteration`, a `Context` naming a section
declaration, a section variable not matched). Left: 178 files with a
`Section Classical`.
Step (44), 2026-11-19, the seven files step (41) put back for their
callers, rewritten as in step (43): six rewritten
(`Analysis/DermanSacks`, `DermanSacksCore`,
`Complexity/AkraBazziPerturbedSteps`, `Probability/QuotientMap`,
`MDP/JaakkolaUnbounded`, `TsitsiklisMomentBound`), 47 binder groups
moved; their callers fixed by hand in four files (the `Local Notation
steps` of `Complexity/AkraBazziPerturbed` given the new order and `_` for
the hypotheses, bullets after a `refine` reordered in
`Analysis/DermanSacks`, calls reordered in `Statistics/TDensity`,
`MDP/JaakkolaEventually` and `TsitsiklisCombined`).
`MDP/DvoretzkyExtended` is left: two of its `Context`s have the same
binders, and the script cannot tell which an error names. Left: 172
files with a `Section Classical`.
Steps (45)–(48), 2026-11-19: files whose rewrite fails at one step,
fixed by hand with their callers (each commit lists them). Step (49),
2026-11-19: ten more (`Probability/McDiarmidSharp`, `Hoeffding`,
`LindebergBound`, `LevyUpward`, `Statistics/DensityVersion`,
`NeymanPearsonLaws`, `MDP/BanditRegret`, `ChainCondExp`,
`Measure/MeasurableReal`, `Topology/CompleteTotallyBounded`), with
the calls in 39 other files given the new order. Left: 110 files with a
`Section Classical`.
Step (50), 2026-11-19: nine more (`Statistics/QuantileLaw`,
`Probability/UniformDensity`, `BernsteinInequality`, `SquareMartingale`,
`EtemadiNonneg`, `MartingaleConvergence`, `Measure/LebesgueContinuous`,
`CondExpPosFactor`, `CondExpTower`), with the calls in 8 other files
given the new order. Left: 101 files with a `Section Classical`.
Step (51), 2026-11-19: nine more (`Differential/Hadamard`, `SmoothMap`,
`MeanValueCurve`, `Learning/UCBCounts`, `ETCEntry`, `GhostSignAverage`,
`MDP/BanditPotential`, `BanditRegretWeight`, `Probability/DoobProcess`),
with the calls in 12 other files given the new order. Left: 92 files
with a `Section Classical`.
Step (52), 2026-11-19: six more (`Differential/StokesHalfReading`,
`HalfAtlasExtDeriv`, `ManifoldCylinderOp`, `SecondVariation`,
`Measure/CondExpOrder`, `LpTelescope`), with the calls in 2 other
files given the new order. Left: 86 files with a `Section Classical`.
Step (53), 2026-11-19: four more, the chain that ends in
`td_chain_converges` (`MDP/LinearTDChainBound`, `LinearTDChainSets`,
`LinearTDChainShift`, `LinearTDChainConverge`), with `hst`,
`IsProbabilityMeasure`, `hs`, `hmk` and `hsmall` on the declarations as
in `LinearTDChainNoise`, and the calls in 2 other files given the new
order. Left: 82 files with a `Section Classical`.
Owner request, 2026-11-18 (docs/process/decisions.md, "split the
reals' structure"): finish the switch first, then split `Reals/Dedekind`
into a constructive layer (ring, strict order, apartness, Archimedean
property, at most `Univalence`) and a classical one (decided order,
total `Rinv`, `completeness`, `R_archimedean_field`), then a check in
`scripts/check_assumptions.py` that a theorem taking `ExcludedMiddle`
uses `LEM`, with counts before and after; the `Section Classical`
blocks stay until the owner answers a backlog question on inner
sections. Order of what is left, by that request: finish the switch
(below), then the split, then the check, then the counts and the owner's
question in the backlog. Owner decisions, 2026-11-18 late
(docs/process/decisions.md, "the route for the reals" and its addendum
"stable goals"): the split goes ahead whatever the count, tried in a
scratch copy first, with a stable `Rle` tried in the same trial (kept
as it is, and the owner asked, if it breaks more than a mechanical
rewrite fixes); counts of theorems taking `ExcludedMiddle` and
`Univalence` before and after, with the command; then a constructive
route planned in `docs/plans/`, assessing stable goals first; every
`Section Classical` block dissolved into per-theorem bindings, file by
file as the route reaches it; the stale "no `ExcludedMiddle`" rows and
`README.md` lines 36–39 reworded within the gap's batches (the
README's, in step (17)). Left, by the owner's decisions of 2026-11-19:
the `Section Classical` blocks dissolved into per-theorem bindings (the
`PropExt` trial was undone in step (28)); the constructive route (step (20)) is paused after
piece 1 (the check landed in step (19)); a `Hint Resolve` of a lemma that takes the
hypotheses becomes `Hint Extern ... simple apply` (`auto` drops it
otherwise). Since the switch, every map row's note "no `ExcludedMiddle`" (about fifty, in
sections 2, 4, 5, 6, 14, 15, 23 and 25) is checked against its theorems'
bindings on the cuts, where `R_archimedean_field` and `Rinv` take
`ExcludedMiddle`, and each that a decision in `R` makes false is
reworded, as S25-7's fix did for section 25 (2026-11-18). The audit
lists no axiom of the reals and the Axioms paragraph of
`docs/standards/proofs.md` says so since step (17); the gap is done
when, in addition, the reworded rows have landed (the split landed in
step (18), the check in step (19)).

## Known defects, in the order the process takes them

IDs are stable ([reviewing.md](process/reviewing.md)).

**S26-12.** The entry "The Dedekind cuts as the reals" under "Open foundation gaps"
is a log of its steps (1) to (53), each with its date, files and counts, about 38,000
characters and most of this file, rather than the gap's goal, its current state and
what is left, as the map's preamble and the owner's decision of 2026-11-19 (later),
"reviews detect history in the concept map's shared entries", ask. Its last count,
"Left: 82 files with a `Section Classical`", is stale (78 today). What is left is
spread over its last paragraph and omits one item: besides the `Section Classical`
blocks, 32 files bind `lem` or `ua` in the `Context` of another section (five in
`Fourier/`: `Fejer`, `Parseval`, `PartialSums`, `Periodic`, `PeriodicExtend`; step
(13) left them for the owner's question on inner sections, which the decision of
2026-11-19 (later), "narrow the dissolving of sections", item 1, answered: the
classical binders move onto the declarations, with the `Context` only when it names
a definition taking them). Found by the review of section 26 on 2026-11-19.

What fixing it gains: planning reads this file every session, and the entry is most
of it. What builds on it: every step of the gap reads the entry. Fix: one batch,
rewriting the entry to its goal, its state and what is left, each "left" item with
the command that counts it (`grep -l 'Section Classical'` over `git ls-files
'theories/*.v'`, and the same for a `Context` naming `ExcludedMiddle`), and the
condition for closing; history stays in the commit messages. Each trap the entry
records (an elaboration that unfolds the cut operations and runs out of memory, a
`Hint Resolve` of a lemma taking the hypotheses, `strip_truncations` on `Rlt`, the
script copies' stale calls) goes to its pitfalls file if it is not there already.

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
