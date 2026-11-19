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
README's, in step (17)). Left: the check, the stable `Rle` trial and
the constructive route; a `Hint Resolve` of a lemma that takes the
hypotheses becomes `Hint Extern ... simple apply` (`auto` drops it
otherwise). Since the switch, every map row's note "no `ExcludedMiddle`" (about fifty, in
sections 2, 4, 5, 6, 14, 15, 23 and 25) is checked against its theorems'
bindings on the cuts, where `R_archimedean_field` and `Rinv` take
`ExcludedMiddle`, and each that a decision in `R` makes false is
reworded, as S25-7's fix did for section 25 (2026-11-18). The audit
lists no axiom of the reals and the Axioms paragraph of
`docs/standards/proofs.md` says so since step (17); the gap is done
when, in addition, the check and the reworded rows have landed (the
split landed in step (18)).

## Known defects, in the order the process takes them

IDs are stable ([reviewing.md](process/reviewing.md)).

**S9-15.** The partial-fractions files of section 9's rows Polynomials over
a commutative ring (b1) to (b3), landed 2026-11-17, prove general lemmas
that belong to the files of their subject, the defect class of S16-11:
`ismonicdeg_mult` (a product of monic polynomials of degrees `m` and `d` is
monic of degree `m + d`) and `deg_lt_mult_monic_r` in
`Algebra/PartialFractionsEval`, while `IsMonicDeg`,
`ismonicdeg_one` and `pcoeff_mult_monic` are in `Algebra/PolyDegree`,
section 3; `eval_npow` (`PartialFractionsDef`) and `eval_minus`
(`PartialFractions`), while `eval_plus`, `eval_mult` and `eval_const` are in
`Algebra/PolyRoots`; `npow_nonzero` (`PartialFractionsDef`) and
`decfield_inv_npow` (`PartialFractionsEval`), facts of any decidable field,
while the decidable field's lemmas (`decfield_mult_nonzero`,
`decfield_inv_unique`) are in `Hierarchy/DecField`; and
`PartialFractionsUnique.paths_of_minus`, which restates
`group_eq_of_op_inv` at polynomials. Each is used only in the file that
proves it, so the next file needing one will not find it:
`LinearAlgebra/LinearFactors.ismonicdeg_prod_linear_factor` already reproves
the product case by hand (twelve lines of coefficient rewriting, where
induction with `ismonicdeg_mult` and `ismonicdeg_linear_factor` takes two),
`LinearAlgebra/CharPoly` (line 89) unfolds `eval_minus` inline, and
`Analysis/ComplexSeries.Cnpow_neq_0` states `npow_nonzero` again for `C`,
which is a decidable field (`Complex.C_decfield`) under the same two
hypotheses.
What it costs: duplicates that grow with each file over polynomials or
fields. Builds on it: only the partial-fractions files use the stranded
lemmas. Fix, in one batch: move `ismonicdeg_mult` and
`deg_lt_mult_monic_r` to `PolyDegree` section 3, `eval_npow` and
`eval_minus` to `PolyRoots` beside `eval_mult`, and `npow_nonzero` and
`decfield_inv_npow` to `Hierarchy/DecField`, statements unchanged;
replace `paths_of_minus` by `group_eq_of_op_inv`; prove `ismonicdeg_prod_linear_factor` from
`ismonicdeg_mult`; and check whether `Cnpow_neq_0` follows from
`npow_nonzero` at `C_decfield` without changing its assumptions, replacing
its proof if so.
