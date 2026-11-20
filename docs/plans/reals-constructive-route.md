# The constructive route for the reals

The plan the owner asked for on 2026-11-18 ([decisions.md](../process/decisions.md),
"the route for the reals", item 3, and its addendum "stable goals before
rewrites"): take excluded middle off the theorems over the reals that
do not need it, piece by piece, each piece with a rough cost, ordered by
how many theorems it frees, measured as the work goes. It is step (20)
of the foundation gap "The Dedekind cuts as the reals"
([concept map](../concept-map.md), "Open foundation gaps").

**Closed** (owner, 2026-11-20): analysis over the reals is classical
by design, with constructive islands
([proofs.md](../standards/proofs.md), "Analysis over the reals is
classical by design"). The measurements below are kept. The route
reopens only on a new fact: a mapped subject whose sources are
constructive analysis over `R`; a reader outside the project who asks;
or a change in Coq-HoTT that removes a measured cost.

**Paused after piece 1** (owner, 2026-11-19), before it was closed.
Analysis stays classical, with excluded middle stated per
theorem, and `Rle` stays "`<` or `=`", so the trial's three questions
(piece 0) need no answer. The measurements that decided it: `Rabs` and
`Rinv` together free at most 94 theorems directly; division by a
positive element frees at most 7 of the 407 statements that apply
`R_inv` (piece 3); `linarith` on stable goals at most 9 (piece 4); the
stable `Rle` none by itself. Final counts, at `6d1d2a26` after
`make verify`, by `python3 scripts/lem_conclusions.py`: of 4,425 audited
theorems, 2,536 use excluded middle (2,577 at `87f0a76c`), 924 of them
with a stable conclusion, 29 of those with a statement that does not
use it; univalence on 2,821. The check that excluded middle is used
(step (19)) stays. To take the route up again, start from "Piece 0:
the trial" and "Piece 3, the measurement" below.

## The counts, 2026-11-18 (at `87f0a76c`)

Commands, after `make verify` (which writes the audit's output):
`python3 scripts/lem_conclusions.py` for the table below,
`--heads` for the definitions, `--list` for every theorem with its kind.
The script takes each audited `Theorem` that reaches
`ExcludedMiddle.LEM` and reads its type, as `Check` prints it with
implicit arguments; `make verify`'s own summary gives the totals.

Of 4,425 audited theorems, 2,577 take excluded middle and 2,575 use it
(the two others are the exceptions of `audit/lem-exceptions.txt`);
2,821 take univalence. By the kind of conclusion, with how many of each
have a statement that itself uses excluded middle (a classical
definition applied in it) and how many use it in the proof alone:

| Conclusion | Theorems | Statement uses it | Proof only |
| --- | --- | --- | --- |
| `=` in `R` | 493 | 473 | 20 |
| `≤` in `R` | 429 | 411 | 18 |
| `=` between functions into `R` | 19 | 19 | 0 |
| a negation | 8 | 8 | 0 |
| **stable, together** | **949** | **911** | **38** |
| an existence (sigma or truncation) | 372 | 323 | 49 |
| `=` in another type | 319 | 309 | 10 |
| `≤` in another type (mostly `ennreal`) | 28 | 28 | 0 |
| `<` in `R` | 19 | 17 | 2 |
| a disjunction | 4 | 1 | 3 |
| another head (`ae` 95, `Un_cv` 77, `derivable_pt_lim` 45, ... 207 heads) | 884 | 789 | 95 |

The definitions statements apply to their excluded-middle binder,
directly, by the number of theorems naming each (the first ten of
1,059 distinct ones): `Rinv` 415, `Rabs` 406, `Borel.measurable_R` 394,
`IsProbabilityMeasure` 306, `IsMeasure` 290, `Un_cv` 196,
`LebesgueExpectation.pmeasure` 175, `IsIntegrable` 159, `integral` 146,
`LpSpace.Lp` 131. Of the 2,378 statements that use it, 23 name `Rabs`
and nothing else classical, 19 only `Rinv`, 48 only those two, and 94
only `Rinv` and the `Rabs` family (`Rabs`, `Rdist`, `Rmax`, `Rmin`,
`Un_cv`, `continuity_pt`, `derivable_pt_lim`).

## What the counts say

- **Statements, not proofs, carry excluded middle.** 2,378 of 2,575
  theorems use it in their statement, through a classical definition;
  a constructive proof cannot remove it from them. Stable goals help
  only the 197 whose proof alone uses it, 38 of them with a stable
  conclusion.
- **A theorem is freed only when every definition its statement names
  is.** Most statements name several of the 1,059; one piece
  alone frees few theorems directly (at most 94 for `Rabs` and `Rinv`
  together). The pieces below free definitions first; the theorems
  follow when the chains under them are free.
- **Some definitions take it only through a proof of a constructive
  fact.** `MDP/Pmf.pmf_ret` takes it through `Reals/Inequalities.Rlt_0_1`,
  proved by trichotomy, though `0 < 1` holds in the cuts' constructive
  strictly ordered ring (step (18)). Such uses are the cheapest to
  remove; how many there are is not yet measured.
- **`Rabs` is the root of most of the analysis.** `Rdist` is
  `Rabs (x - y)` (`Reals/Dist`), the reals' topology `open_R` is
  `open_metric Rdist` (`Topology/RealMetric`), and `measurable_R` is its
  Borel algebra, so `measurable_R` (394), `Un_cv`, `continuity_pt` and
  `derivable_pt_lim` all rest on `Rabs`, which is defined by
  `Rle_lt_dec` (`Reals/Abs`).

## The pieces, in order

Each piece ends with the counts again (both commands above) recorded in
the backlog. If a piece costs far more than planned here, the backlog
says so and the owner is asked before the next.

0. **The stable `Rle`, a scratch trial** (backlog, 2026-11-18). Today
   `Rle x y := (x < y) + (x = y)`, under which `0 ≤ |x|` and `x ≤ max x y`
   have no constructive proof, so a constructive `Rabs` needs `Rle`
   stable first: `cut_le` (`Numbers/CutsOrder`) or `~ (y < x)`.
   `R_structure`, `completeness` and `Hierarchy/LtOrEqOrderedRing` are
   stated at "`<` or `=`"; every proof that destructs a hypothesis
   `x ≤ y` breaks. The trial records what breaks and how much; if more
   than a mechanical rewrite fixes, `Rle` stays and the owner is asked
   (addendum, item 3). Cost: unknown until the trial; the rebuild alone
   is the whole library (about 3,000 files, three `dune build -j4` calls
   of up to 580 s). Tried 2026-11-19: see "Piece 0: the trial" below; it
   waits for the owner.
1. **Classical proofs of constructive facts in `Reals/`**: `Rlt_0_1` and
   the like, reproved from the constructive instances of step (18).
   First measure them: the lemmas of `Reals/` that reach
   `ExcludedMiddle.LEM` but whose statement names no classical
   definition. Cost: small per lemma; one rebuild of the library per
   batch.
2. **`Rabs`, `Rmax`, `Rmin`** as the cuts' maximum (`Numbers/CutsMinMax`:
   `|x| = max x (-x)`), after piece 0; their lemmas reproved under the
   stable `Rle`. Then `Rdist`, `open_R`, `measurable_R`, `Un_cv`,
   `continuity_pt` and `derivable_pt_lim` lose the binder where nothing
   else in them is classical. Cost: `Reals/Abs`, `MinMax`,
   `AbsTriangle` and `Dist` rewritten; the callers that destruct
   `Rabs` by its cases.
3. **Division by an apart element** (`Numbers/CutsInv`), the total
   `Rinv` kept in the classical layer: first measure how many of the
   415 statements divide by a numeral or a successor (`x / 2`,
   `/ INR (S n)`), which an apart inverse covers with a proof the
   statement need not mention. Cost: each such statement restated, or a
   constant per denominator. Measured 2026-11-19: see "Piece 3, the
   measurement" below; it frees at most 7 statements before piece 0.
4. **`linarith` without trichotomy on a stable goal**, for the 197
   theorems whose proof alone uses excluded middle (38 with a stable
   conclusion): a lemma `stable_trichotomy` and the tactic around it
   (addendum, item 1). Cost: one tactic file; the gain is bounded by
   197.
5. **Not planned yet: the measures.** `IsMeasure` (290),
   `IsProbabilityMeasure` (306), `integral` and the extended reals
   (`ennreal`, `Measure/ExtendedReal`: a non-negative real or infinity,
   whose operations decide which). Their excluded middle is in their
   definitions; they wait for pieces 0–3 and a measurement of what they
   still use.

## Piece 0: the trial (2026-11-19, at `c334e415`)

A scratch clone outside the repository, built with dune over a copy of
`_build`; nothing of it is committed. `rocq dep` counts 1,433 files
depending on `Reals/Dedekind` (not the 3,000 guessed above).

**The change in `Reals/Dedekind`** (about 90 lines):

- `Rle` is read off the type of `R_cut_structure`, now the cuts'
  `isarchimedeanfield_cut` (`Numbers/CutsField`, order `cut_le`), as the
  operations are. Declared with a type, `R -> R -> Type`, it failed on
  universes (the cuts' order lies in `Set`).
- `R_ordered_ring` is constructive (`Univalence` only): the cuts'
  `pseudo_plus_le_l`, `pseudo_zero_le_one`, `pseudo_mult_nonneg` and
  `ispartialorder_fullpseudo`, carried along the operations' path; `R_ring`
  and `R_partial_order` are its projections, `R_strict_order` is
  `R_strict_order_cut`.
- `R_strict_ordered_ring` takes `ExcludedMiddle`. Its field
  `strict_ordered_ring_lt_iff` needs `x < y` from `x ≤ y` and
  `~ (y ≤ x)`, that is from `~ ~ (x < y)`: Markov's principle for the
  cuts. `Hierarchy/ClassicalOrderedField.isstrictorderedring_pseudo` uses
  decidability there and only there. So at a stable `≤` the constructive
  layer carries an ordered ring and a pseudo-order, not a strictly
  ordered ring, and `Rplus_lt_compat_l` and `Rmult_lt_compat_l`, stated
  over it, took the hypothesis in the trial.
- `R1_neq_R0` from `cut_zero_lt_one`; `completeness` is
  `cut_complete_pred`; three bridges: `Rle_of_lt` and `Rle_of_eq`
  (constructive) and `Rle_cases : x ≤ y -> (x < y) + (x = y)`
  (trichotomy, so excluded middle).
- `Reals/Derived`: seven proofs rewritten over `cut_le`.

**What broke downstream**, over 17 builds, each fixing the files that
failed: 90 files, 157 lines. A script applied the rewrites at each
reported error:

| Rewrite | Sites |
| --- | --- |
| a hypothesis `x ≤ y` split by `Rle_cases` (`destruct`, `intros [_ \| _]`) | 42 |
| `right`, `inr` into `≤` replaced by `Rle_of_eq` | 58 |
| `left`, `inl` into `≤` replaced by `Rle_of_lt` | 21 |
| an automatic name kept by `as X` (a `≤` hypothesis is now named `H`, not `X`) | 26 |
| `induction ... using list_rect`, or `revert` before it (`≤` lies in `Set`) | 10 |

Not fixed mechanically, 4 files (admitted in the scratch copy to finish
the build):

- `Reals/Model`: `RealsModel` (`Hierarchy/CompleteField`) fixes the
  order to `lt_or_eq`; the record needs an order field, or the model a
  transport under excluded middle.
- `LinearAlgebra/CourantFischer` (2 lemmas) and
  `Differential/ActionDerivative` (1): unification no longer finds an
  `IsOrderedField R` (or `IsBoundedLinear` over it) from `R_ring`, since
  `R_ordered_ring` is no longer a projection of the classical chain.
- `Complexity/AkraBazziExponent` (1): `cbn in *` unfolds `≤` into the
  cuts' inclusion before `linarith`; `cbn -[R_le]` did not help.

A record around `cut_le`, as `Rlt` is, would remove the naming,
`induction` and `cbn` kinds; tried, it failed on the universe of the
order in the transports (`Set` against the structure's level) and was
not finished.

**Counts** (`make`'s audit and `lem_conclusions.py --list` on the
scratch build): theorems taking excluded middle 2,577 → 2,580, using
it 2,575 → 2,578: four StatsBook theorems that split a `≤` now take it
(`BoolIneq.bool_ineq`, `MeanMono.mean_mono`, `ProbMon.prob_mon`,
`ProbRange.prob_range`), and `ActionDerivative.action_fderiv` left the
list (admitted). Proof only 197 → 201, statement 2,378 → 2,377.
Univalence 2,821 → 2,820. The stable `≤` frees nothing alone; it is a
prerequisite of piece 2.

**Verdict.** More than a mechanical rewrite: the strictly ordered ring
turning classical, the model's record, the instance chain and the
record-or-product choice are decisions. `Rle` stays; the owner is asked
(backlog, 2026-11-19).

## Piece 1, first part: the instance path (2026-11-19)

The measurement the piece begins with (`Print Assumptions` and `Check`
of every declaration of `Reals/`, at `13ed49d7`): 77 reach
`ExcludedMiddle.LEM` with a statement that does not use it. Most were
not proved classically: instance search, with an `ExcludedMiddle` in
context, reached `IsStrictOrderedRing R` through
`archimedean_field_ordered_field R_archimedean_field`, which the
`Hint Cut` of `Reals/Dedekind` did not cut, so `Rplus_lt_compat_r`'s
`strict_ordered_ring_plus_lt_r` took the classical structure.

The change: a second `Hint Cut` on that path. The first cut had left the
classical path as the only one to the monoids, the additive group, the
order's laws and `IsHProp (x ≤ y)`, so these became instances of their
own in `Reals/Dedekind` (`R_plus_group`, `R_plus_group_group`,
`R_plus_monoid`, `R_mult_monoid`, `R_le_reflexive`, `R_le_transitive`,
`R_le_antisymmetric`, `R_lt_transitive`, `R_lt_irreflexive`, and
`Rle_ishprop` moved from `Reals/Derived`). `Rlt_0_1` is now
`strict_ordered_ring_zero_lt_one`. One proof changed downstream
(`MDP/SoftmaxRuleWeight`, a `linarith` given a `change`).

Counts after it (`make verify`, `lem_conclusions.py`): theorems taking
excluded middle 2,577 → 2,537, using it 2,575 → 2,537; the two entries
of `audit/lem-exceptions.txt` left (`pmf_ret` and `pmf_bind` no longer
use it). The 38 freed outright are in MDP 21, StatsBook 5, Probability
5, Analysis 4, Topology, Statistics and Optimization 1 each. Statement
uses it 2,378 → 2,327, proof only 197 → 210 (statements freed whose
proofs still use it). Stable conclusions 949 → 925. Univalence 2,821,
unchanged. In `Reals/`, 27 of the 77 remain: 17 are classical by
nature (`Rinv`, `Rabs`, `Rmax`, `Rmin`, `Rdist`, `clamp`, `pos_part`,
`neg_part`, `Rlt_trichotomy`, `Rle_lt_dec`, `completeness`, the
decidable paths, `R_model`, the lattice operations), and 10 lemmas are
proved by trichotomy: `AbsTriangle.sqr_lt_compat`, `lt_of_sqr_lt`,
`Inequalities.Rmult_lt_reg_l`, `Rsqr_pos`, `Rmult_le_reg_l`,
`Rmult_le_reg_r`, `Rle_0_sqr`, `Rle_of_lt_plus`, `Rle_of_le_plus`,
`Positivity.Rmult_sqr_nonneg`. Under "`<` or `=`", `0 ≤ x * x` and
`x <> 0 -> 0 < x * x` have no constructive proof; the cancellation
lemmas (`Rmult_lt_reg_l` and the like) may, from the cuts'
pseudo-order: the next part of piece 1.

## Piece 1, second part: the cancellation lemmas (2026-11-19)

Of the 10 lemmas left, five state constructive facts and are now proved
without excluded middle, with one new lemma, taking only `Univalence`: two new lemmas of
`Reals/Dedekind` carry the cuts' facts to `R`, `Rmult_pos_apart`
(`0 < x * y -> (x < 0) + (0 < x)`, from `Numbers/CutsApartRing`'s
`cut_mult_pos_apart`) and `Rpos_inverse` (`0 < x -> {w & x * w = 1}`,
from `Numbers/CutsConstructiveField`'s `cut_mult_recip`). From them:
`Inequalities.Rmult_lt_reg_l` (the sign of `(z - y) * x`), the new
`Rmult_eq_reg_l` (by the inverse), `Rmult_le_reg_l` and
`Rmult_le_reg_r` (the two cases of "`<` or `=`"),
`AbsTriangle.sqr_lt_compat` (the two cases of `0 ≤ a`) and
`lt_of_sqr_lt` (the sign of `(b - a) * (b + a)`). No caller changed.

Counts after it (`make verify`, `lem_conclusions.py`): theorems taking
excluded middle 2,537 → 2,536; statement uses it 2,327, unchanged, proof
only 210 → 209; stable conclusions 925 → 924; univalence 2,821. The gain
is small because the callers of these lemmas use excluded middle
elsewhere too, mostly through `Rabs` and `Rinv` in their statements.

Left in `Reals/`: the 17 classical by nature, and five lemmas with no
constructive proof while `Rle` is "`<` or `=`": `Inequalities.Rsqr_pos`
and `Rle_0_sqr`, `Positivity.Rmult_sqr_nonneg` (each needs `0 ≤ x * x`
or `x <> 0 -> 0 < x * x`), and `Rle_of_lt_plus` and `Rle_of_le_plus`
(their hypothesis gives only `~ (y < x)`, from which "`<` or `=`"
cannot be decided). All five wait for piece 0. Piece 1 is done.

## Piece 3, the measurement (2026-11-19, at `f457b527`)

Command: `python3 scripts/lem_conclusions.py --divisors` (after
`make verify`). It reads each division `inv d` at `R_inv` in the
statements that apply `R_inv`, and calls `d` evidently positive when it
is `1`, `INR (S _)`, or a sum, product or power built from them (with
`0` and `INR _` as non-negative summands and factors).

- 407 statements apply `R_inv`, with 759 divisions; 261 divide by an
  evidently positive divisor. The largest other kind is `1 - γ`, the
  discount factor (163 divisions, in 49 theorems, 47 of them in MDP),
  positive by a hypothesis `γ < 1` the statement would have to pass to
  the inverse.
- 128 theorems divide only by evidently positive divisors (170 when
  `1 - γ` is allowed too), but only 7 of them (8) name no other
  classical definition: `HarmonicSeries.harmonic_series`,
  `SecondOrder.hessian_local_min`, `KneserMain.kneser_main` and
  `kneser_main_exact`, `Smooth.descent_lemma`, `BernVarrange.bern_var_range`
  and `BinVarrange.bin_var_range`. The others also name
  `measurable_R` (36), `exp` (32), `IsProbabilityMeasure` (26), `Rabs`
  (19), `Un_cv` (18) and others.

So piece 3 alone frees at most 7 statements, and their proofs may still
use excluded middle; the 128 are freed only with `Rabs` and the
definitions on it (pieces 0 and 2) and the measures (piece 5). Piece 4
under today's `Rle` is bounded by the theorems with a stable conclusion
other than `le R` whose proof alone uses excluded middle: 9 (`eq R` 8,
`eq fun R` 1, `neg` 0); with a stable `Rle`, 29. Every remaining piece
therefore gains little before piece 0, which waits for the owner; the
backlog asks the owner (2026-11-19).

## Weaker principles (not asked now)

The positive conclusions that will keep excluded middle (existences 372,
`<` 19, disjunctions 4) and the limits whose definitions decide the
order are candidates for LPO or WLPO instead of excluded middle
(addendum, item 4): `Rle_lt_dec` and trichotomy are LPO for the cuts,
and what the extended reals' operations decide is to be read when
piece 5 is planned. Noted for the owner; no work planned.

## Univalence on the cuts: propositional and function extensionality (2026-11-19)

The owner's trial of 2026-11-19 (step (26) of the gap, `bde7d5eb`),
unwound by the owner's decision of the same day
([decisions.md](../process/decisions.md), "unwind the `PropExt`
trial"; step (28)). The finding: propositional and function
extensionality suffice for the cuts, so `path_cut` and the cuts of
`Numbers/` carry them cleanly (univalence 2,821 → 2,801 theorems,
the 20 of the cuts). On the reals they do not: the structure and
`Rinv` then take a `Funext` that clashes with a file's own (two
instances, not convertible, in one goal), and the strict order of `R`,
one universe above `Set`, needs propositional extensionality there too.
The reals keep `Univalence`, and the cuts with them. Revisit only as
part of a redesign of the reals, not as a retrofit.
