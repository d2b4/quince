# Hints: 22. Mathematical statistics

Hints for the absent original nodes of section 22 of the
[concept map](../concept-map/22-statistics.md); [README.md](README.md)
says what a hint holds. The statements below typecheck, with their
proofs `Admitted`, against `05b6a89`. A declaration marked *proposed*
does not exist yet; it is the shape suggested for the file that will
define it.

Three facts about section 6's files shape every hint here:

- `WeakConvergence.converges_in_distribution P f f0` needs the limit
  `f0` on the same space as the `f n`; the limits in this section are
  laws (`dprob (normal_density 0 σ _)`), so the hints state results with
  `weak_conv` on laws. The law-level forms of tightness and closeness,
  `Slutsky.tight_of_weak_conv` and
  `ConvergenceInProbability.weak_conv_of_close`, landed with the delta
  method (b).
- `CentralLimit.central_limit` and `Lindeberg.lindeberg_clt` give
  `E h (Wₙ) → E h (Z)` only for bounded `h` with a bounded derivative,
  not `weak_conv`. The bridge is the delta method hint's
  `weak_conv_of_smooth`; every later node that cites "the central limit
  theorem" needs it.
- `docs/standards/imports-and-layers.md` puts characteristic functions
  in `Statistics/`, which may import `Probability/`, `Complex/`,
  `Fourier/`, `Topology/`, `Measure/`, `Optimization/` and
  `LinearAlgebra/`. Every file below lands in `Statistics/` unless the
  hint says otherwise.

The open texts read for this section are Gentle, *Theory of
Statistics* (the author's book PDF, © 2000–2025, 925 pages; cited by
printed page), and the lecture notes named in each hint. Billingsley,
Casella and Berger, Lehmann and Casella, Lehmann and Romano, and Dembo
and Zeitouni are closed and were not read; where a row cites them, the
hint says so.

## Characteristic functions and Lévy's continuity theorem

**Statements.** Avigad, Hölzl and Serafin, arXiv 1405.7012v3,
sections 4.2–4.4, pp. 26–31 (the arXiv PDF): the characteristic
function `φ(t) = ∫ e^{itx} μ(dx)` is continuous with `φ(0) = 1` and
`|φ| ≤ 1`; the characteristic function of an independent sum is the
product; the standard normal's is `e^{-t²/2}`; Lévy's uniqueness
theorem (equal characteristic functions give equal measures, p. 30);
the Lévy continuity theorem (p. 30): `μₙ → μ` weakly if and only if
`φₙ(t) → φ(t)` for every `t`, with the six-step proof outline on p. 30
and Helly's selection theorem and the tightness corollary on p. 31.
Gentle, Theorem 1.37 (p. 88), states the continuity theorem for random
variables with proof "Exercise". Billingsley, section 26, is closed and
was not read.

**Route.**

1. Define `φ` without complex integrals: the real part is
   `E cos (t x)` and the imaginary part `E sin (t x)`, packed in
   `Analysis/Complex`'s `C`. Boundedness from `sin2_cos2`; continuity
   by dominated convergence with constant bound `1`.
2. Independent sums: expand `cos (t (x + y))` and `sin (t (x + y))` by
   the addition formulas (`TrigIdentities.sin_cos_plus` and its cosine
   twin) and take `E (f g) = E f E g` for independent bounded
   variables (`IndependentProduct`).
3. The normal: by symmetry the sine part is `0`. Suggested here, not
   taken from the texts (AHS used Billingsley's moment series): `ψ(t) =
   E cos (t Z)` satisfies `ψ' = -t ψ`, by differentiating under the
   integral and Stein's identity `E [Z g(Z)] = E [g'(Z)]` (integration
   by parts against `derivable_std_normal`); then `ψ(t) e^{t²/2}` has
   derivative `0`, so it is `1` (`MeanValue.null_derivative_loc`).
4. Uniqueness, suggested here instead of the inversion formula: for
   continuous `g` vanishing outside `[-L, L]`, approximate `g`
   uniformly on a period `[-M, M]`, `M ≥ L` large, by trigonometric
   polynomials (Stone–Weierstrass on the circle, `heine_borel_euclid`
   for its compactness); the polynomials have equal expectations under
   both laws, and the tails beyond `M` are small. Then distribution
   functions agree by ramps (`rind_le_ramp`, `ramp_le_rind`) and right
   continuity.
5. Helly: a diagonal subsequence along the dense `RealDense.grid_point`,
   each step by `bolzano_weierstrass`, which returns its subsequence as
   data, so no countable choice. Extend the limit from the grid by
   infima on the right.
6. A probability measure with distribution function `G`: the law of
   the quantile `G⁻(u) = inf {t | u ≤ G t}` under the uniform law
   `dprob (uniform 0 1 _)`, so no Carathéodory extension is needed. Its
   measurability is new: a monotone map has rays as preimages of rays.
7. Tightness from `φₙ → φ`: the truncation bound
   `Q {|x| > 2/u} ≤ (1/u) ∫_{-u}^{u} (1 - Re φ)` (Mathlib's
   `measureReal_abs_gt_le_integral_charFun` at `r = 2/u`), by `∫_{-u}^{u} cos (t x) dt = 2 sin (u x) / x` and an
   exchange of the `t`-integral with the expectation; continuity of `φ`
   at `0` makes the right side small.
8. The continuity theorem, AHS's six steps (p. 30): every subsequence
   has a weakly convergent subsequence (steps 5–7), its limit has
   characteristic function `φ` (step 1's easy direction, `char_fn_weak`),
   so it is `Q0` by step 4.

**Lemmas in build order.**

```coq
(* proposed *)
Definition char_fn `{Univalence} `{ExcludedMiddle} (Q : (R -> HProp) -> R) (t : R) : C
  := Build_C (expectation Q (fun x => cos (t * x))) (expectation Q (fun x => sin (t * x))).
Definition tight (Q : nat -> (R -> HProp) -> R) : Type
  := forall eps, 0 < eps -> merely {M : R & forall n, 1 - eps < Q n (fun x => Build_HProp (Rabs x ≤ M))}.

(* over `{Univalence} `{ExcludedMiddle} *)
Lemma char_fn_0 (Q : (R -> HProp) -> R) `{!IsProbabilityMeasure Q} : char_fn Q 0 = 1.
Lemma char_fn_bound (Q : (R -> HProp) -> R) `{!IsProbabilityMeasure Q} (t : R)
  : Cmod (char_fn Q t) ≤ 1.
Lemma char_fn_continuous (Q : (R -> HProp) -> R) `{!IsProbabilityMeasure Q} (t : R)
  : continuity_pt (fun s => Re (char_fn Q s)) t * continuity_pt (fun s => Im (char_fn Q s)) t.
Theorem char_fn_add {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R)
  `{!IsProbabilityMeasure P} (f g : X -> R) `{!IsMeasurableMap f} `{!IsMeasurableMap g}
  (hi : IndependentRV P f g) (t : R)
  : char_fn (law P (fun x => f x + g x)) t = char_fn (law P f) t * char_fn (law P g) t.
Theorem char_fn_weak (Q : nat -> (R -> HProp) -> R) `{forall n, IsProbabilityMeasure (Q n)}
  (Q0 : (R -> HProp) -> R) `{!IsProbabilityMeasure Q0} (w : weak_conv Q Q0) (t : R)
  : Un_cv (fun n => Re (char_fn (Q n) t)) (Re (char_fn Q0 t))
    * Un_cv (fun n => Im (char_fn (Q n) t)) (Im (char_fn Q0 t)).

(* adding `{HasTrChoice 0 nat} and IsMeasurableMap (dens (normal_density 0 1 Rlt_0_1)) *)
Theorem char_fn_normal (t : R)
  : char_fn (dprob (normal_density 0 1 Rlt_0_1)) t = Build_C (exp (- (t * t / 2))) 0.

Lemma trig_poly_expectation (Q1 Q2 : (R -> HProp) -> R) `{!IsProbabilityMeasure Q1}
  `{!IsProbabilityMeasure Q2} (hc : forall t, char_fn Q1 t = char_fn Q2 t)
  (g : R -> R) (cg : forall x, continuity_pt g x) (L : R) (hL : 0 < L)
  (hs : forall x, L ≤ Rabs x -> g x = 0)
  : expectation Q1 g = expectation Q2 g.
Theorem char_fn_unique (Q1 Q2 : (R -> HProp) -> R) `{!IsProbabilityMeasure Q1}
  `{!IsProbabilityMeasure Q2} (hc : forall t, char_fn Q1 t = char_fn Q2 t) (t : R)
  : distribution_function Q1 t = distribution_function Q2 t.

(* over `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} *)
Theorem helly_selection (F : nat -> R -> R) (hm : forall n s t, s ≤ t -> F n s ≤ F n t)
  (hb : forall n t, (0 ≤ F n t) * (F n t ≤ 1))
  : merely {φ : nat -> nat & (increasing_index φ * {G : R -> R &
      (forall s t, s ≤ t -> G s ≤ G t)
      * forall t, continuity_pt G t -> Un_cv (fun k => F (φ k) t) (G t)})%type}.
Theorem tight_subseq (Q : nat -> (R -> HProp) -> R) `{forall n, IsProbabilityMeasure (Q n)}
  (ht : tight Q)
  : merely {φ : nat -> nat & (increasing_index φ * {Q0 : (R -> HProp) -> R &
      {_ : IsProbabilityMeasure Q0 & weak_conv (fun k => Q (φ k)) Q0}})%type}.
Lemma truncation_bound (Q : (R -> HProp) -> R) `{!IsProbabilityMeasure Q} (u : R) (hu : 0 < u)
  (I : R) (hI : is_integral (fun t => 1 - Re (char_fn Q t)) (- u) u I)
  : Q (fun x => Build_HProp (2 / u < Rabs x)) ≤ / u * I.
Theorem levy_continuity (Q : nat -> (R -> HProp) -> R) `{forall n, IsProbabilityMeasure (Q n)}
  (Q0 : (R -> HProp) -> R) `{!IsProbabilityMeasure Q0}
  (hc : forall t, Un_cv (fun n => Re (char_fn (Q n) t)) (Re (char_fn Q0 t))
                  * Un_cv (fun n => Im (char_fn (Q n) t)) (Im (char_fn Q0 t)))
  : weak_conv Q Q0.
```

**Already in Quince.**

- `Analysis/Complex` (`C`, `Re`, `Im`, `C_mult`), `ComplexModulus`
  (`Cmod`, `Cmod_mult`, `Cmod_triangle`), `ComplexExp.Cexp_Ci` (so
  `char_fn` is `E e^{itx}` once complex integrals exist).
- `TrigSeries` (`cos`, `sin`), `TrigDerivative`
  (`continuity_pt_cos`, `derivable_pt_lim_cos`), `TrigIdentities`
  (`sin2_cos2`, `sin_cos_plus`).
- `WeakConvergence.weak_conv`; `WeakConverse.weak_conv_iff_distribution`
  turns step 8 into distribution functions; `Ramp`; `Slutsky`'s
  `tight_of_converges_in_distribution` is the converse direction of
  tightness for random variables.
- `Probability/StoneWeierstrass.stone_weierstrass`,
  `Topology/EuclideanCompact.heine_borel_euclid`,
  `Analysis/BolzanoWeierstrass.bolzano_weierstrass`,
  `Measure/RealDense.grid_point`, `Measure/MeasureUnique` (distribution
  functions determine the law, for a uniqueness of measures rather than
  of distribution functions).
- `DensityMeasure.dprob`, `NormalDensity.normal_density`,
  `NormalDensity.derivable_std_normal`, `UniformDensity.uniform`.

**Obstacles.**

- Universes: measurability of `fun x => cos (t * x)` must be built
  where it is used, by `borel_continuous_R` (`pitfalls.md`, Universes).
- Step 3 needs differentiation under the Lebesgue integral over the
  whole line: `Measure/DerivableIntegral.derivable_integral` (landed
  2026-11-02), which takes `HasTrChoice 0 nat`;
  `Analysis/ParamDerivative` covers Riemann integrals on compact
  intervals only.
- Step 7 exchanges a Riemann integral in `t` with an expectation; on
  `[-u, u]` this is Fubini for Lebesgue measure restricted to the
  interval against `Q` (`Measure/Fubini`), or a Riemann-sum argument
  with dominated convergence.
- Numerals: `2 / u` is fine; `- 1` inside `@` terms reads as a
  truncation index (`pitfalls.md`, Notations).
- Scope: the row's uniqueness through section 26's Fourier transform (a)
  is one route; step 4 avoids it, so this node does not wait on
  section 26.

**Split.** (a) steps 1–3: definition, bounds, sums, the normal; one
batch once `derivable_integral` exists. (b) step 4, uniqueness; one
batch. (c) steps 5–8: Helly, the quantile measure, the truncation
bound, the continuity theorem; two batches (5–6, then 7–8).

**Landed (a1)** 2026-11-01: `Statistics/CharacteristicFunction`
(`char_fn`, `char_fn_0`, `char_fn_bound`, `char_fn_add`,
`char_fn_weak`). The map row is split into (a1), (a2) continuity, (a3)
the normal, (b) uniqueness and (c) the continuity theorem. `|φ| ≤ 1`
needs no Jensen: `a² + b² = E (a cos + b sin) ≤ √(a² + b²)`. In
`char_fn_add` a measurability proof of `cos (t ·)` shared, through
`pose proof`, between `independent_compose` and `integrable_bounded`
is a universe inconsistency; pass `measurable_cos_scale t` afresh at
each use. For (a2): `continuity_pt` is ε-δ and the library has no
sequential-to-ε-δ converse, so the plan is the tail route: choose `M`
with `Q (|x| > M)` small by `left_tail` and `right_tail`, then
`|cos (s x) - cos (t x)| ≤ min (2, |s - t| M)` on `|x| ≤ M`, with the
Lipschitz bound from the mean value theorem and `|sin| ≤ 1`
(`sin_abs_le`).

**Landed (a2)** 2026-11-01: `Statistics/CharFnContinuity`
(`char_fn_re_continuous` and
`char_fn_im_continuous`), through `expectation_scale_continuous` (any
continuous, 1-Lipschitz `g` with `|g| ≤ 1`), `tail_small` (an `M ≥ 0`
with `Q (|x| > M) < ε`, from `left_tail`, `right_tail` and
`prob_abs_gt_le` at `M = hi - lo`) and `cos_lipschitz`, `sin_lipschitz`
(`DerivativeBound.abs_increment_le` at `B = 1`; its order of `x`
and `y` already matches, so only `Rmult_1_l` is needed). Since S22-2
these two, `cos_abs_le`, `sin_abs_le` and `continuity_pt_scale` are in
`Analysis/TrigBounds`; import it beside `CharacteristicFunction`.
`LebesgueExpectation.expectation_dist_le` gives
`|E Y - E Z| ≤ E D` from a pointwise bound, which is the whole
integral step. With `Analysis/Complex` imported, a bare `2 * 1 = 2`
elaborates in `C`; write `(2 : R)`.

**Landed (b1)** 2026-11-01: `Statistics/CharFnPolynomial`
(`expectation_cosine_sum`, `char_fn_eq_polyfun_cos`) over
`Analysis/CosineSum` (`cosine_sum`, `cosine_sum_mult`,
`polyfun_cosine_sum`, moved there 2026-11-01, S22-3). Row (b) is split: (b1) this, (b2) compactly
supported `g`, (b3) distribution functions. Real frequencies in the
`(a, k)` lists make products closed without `|k - j|`. Plan for (b2),
replacing step 4's circle: for `g` continuous, `|g| ≤ B`, `g = 0`
outside `[-L, L]`, and `ε`, take `M ≥ L` from `tail_small` for both
laws, `K = M`, `P = 2 M + 1`, `u x = cos (π (x + K) / P)`. On the
interval `[-K, P - K]` (`CompactInterval.compact_interval`, as a
subtype by `CompactSubspace.compact_subspace`, as `DeepLearning/ExpSpan`
does for a box), the algebra `{q ∘ u | IsPolyFun q}` contains the
constants and separates points (`u` strictly decreasing there), so
`stone_weierstrass` gives `q` with `|q (u x) - g x| ≤ ε` on the
interval. Off it `|x| ≥ M` and `|q (u x)| ≤ B + ε`, since `u x` is a
value of `u` on the interval (intermediate value theorem). So
`|E₁ g - E₂ g| ≤ 2 ε + 2 (2 B + ε) ε` by `char_fn_eq_polyfun_cos`.
Check first that `stone_weierstrass`'s universes accept a subtype of
`R` (ExpSpan's note at `exp_span_dense`).

**Landed (b2)** 2026-11-01: `Analysis/CosPi` (`cos_pi_minus`,
`cos_decreasing_pi`, `cos_value_pi`), `Statistics/CharFnInterval`
(`approx_poly_cos`, `ucos_value`) and `Statistics/CharFnCompact`
(`compact_support_bounded`, `expectation_near_poly`,
`char_fn_eq_compact`). The plan above held, with `c = π / (2 (M + 1))`
on `[-(M + 1), M + 1]` and `M = |L| + M₁ + M₂`; `stone_weierstrass`
took the subtype of `R` with the compactness term inline. Plan for
(b3): for `x`, `h > 0` and `ε`, take `M` from `tail_small` for `Q₁`
with `-M < x`, and `g y = max 0 (min 1 (min (y + M + 1) ((x + h - y) / h)))`,
continuous and zero outside `[-(M + 1), x + h]`. Then
`F₁(x) - ε ≤ E₁ g` (`g = 1` on `[-M, x]`) and `E₂ g ≤ F₂(x + h)`
(`g ≤ 1` and zero beyond `x + h`), so `F₁(x) ≤ F₂(x + h) + ε`; let
`h = 1/(n+1)` with `DistributionFunction.distribution_right_continuous`,
and swap the laws. Bounding `E g` by `Q` of a set goes through
`expectation_rind` and a monotonicity of `expectation` (not looked
for); the continuity of `max` and `min` at a point was not found in
`Analysis/Continuity`, which has `continuity_pt_minus`, and `max a b =
(a + b + |a - b|) / 2` may be the way.

**Landed (b3)** 2026-11-01: `Statistics/LevyUniqueness`
(`plateau`, `distribution_le_shift`, `levy_uniqueness`). The plan above
held, with the plateau built from `Probability/Ramp`'s `ramp` (which has
`continuity_pt_ramp`, `ramp_left`, `ramp_right`), so no continuity of
`max` or `min` was needed; `expectation_mono` bounds `E r` by the
indicators, and `LimitOrder.Un_cv_ge_const` passes to the limit along
`distribution_right_continuous`.

**Landed (c1)** 2026-11-01: `Analysis/DiagonalSubsequence`
(`diagonal_stage`, `diagonal_stage_factor`, `diagonal`, `diagonal_subsequence`) and
`Statistics/HellySelection` (`helly_index`, `helly_grid`,
`helly_limit`, `helly_selection`). Row (c) is split into (c1) Helly,
(c2) the quantile measure (step 6), (c3) the truncation bound and
tightness (step 7) and (c4) the continuity theorem (step 8). Step 5
went as planned with no `merely` and no `HasTrChoice`: the limit is an
infimum by `Completeness.completeness` and `IntervalCover.lub_approx`,
as for `Urysohn.dyadic_inf`. The theorem also gives `|G| ≤ M` and
right-continuity of `G` (ε–δ, under `merely`), which (c2) and (c4)
need; the `F n` need not be right-continuous.

**Landed (c2)** 2026-11-01: `Probability/UnitUniform` (`unit_uniform`,
`unit_uniform_squeeze`) and `Statistics/QuantileLaw` (`quantile`,
`quantile_le`, `le_of_quantile_le`, `measurable_quantile`,
`quantile_law_distribution`). The uniform law is `SigmaFinite.restrict
lebesgue (open_interval 0 1)` read as reals, not `dprob (uniform 0 1 _)`:
nothing links `dprob` to interval probabilities, while Lebesgue measure
is monotone on every set (`lebesgue_outer_mono`), so a set between
`(0, c)` and `[0, c]` has measure `c` with no measurability argument.
The quantile is `0` off `(0, 1)`, by `LEM` as in `rind`. `G`'s
hypotheses are those of `DistributionFunction` (right-continuity along
`t + 1/(n+1)`, limits along `± INR n`), so (c4) can pass a Helly limit
once its tails are shown. The law needs `HasTrChoice 0 nat`, through
`ismeasure_lebesgue`.

**Landed (c3a)** 2026-11-01: `Analysis/RiemannSum` (`riemann_sum`,
`riemann_upper`, `riemann_lower`), `Statistics/CharFnRiemann`
(`expectation_riemann_cos`, `re_char_fn_dist`, `one_minus_cos_upper`)
and `Statistics/TruncationBound` (`truncation_approx`,
`truncation_bound`). Row (c3) is split into (c3a)
the bound and (c3b) tightness. The bound held as stated (Mathlib's
`measureReal_abs_gt_le_integral_charFun` at `r = 2/u`, commit
`56a00585`), with `level_gt (fun x => Rabs x) (2 / u)` for the set. No
Fubini: for `n + 1` equal pieces and `M` from `tail_small`, the Riemann
sum of `1 - cos (· x)` plus `2u (h M + 2 [|x| > M])` is an upper sum,
which `FTC.upper_ge_increment` with `t - sin (t x) / x` puts above `u`
when `|x| > 2/u`; `E` of that Riemann sum is the Riemann sum of
`1 - Re φ`, which less `2u (h M + 2 Q (|x| > M))` is a lower sum, so
below `I`. Plan for (c3b), `tight` as in the lemma list: given `ε`,
choose `u` with `1 - Re φ₀ < ε/4` on `[-u, u]` (`char_fn_re_continuous`
at `0`, `char_fn_0`), so `I₀ ≤ u ε / 2`. The integrals `Iₖ` of
`1 - Re φₖ` exist by continuity (`IntegralContinuous`,
`RiemannInt_is_integral`) and tend to `I₀` by bounded convergence: write
each as a Lebesgue integral (`LebesgueContinuous.lebesgue_riemann_continuous`,
which takes `HasTrChoice 0 nat`) and apply
`DominatedConvergence.dominated_convergence` with bound `2` on the
interval. Then `truncation_bound` gives `Qₖ (|x| > 2/u) < ε` for `k ≥ K`,
and `tail_small` the finitely many `k < K`, taking the largest `M`.

**Landed (c3b)** 2026-11-01: `Measure/RiemannBoundedConvergence`
(`riemann_bounded_convergence`) and `Statistics/CharFnTight` (`tight`,
`tail_mono`, `tail_small_finite`, `tight_of_char_fn`). The plan above
held. `tight` is `forall ε > 0, merely {M & forall n, Q n (|x| > M) < ε}`
with `level_gt`, as `Slutsky` and `tail_small` state tails, not the
lemma list's `1 - ε < Q n (|x| ≤ M)`. `tight_of_char_fn` takes the limit
as `Re (char_fn Q0 t)` for a probability measure `Q0`, so that the
limit's integral exists by continuity; Mathlib's form, a limit only
continuous at `0`, would need the Lebesgue integral of the limit. It
needs `HasTrChoice 0 nat`, through `lebesgue_riemann_continuous`. For
(c4): `WeakConverse.weak_conv_iff_distribution` reduces weak convergence
to distribution functions at continuity points of `F₀`; `helly_selection`
gives a subsequence and a limit `G`; tightness gives `G`'s limits `0` and
`1` along `± INR n`, so `quantile_law_distribution` makes `G` a law `Q'`;
`char_fn_weak` and `levy_uniqueness` make `Q'`'s distribution function
`F₀`. The step from "every subsequence has a further subsequence
converging to `F₀ t`" to convergence of `Fₙ t` is not in the library
(`Sequences.Un_cv_subseq` is the converse); it needs `LEM`.

**Landed (c4)** 2026-11-01: `Analysis/SubsequenceLimit`
(`iterate_index`, `Un_cv_of_subseq`) and `Statistics/LevyContinuity`
(`left_tail_le`, `right_tail_le`, `cdf_limit_tail_neg`,
`cdf_limit_tail_pos`, `right_continuous_seq`, `tight_subseq`,
`levy_continuity`, `levy_continuity_iff`). The route above held. The
subsequence principle picks, past each `N`, a term `ε` from the limit
with `BoundedSearch.minimal_n`, decided by `LEM`, so it needs no choice.
`tight_subseq` returns its subsequence and law as data, not under
`merely`: Helly's subsequence is data and the law is
`law unit_uniform (quantile G …)`. The tails of the Helly limit `G` come
from continuity points of `G` (`monotone_continuity_point`) beyond `±M`,
and its right-continuity along `t + 1/(n+1)` from Helly's ε–δ form.
`levy_continuity` needs `HasTrChoice 0 nat`, through `tight_of_char_fn`
and the quantile law.

**Landed (a3)** 2026-11-02: `Probability/DensityIntegrable`
(`lintegral_improper`, `integrable_improper`, `integrable_dprob`) and
`Probability/NormalTrig` (`gaussian_ode`, `stein_identity`,
`stein_sin`, `stein_cos`, `normal_cos_derivative`,
`normal_sin_derivative`, moved there 2026-11-06) and
`Statistics/CharFnNormal` (`char_fn_normal`). Step 3 held, with no
symmetry argument: the sine part solves the same equation
`χ' = - t χ` with `χ(0) = 0`. `derivable_integral` runs with
`mu = pmeasure N` and bound `1 + x²`, integrable from
`normal_variance` by `integrable_dprob`. Stein's identity is
`SteinSolution.improper_of_limits` with primitive `u φ` and
`SteinBounded.bounded_times_normal` for its limits, then
`expectation_density`. `MeanValue.deriv_zero_const` gives the
constant. AHS state the formula in section 4.2, p. 28, not 4.3.

**Checked against.** AHS arXiv 1405.7012v3, pp. 26–31 (LaTeX source
and PDF text; p. 30 rendered); Gentle p. 88 (text);
steps 3, 4 and 6 are this hint's routes; step 7's bound was checked
against Mathlib's `measureReal_abs_gt_le_integral_charFun` (commit
`56a00585`); the statements typechecked at `05b6a89`.

## The delta method

**Statements.** Gentle, Theorem 1.46 (p. 94): if `aₙ (Xₙ - bₙ) → X`
in distribution, `bₙ → b`, `aₙ → ∞` (or `aₙ → a > 0`), and `g` is
continuously differentiable at each `bₙ`, then
`aₙ (g(Xₙ) - g(bₙ)) → (∇g(b))ᵀ X`; proof "a Taylor series expansion
of `g(Xₙ)` and Slutsky's theorem". The corollary (1.196) (p. 95) with
`X ~ N(0, Σ)` gives the normal limit `N(0, ∇gᵀ Σ ∇g)`. The row's van
der Vaart, chapter 3, was not read; the hint states the one-dimensional
case with `bₙ = θ` constant and `g` differentiable at `θ` only, which is
how the `o(h)` remainder argument below goes (from memory of van der
Vaart's Theorem 3.1).

**Route.**

1. Law-level tightness: `Slutsky.tight_of_converges_in_distribution`'s
   proof uses `f0` only through its law; restate it for
   `weak_conv (law P (f n)) Q0` and derive the existing theorem from it.
2. Law-level closeness: the same for
   `ConvergenceInProbability.converges_in_distribution_of_close`.
3. `Tₙ → θ` in probability: `rₙ (Tₙ - θ)` is tight and `rₙ → ∞`.
4. The remainder: with `ε(h) = (g(θ + h) - g θ - d h) / h` (and `0` at
   `h = 0`), `rₙ (g(Tₙ) - g θ) - d rₙ (Tₙ - θ) = rₙ (Tₙ - θ) ε(Tₙ - θ)`,
   tight times small in probability, so close in probability to `0`.
5. Continuous mapping (`continuous_mapping`, `h y = d y`) carries the
   limit to `law Q0 (fun y => d * y)`; step 2 finishes.
6. The bridge to the central limit theorem: smooth ramps between
   indicators bracket distribution functions, exactly as `Ramp`'s ramps
   do in `WeakDistribution`; with them, smooth test functions give
   convergence of distribution functions at continuity points, and
   `distribution_weak_conv` gives `weak_conv`. Applied to
   `central_limit`, this is `central_limit_weak`.

**Lemmas in build order.**

```coq
(* over `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}
   (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P} *)
Theorem tight_of_weak_conv (f : nat -> X -> R) `{forall n, IsMeasurableMap (f n)}
  (Q0 : (R -> HProp) -> R) `{!IsProbabilityMeasure Q0}
  (w : weak_conv (fun n => law P (f n)) Q0) (eps : R) (he : 0 < eps)
  : merely {M : R & prod (0 < M)
      {N : nat & forall n, (N <= n)%nat -> P (level_gt (fun x => Rabs (f n x)) M) < eps}}.
Theorem weak_conv_of_close (f h : nat -> X -> R) `{forall n, IsMeasurableMap (f n)}
  `{forall n, IsMeasurableMap (h n)} (Q0 : (R -> HProp) -> R) `{!IsProbabilityMeasure Q0}
  (w : weak_conv (fun n => law P (f n)) Q0) (c : close_in_probability P f h)
  : weak_conv (fun n => law P (h n)) Q0.
Lemma converges_in_probability_of_scaled (T : nat -> X -> R) `{forall n, IsMeasurableMap (T n)}
  (theta : R) (r : nat -> R) (hr : forall M, merely {N : nat & forall n, (N <= n)%nat -> M ≤ r n})
  (Q0 : (R -> HProp) -> R) `{!IsProbabilityMeasure Q0}
  (w : weak_conv (fun n => law P (fun x => r n * (T n x - theta))) Q0)
  : converges_in_probability P T (fun _ => theta).
Lemma delta_remainder (T : nat -> X -> R) `{forall n, IsMeasurableMap (T n)}
  (theta : R) (r : nat -> R) (hr : forall M, merely {N : nat & forall n, (N <= n)%nat -> M ≤ r n})
  (g : R -> R) `{!IsMeasurableMap g} (d : R) (hd : derivable_pt_lim g theta d)
  (Q0 : (R -> HProp) -> R) `{!IsProbabilityMeasure Q0}
  (w : weak_conv (fun n => law P (fun x => r n * (T n x - theta))) Q0)
  : close_in_probability P (fun n x => d * (r n * (T n x - theta)))
      (fun n x => r n * (g (T n x) - g theta)).
Theorem delta_method (T : nat -> X -> R) `{forall n, IsMeasurableMap (T n)}
  (theta : R) (r : nat -> R) (hr : forall M, merely {N : nat & forall n, (N <= n)%nat -> M ≤ r n})
  (g : R -> R) `{!IsMeasurableMap g} (d : R) (hd : derivable_pt_lim g theta d)
  (Q0 : (R -> HProp) -> R) `{!IsProbabilityMeasure Q0}
  (w : weak_conv (fun n => law P (fun x => r n * (T n x - theta))) Q0)
  : weak_conv (fun n => law P (fun x => r n * (g (T n x) - g theta))) (law Q0 (fun y => d * y)).

(* the bridge, over `{Univalence} `{ExcludedMiddle} *)
Definition smooth_weak (Q : nat -> (R -> HProp) -> R) (Q0 : (R -> HProp) -> R) : Type
  := forall h h' : R -> R, (forall x, derivable_pt_lim h x (h' x))
     -> forall Hb Hd : R, (forall x, Rabs (h x) ≤ Hb) -> (forall x, Rabs (h' x) ≤ Hd)
     -> Un_cv (fun n => expectation (Q n) h) (expectation Q0 h).
Lemma smooth_ramp (a b : R) (hab : a < b)
  : {h : R -> R & {h' : R -> R & ((forall x, derivable_pt_lim h x (h' x))
      * (forall x, x ≤ a -> h x = 1) * (forall x, b ≤ x -> h x = 0)
      * (forall x, (0 ≤ h x) * (h x ≤ 1))
      * {Hd : R & forall x, Rabs (h' x) ≤ Hd})%type}}.
Theorem weak_conv_of_smooth (Q : nat -> (R -> HProp) -> R) `{forall n, IsProbabilityMeasure (Q n)}
  (Q0 : (R -> HProp) -> R) `{!IsProbabilityMeasure Q0} (s : smooth_weak Q Q0)
  : weak_conv Q Q0.
(* in CentralLimit's section context, adding IsMeasurableMap (dens (normal_density 0 1 Rlt_0_1)) *)
Theorem central_limit_weak
  : weak_conv (fun m => law P (normalized_sum f (S m))) (dprob (normal_density 0 1 Rlt_0_1)).
```

**Already in Quince.** `WeakConvergence` (`weak_conv`,
`continuous_mapping`), `WeakDistribution.weak_conv_distribution`,
`WeakConverse.distribution_weak_conv`, `Ramp` (`ramp`,
`rind_le_ramp`, `ramp_le_rind`), `Slutsky`
(`tight_of_converges_in_distribution`, `slutsky_plus`,
`slutsky_mult`), `ConvergenceInProbability` (`close_in_probability`,
`converges_in_probability`, `converges_in_distribution_of_close`),
`CentralLimit.central_limit`, `SteinStep.normalized_sum`,
`Lindeberg.lindeberg_clt`, `DensityMeasure.dprob`.

**Obstacles.**

- One name, one statement: steps 1–2 generalise existing theorems.
  Prove the law-level forms in `Slutsky` and `ConvergenceInProbability`
  and turn the existing theorems into corollaries, not copies.
- `measurable_dist` as a `Global Instance` ran out of memory
  (`pitfalls.md`, Instance search); keep measurability lemmas as
  `Lemma`s with explicit arguments.
- A smooth ramp needs a `C¹` step, for example a cubic on `[a, b]`
  glued to constants; check its derivative at the glue points by
  `derivable_pt_lim` from both sides.
- The vector form of Gentle's theorem waits on random vectors (the
  normal family hint).

**Split.** (a) steps 6 (the bridge and `central_limit_weak`), one
batch, in `Probability/` beside `CentralLimit`; (b) steps 1–5, one
batch.
(a) landed 2026-11-01: `Probability/SmoothRamp` (`smooth_ramp`, the
cubic `r² (3 - 2r)` of Ramp's ramp `r`, so no glue in `x` is needed;
at `a` and `b` `derivable_pt_lim_quadratic` gives the derivative) and
`Probability/CentralLimitWeak` (`smooth_weak`, `weak_conv_of_smooth`,
`central_limit_weak`, with the statement above). (b) starts at step 1.
(b) landed 2026-11-01: steps 1–2 as `Slutsky.tight_of_weak_conv` and
`ConvergenceInProbability.weak_conv_of_close`, with the old theorems
now their corollaries; steps 3–5 in `Probability/DeltaMethod`, with
the statements above and `derivative_remainder` (the `o(h)` bound
`|g(θ + h) - g θ - d h| ≤ c |h|` for small `h`). Step 5 does not call
`continuous_mapping`: it would not take `w`, whose `Q0` sits at a
universe of its own, so `delta_method` repeats its two
`expectation_law` steps.

**Checked against.** Gentle pp. 94–95 (text; p. 94 rendered, again
2026-11-01 for (b)); van der
Vaart not read; the statements typechecked at `05b6a89`.

## Sufficiency (a)

**Statements.** Gentle, Definition 3.3 (p. 222): `T` is sufficient for
the family when the conditional distribution of `X` given `T` does not
depend on the member. Theorem 3.1 (p. 222, the factorisation
criterion; no proof in the draft): for a family dominated by a
σ-finite `ν`, `T` is sufficient if and only if
`dP/dν (x) = g_P (T(x)) h(x)` a.e. with non-negative Borel `g_P`, `h`.
Exponential families, Gentle section 2.4 (p. 169) and its form (4.22)
on p. 337, `f(x | θ) = exp(η(θ)ᵀ T(x) - ξ(θ)) h(x)`. The row's Casella
and Berger, chapter 6, was not read.

**Route.** On a finite outcome type every family is dominated by
counting measure, so the factorisation is a finite computation.

1. A finite model is a family of mass functions over one finite type;
   `model_space` makes each a `FinProbSpace`.
2. Sufficiency in the explicit form: a `q : X -> R` with
   `p θ x = q x · P_θ(T = T x)`. `sufficient_cond_prob` shows this is
   Gentle's definition: the conditional probability of `{x}` given
   `T = T x` is `q x`, free of `θ`.
3. Factorisation, forward: `g θ y = P_θ(T = y)`, `h = q`.
4. Backward: `q x = h x / Σ_{T x' = T x} h x'`, and `0` when that sum is
   `0` (then `h` vanishes on the fibre, so `p θ` does too).
5. Exponential families: forward factorisation with
   `g θ y = exp(η θ t(y) - A θ)`.

**Lemmas in build order.**

```coq
(* proposed *)
Class IsFiniteModel {Th X : Type} `{Finite X} (p : Th -> X -> R) := {
  model_nonneg : forall th x, 0 ≤ p th x ;
  model_sum : forall th, fsum (p th) = 1 }.

(* over {Th X Y : Type} `{Finite X} `{DecidablePaths X} `{DecidablePaths Y}
   (p : Th -> X -> R) `{!IsFiniteModel p} *)
Definition model_space (th : Th) : FinProbSpace
  := Build_FinProbSpace X _ (p th) (model_nonneg th) (model_sum th).
Definition fiber_mass (T : X -> Y) (th : Th) (y : Y) : R
  := fsum (fun x => if dec (T x = y) then p th x else 0).
Definition IsSufficient (T : X -> Y) : Type
  := {q : X -> R & forall th x, p th x = q x * fiber_mass T th (T x)}.
Lemma sufficient_cond_prob (T : X -> Y) (s : IsSufficient T) (th : Th) (x : X)
  (hpos : 0 < fiber_mass T th (T x))
  : cond_prob (model_space th) (fun w : X => if dec (w = x) then true else false)
      (fun w : X => if dec (T w = T x) then true else false) = s.1 x.
Theorem factorisation (T : X -> Y)
  : IsSufficient T
    <-> merely {g : Th -> Y -> R & {h : X -> R & prod (forall x, 0 ≤ h x)
                  (forall th x, p th x = g th (T x) * h x)}}.
Corollary exp_family_sufficient (T : X -> Y) (t : Y -> R) (eta A : Th -> R) (h : X -> R)
  (hh : forall x, 0 ≤ h x) (hp : forall th x, p th x = h x * exp (eta th * t (T x) - A th))
  : IsSufficient T.
```

**Already in Quince.** `Probability/FiniteSpace` (`FinProbSpace`,
`prob`, events as `X -> Bool`), `Conditional` (`cond_prob`,
`cond_prob_mult`), `Expectation`, `Combinatorics/FiniteSum`
(`fsum`, `fsum_ext`, `fsum_swap`, `fsum_single`). `StatsBook/`'s
Bernoulli and binomial files are out of reach: `Statistics/` may not
import `StatsBook/`.

**Obstacles.**

- `FinProbSpace` packs its outcome type (a bundled record, against
  `hierarchy.md`'s explicit-carrier rule); `IsFiniteModel` keeps `X`
  explicit and builds the record per member, so the model's members
  share a carrier visibly.
- `Finite X` does not give `DecidablePaths X` by instance search here;
  the section asks for both.
- The backward direction divides by a fibre sum; branch on
  `0 < Σ h` by the decidable order of `R`, no `ExcludedMiddle`.
- An example to pin the definition: `n` Bernoulli trials,
  `X = Fin n -> Bool`, the number of successes sufficient.

**Split.** One batch.
Landed 2026-11-01: `Statistics/Sufficiency`. The masses' laws are
`FiniteSpace.IsFinProbMass` at each member, not a new class; the
conditional-law form is `IsCondFree`, equivalent to `IsSufficient`
(`sufficient_iff_cond_free`); the factorisation's `h` is `q` cut at
`0` (`Rmax 0 q`), and its backward half, `sufficient_of_factor`, needs
no law of the masses. The example is two trials, not `n`.

**Checked against.** Gentle pp. 169, 222 and 337 (text; p. 222 rendered,
again 2026-11-01 with p. 170); Casella and Berger not read; the
statements typechecked at `05b6a89`.

## Sufficiency (b)

**Statements.** Gentle, Theorem 3.8 (Rao–Blackwell, p. 264): for convex
loss, `T` sufficient and `T₀` of finite risk, `T_RB = E(T₀ | T)` has
risk at most that of `T₀` for every member. The general factorisation
(Gentle's Theorem 3.1, p. 222, for dominated families) is the
Halmos–Savage theorem; its name and proof route are from memory. The
row's Lehmann and Casella, chapter 1, was not read.

**Route.** Squared-error loss first; it needs no Jensen.

1. Sufficiency for a family on one measurable space: a single
   `G`-measurable `k` that is a version of `E_θ(T₀ | G)` for every `θ`,
   stated by integrals over the sets of `G` as
   `Measure/CondExpRealFactor` states conditional expectations.
2. The mean: take `A = ⊤`.
3. The variance: `T₀ - k` is orthogonal under every `P_θ` to every
   bounded `G`-measurable variable (`integral_factor_of_sets`), and to
   `k - g θ` after truncation and dominated convergence, so
   `E (T₀ - g θ)² = E (k - g θ)² + E (T₀ - k)²`.
4. Later: dominated families. With a dominating measure, `G = σ(T)` is
   sufficient when the densities factor through `T` (the easy
   direction needs only conditional expectations under the dominating
   measure); the converse needs Radon–Nikodym derivatives of each
   `P_θ` restricted to `G`.

**Lemmas in build order.**

```coq
(* over `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X Th : Type}
   `{IsSigmaAlgebra X} (P : Th -> (X -> HProp) -> R) `{forall th, IsProbabilityMeasure (P th)}
   (G : (X -> HProp) -> Type) (sG : @IsSigmaAlgebra X G) (sub : forall U, G U -> is_measurable U) *)
(* proposed *)
Definition IsSufficientFor (T0 : X -> R) : Type
  := {k : X -> R & prod (@IsMeasurableMap X R G _ k)
        (forall th A, G A -> integral (pmeasure (P th)) (fun x => T0 x * rind A x)
                              = integral (pmeasure (P th)) (fun x => k x * rind A x))}.
Theorem rao_blackwell_mean (T0 : X -> R) `{!IsMeasurableMap T0}
  `{forall th, IsIntegrable (pmeasure (P th)) (fun x => T0 x * T0 x)}
  (s : IsSufficientFor T0) (th : Th)
  : expectation (P th) s.1 = expectation (P th) T0.
Theorem rao_blackwell (T0 : X -> R) `{!IsMeasurableMap T0}
  `{forall th, IsIntegrable (pmeasure (P th)) (fun x => T0 x * T0 x)}
  (s : IsSufficientFor T0) (g : Th -> R) (th : Th)
  : expectation (P th) (fun x => (s.1 x - g th) * (s.1 x - g th))
    ≤ expectation (P th) (fun x => (T0 x - g th) * (T0 x - g th)).
```

**Already in Quince.** `Measure/CondExpRealFactor.integral_factor_of_sets`
(step 3's orthogonality), `CondExpL2` (`cond_exp`, `cond_exp_norm_le`:
the projection does not raise the `L²` norm, a class-level form of
step 3), `CondExpL1` (`cond_exp1`, `is_cond_exp1_unique`),
`SubSigma` (`measurable_sub`, `integral_sub`), `IndicatorReal.rind`.

**Obstacles.**

- `CondExpL2` and `CondExpL1` work on `Lp` classes of one measure;
  each `P θ` has its own quotient, so a statistic common to the family
  must be a function, as `IsSufficientFor` has it, and classes are taken
  per `θ` only inside proofs.
- `k ∈ L²(P_θ)` is not assumed; derive it from `cond_exp_norm_le` and
  `is_cond_exp1_unique` (the class of `k` is the projection of `T₀`'s).
- Convex loss in general needs conditional Jensen, which section 6's
  conditional expectation rows do not have (row (b4) says "no
  factor-out or Jensen law yet").
- Step 4's converse needs section 13's Radon–Nikodym row, absent.

**Split.** (b1) steps 1–3, one batch; (b2) step 4, after Radon–Nikodym.
(b1) landed 2026-11-01: `Statistics/RaoBlackwell`, over a family of
finite measures `mu θ` rather than probability measures. `IsCondExpOf`
asks `k` integrable as well; `k ∈ L²` is then proved, not assumed, by
step 3 on the truncations `trunc (k - c) n` of
`Measure/IntegrableTruncation` (`trunc_risk_le`) and `Integral`'s
`lintegral_sup_seq` (`risk_lintegral_le`), so `CondExpL2` is not used.
(b2) starts at step 4.
(b2) landed 2026-11-01: `Statistics/DensityVersion` (`cond_exp_of_density`:
a version under `ν` is one under `g · ν` for `G`-measurable `g ≥ 0`,
`k g ∈ L¹(ν)` proved by truncating `g` against `sgn k`) and
`Statistics/DominatedSufficiency` (`IsSufficientSigma`, the easy
direction `sufficient_of_density` and `sufficient_of_density_factor` with `h`
integrable, and `density_of_sufficient` for a family dominated by one
of its members, through `radon_nikodym` on `G` and
`Measure/MeasureAgree`). (b3) is the general converse: by the
Halmos–Savage lemma, a family dominated by a σ-finite measure is
equivalent to `λ = Σ cᵢ P_θᵢ`; a common version is then a version under
`λ` (sum the defining identities over `i`), and `density_of_sufficient`'s
proof applies with `λ` in place of `mu θ₀`.
(b3) was split 2026-11-02. (b3a) landed: `Statistics/HalmosSavage`
(`halmos_savage`: a sequence `θᵢ` whose common null sets are null for
every member, for a σ-finite dominating `ν`; members finite, `Th` a set
and inhabited). (b3b) remains: a countable sum of measures
`λ = Σ 2⁻ⁱ P_θᵢ / (1 + P_θᵢ ⊤)` (a measure, with
`∫ f dλ = Σ cᵢ ∫ f dP_θᵢ` for `f ≥ 0`, by the approximation pattern of
`Measure/MeasurePlus`); common versions clamped to `[0, 1]`
(`IntegrableSets.ae_nonneg_of_sets` gives `0 ≤ k ≤ 1` a.e. under each
member, `IntegralAE.integral_ae_eq` keeps the set integrals), so that
they are versions under `λ`; then `density_of_sufficient`'s proof with
`λ` for `mu θ₀`.
(b3b) landed 2026-11-02: `Measure/MeasureSum` (`measure_sum`, a measure
by `sup_seq_esum`; `lintegral_measure_sum`; `integral_measure_sum_eq`,
equal integrals against every term giving equal integrals against the
sum, through positive and negative parts) and `Statistics/DominatedFactor`.
Each term of `λ` is `with_density (P_θᵢ) cᵢ`, not `cᵢ · P_θᵢ`, so that
`λ U` is finite for every `U`, measurable or not, as the `hfin`
hypotheses of `RaoBlackwell` and `DominatedSufficiency` ask; a common
version is clamped (`cond_exp_clamp`), is a version under each term by
`cond_exp_of_density` at a constant density, and under `λ`
(`cond_exp_hs`). Rather than rerun `density_of_sufficient`'s proof, the
family with `λ` adjoined (`hs_family`, over `Th + Unit`) is sufficient
and dominated by `λ`, so `density_of_sufficient` applies to it as is.
`factor_of_sufficient` is Gentle's form `dP_θ = f_θ · h dν`, `h = dλ/dν`.

**Checked against.** Gentle pp. 222 and 264 (text); Lehmann and Casella
not read; Halmos–Savage from memory; the statements typechecked at
`05b6a89`.

## Fisher information and the Cramér–Rao bound

**Statements.** Gentle, (1.83) (p. 43): the Fisher information
`I(θ) = E_θ (∂ log f / ∂θ)(∂ log f / ∂θ)ᵀ`; section 2.3.1 (p. 168): the
regularity conditions (parameter space convex with an open set,
first and second derivatives of `f_θ(x)` finite and the second
continuous in `θ`, support independent of `θ`), which "ensure that
integration and differentiation can be interchanged twice"; Theorem 3.7
(the information inequality, p. 234): for a scalar statistic `T` with
finite second moment whose mean can be differentiated under the
integral, `V(T) ≥ (∂E T/∂θ)ᵀ I(θ)⁻¹ (∂E T/∂θ)`, by the covariance
inequality. The row's Lehmann and Casella, chapter 2, was not read.

**Route.**

1. Differentiation under the Lebesgue integral: for `f s` integrable,
   derivable in `s` with derivative `f' s`, and `|f' s| ≤ g` integrable
   for `|s - θ| < δ`, the derivative of `∫ f s` at `θ` is `∫ f' θ`. By
   the mean value theorem the difference quotients are dominated by `g`,
   and dominated convergence along every sequence `sₙ → θ` gives the
   limit (sequential characterisation of `derivable_pt_lim`).
2. A regular model: positive densities `p θ` over a measure `μ`, each
   integral `1`, derivable in `θ`. Gentle's common-support condition
   becomes positivity, which makes the score `p'/p` total.
3. `E_θ score = 0`: differentiate `∫ p s = 1`.
4. `Cov_θ(T, score) = d/dθ E_θ T`: differentiate `∫ T p s`, subtract
   `E T · E score = 0`.
5. Cauchy–Schwarz for the measure `p θ · μ` (Hölder at `2, 2`):
   `Cov² ≤ Var T · I(θ)`. Stated as a product, so `I(θ) = 0` needs no
   case.

**Lemmas in build order.**

```coq
(* over `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}
   (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu} *)
Theorem derivable_integral (f f' : R -> X -> R) (th : R)
  `{forall s, IsMeasurableMap (f s)} `{forall s, IsIntegrable mu (f s)}
  `{forall s, IsMeasurableMap (f' s)}
  (hd : forall s x, derivable_pt_lim (fun u => f u x) s (f' s x))
  (g : X -> R) `{!IsIntegrable mu g} (delta : R) (hdelta : 0 < delta)
  (hdom : forall s x, Rabs (s - th) < delta -> Rabs (f' s x) ≤ g x)
  : prod (IsIntegrable mu (f' th)) (derivable_pt_lim (fun s => integral mu (f s)) th (integral mu (f' th))).

(* proposed *)
Class IsRegularModel `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X}
  (mu : (X -> HProp) -> ennreal) (p p' : R -> X -> R) := {
  regular_measurable : forall th, IsMeasurableMap (p th) ;
  regular_measurable' : forall th, IsMeasurableMap (p' th) ;
  regular_pos : forall th x, 0 < p th x ;
  regular_integrable : forall th, IsIntegrable mu (p th) ;
  regular_total : forall th, integral mu (p th) = 1 ;
  regular_derivative : forall th x, derivable_pt_lim (fun s => p s x) th (p' th x) }.

(* adding (p p' : R -> X -> R) `{!IsRegularModel mu p p'} *)
Definition score (th : R) (x : X) : R := p' th x / p th x.
Definition model_expect (th : R) (T : X -> R) : R := integral mu (fun x => T x * p th x).
Definition fisher_info (th : R) : R := model_expect th (fun x => score th x * score th x).
Lemma score_mean (th : R) (g : X -> R) `{!IsIntegrable mu g} (delta : R) (hdelta : 0 < delta)
  (hdom : forall s x, Rabs (s - th) < delta -> Rabs (p' s x) ≤ g x)
  : model_expect th (score th) = 0.
Lemma score_covariance (T : X -> R) `{!IsMeasurableMap T} (th e : R)
  (he : derivable_pt_lim (fun s => model_expect s T) th e)
  (h0 : model_expect th (score th) = 0)
  : model_expect th (fun x => (T x - model_expect th T) * score th x) = e.
Theorem cramer_rao (T : X -> R) `{!IsMeasurableMap T} (th e : R)
  `{!IsIntegrable mu (fun x => T x * T x * p th x)}
  `{!IsIntegrable mu (fun x => score th x * score th x * p th x)}
  (he : derivable_pt_lim (fun s => model_expect s T) th e)
  (h0 : model_expect th (score th) = 0)
  : e * e ≤ model_expect th (fun x => (T x - model_expect th T) * (T x - model_expect th T))
            * fisher_info th.
```

**Already in Quince.** `Measure/DominatedConvergence.dominated_convergence`,
`Analysis/MeanValue.MVT`, `Measure/Holder.holder` and
`integrable_mult_holder`, `Measure/WithDensity` (`with_density`,
`integral_with_density`: `model_expect` is the integral under
`with_density mu (p th)`), `Analysis/ParamDerivative.param_derivative`
(the Riemann, compact-interval case; not a substitute for step 1).

**Obstacles.**

- `derivable_integral` is a measure-theory lemma used by three nodes
  here (this one, Lévy (a), maximum likelihood (b)); put it in
  `Measure/` in this node's first batch.
- `score` divides by `p`; positivity keeps `/` honest, but `field_paths`
  needs the side condition in its own normal form (`pitfalls.md`,
  ring_paths and field_paths).
- Integrability of `T * score * p` comes from Hölder; state it as a
  derived instance, not a hypothesis, where possible.
- Several parameters (Gentle's vector form) wait on matrices of
  integrals; the one-parameter case is the node.

**Split.** (a) step 1, one batch in `Measure/`; (b) steps 2–5, one
batch.

**Landed (a)** 2026-11-02: `Measure/DerivableIntegral.derivable_integral`
as stated above, with `hf : forall s, IsIntegrable mu (f s)` and no
measurability hypothesis on `f'` (dominated convergence gives the
limit's integrability), under `HasTrChoice 0 nat`: a limit along every
sequence is a limit only by choosing a bad point for each `n`
(`limit_pt_of_seq`). The local mean value bound is
`abs_increment_le_near`. Step 3 onward takes the same choice instance.

**Checked against.** Gentle pp. 43, 168 and 234 (text); Lehmann and
Casella not read; the statements typechecked at `05b6a89`.

**Landed (b)** 2026-11-02: `Statistics/FisherInformation`
(`IsRegularModel`, `score`, `model_expect`, `fisher_info`,
`quadratic_cauchy_schwarz`, `integrable_weighted_cross`,
`weighted_cauchy_schwarz`, `score_times`, `integral_derivative_zero`,
`score_mean`, `score_covariance`, `cramer_rao`). Steps 2–5 held, with
three changes to the lemma list. `IsRegularModel` drops
`regular_measurable`, which `regular_integrable` gives. The covariance
identity cannot follow from a bare `he : derivable_pt_lim … e`: it needs
local domination of `p'` (by `g`) and of `T p'` (by `g_T`) to
differentiate under the integral, so `score_covariance` takes those and
concludes the derivative, and `cramer_rao` takes them beside `he`,
identified with it by `uniqueness_limite`. Cauchy–Schwarz is not
Hölder: `0 ≤ ∫ (u - l v)² w` for all `l` and the discriminant
(`quadratic_cauchy_schwarz`, cases `B = 0` and `B > 0`), with `|u v w|`
dominated by `u² w + v² w`. Integrability of `(T - E T)² p` comes from
`T² p` and `p` by domination with `2 T² p + 2 m² p`. Rewriting
`integral_plus` and `integral_scal` without their function arguments
leaves instance goals; name the functions. Gentle's Theorem 3.7 is on
p. 234 of the ©2000–2025 PDF (rendered 2026-11-02).

## Maximum likelihood (a)

**Statements.** Wellner, Statistics 581, "Revision of Section 4.4:
Consistency of Maximum Likelihood Estimates" (University of
Washington handout, 2001-11-30), Theorem 3 (Wald, 1949; p. 5): for
i.i.d. observations with density `p(x, θ₀)` over `ν`, if (a) `Θ` is
compact, (b) `p(x, ·)` is upper semicontinuous for all `x`, (c)
`log p(x, θ) - log p(x, θ₀) ≤ F(x)` with `E F < ∞`, (d) the local
suprema `sup_{|θ' - θ| < ρ} p(x, θ')` are measurable for small `ρ`, and
(e) `θ` is identifiable, then every sequence of maximum likelihood
estimates converges to `θ₀` almost surely. The engine is Theorem 2
(p. 2): under (a)–(d) for a function `f(x, θ)`,
`limsup sup_θ ℙₙ f(·, θ) ≤ sup_θ E f(·, θ)` almost surely (the PDF text
reads "upper 1" in (b); the rendered page shows the same glyph run,
and the hypothesis is upper semicontinuity, as Theorem 3 (b) says).
The handout credits Ferguson, chapters 16–17. The row's van der Vaart,
chapter 5, was not read here.

**Route.** Wellner's proof, in this hint's words.

1. Lemma 1 (p. 4) shape: for fixed `θ`, as `ρ ↓ 0` the expectation of
   the local supremum `ψ(·, θ, ρ)` decreases to `E f(·, θ)`, by upper
   semicontinuity and monotone convergence under the bound `F`.
2. Strict Gibbs: `E_{θ₀} log (p θ / p θ₀) = -KL < 0` for `θ ≠ θ₀`, from
   identifiability. `DensityKL.kl_nonneg` gives `≤ 0`; strictness is
   new.
3. Theorem 2 on the compact `S = {θ | d(θ, θ₀) ≥ ρ}`: each `θ ∈ S` has
   a ball where `E ψ < 0` (steps 1–2); finitely many balls cover `S`
   (`IsCompact`, an open-cover statement, so no sequential compactness
   is needed); the strong law on each ball's `ψ`, finitely many null
   sets, gives `limsup sup_S (ℓₙ(θ) - ℓₙ(θ₀))/n < 0`.
4. A maximiser has `ℓₙ(θ̂ₙ) ≥ ℓₙ(θ₀)`, so eventually `θ̂ₙ ∉ S`; take
   `ρ = 1/(k+1)` and a countable union of null sets.

**Lemmas in build order.**

```coq
(* over `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X Th : Type} `{IsSigmaAlgebra X}
   (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P} (dTh : Th -> Th -> R) `{!IsMetric dTh}
   (d : Th -> Density) (th0 : Th) `{forall th, IsMeasurableMap (dens (d th))}
   (f : nat -> X -> R) (hm : forall k, IsMeasurableMap (f k))
   (hind : forall i j, i <> j -> IndependentRV P (f i) (f j))
   (hlaw : forall k, law P (f k) = dprob (d th0)), and Local Instance Open Th := open_metric dTh *)
Definition log_lik (n : nat) (th : Th) (x : X) : R
  := sum_range (fun k => ln (dens (d th) (f k x))) (S n).
Definition is_mle (n : nat) (that : X -> Th) : Type
  := forall x th, log_lik n th x ≤ log_lik n (that x) x.
Definition local_sup_measurable : Type
  := forall th rho, 0 < rho -> {s : R -> R & prod (IsMeasurableMap s)
       (forall y, is_lub (fun v => merely {th' : Th & prod (dTh th th' < rho)
                                 (v = ln (dens (d th') y) - ln (dens (d th0) y))}) (s y))}.
Lemma kl_pos (th : Th) (hne : th <> th0) (hpos : forall th y, 0 < dens (d th) y) (k : R)
  (hk : is_kl (d th0) (d th) k) (hid : forall th, (forall y, dens (d th) y = dens (d th0) y) -> th = th0)
  : 0 < k.
Theorem uniform_upper (S0 : Th -> HProp) (cS : IsCompact S0) (g : Th -> R) (bound : R)
  (hg : forall th, S0 th -> g th ≤ bound)
  : {N : X -> HProp & prod (prod (is_measurable N) (P N = 0)) (forall x, ~ N x
      -> forall eps, 0 < eps -> merely {M : nat & forall n th, (M <= n)%nat -> S0 th
         -> (log_lik n th x - log_lik n th0 x) * / INR (S n) ≤ bound + eps})}.
Theorem wald_consistency (cTh : IsCompact (⊤ : Th -> HProp)) (that : nat -> X -> Th)
  (hmle : forall n, is_mle n (that n))
  : {N : X -> HProp & prod (prod (is_measurable N) (P N = 0))
      (forall x, ~ N x -> forall eps, 0 < eps
         -> merely {M : nat & forall n, (M <= n)%nat -> dTh (that n x) th0 < eps})}.
```

`uniform_upper` and `wald_consistency` as typechecked omit Wellner's
hypotheses (b)–(e) (upper semicontinuity, the bound `F`,
`local_sup_measurable`, identifiability and positivity); a batch adds
them as section hypotheses, and `uniform_upper`'s `g` is then the
expectation of `log (p θ / p θ₀)`.

**Already in Quince.** `Probability/Etemadi.etemadi` (the strong law
with a finite mean, pairwise independence, returning its null set as
data), `NullEvents` (`null_join`, `null_sup`), `Topology/Compact`
(`IsCompact`, `covers`), `Metric` (`open_metric`, `ball`,
`open_ball`), `DensityKL` (`is_kl`, `kl_nonneg`, `kl_self`),
`DensityMeasure.expectation_density` (densities' improper integrals as
expectations), `Reals/Completeness.is_lub`, `Analysis/Ln.ln`.

**Obstacles.**

- `ln` is an axiom (known defect S5-8, taken before nodes); positivity
  of every density keeps `ln` on its domain. Wald allows zeros; a
  later batch can drop positivity by working with `log` into `[-∞, ∞)`.
- `DensityKL` lives in the Riemann-improper world (`Density`,
  `is_improper`), the strong law in the Lebesgue one;
  `expectation_density` crosses, and needs the integrand measurable and
  integrable under `dprob`.
- The local suprema are suprema over uncountable balls; Wellner's (d)
  makes their measurability a hypothesis, kept here as
  `local_sup_measurable`.
- Scope: the row's "section 12's compact metric spaces" is more than
  the proof uses. Open-cover compactness (`Topology/Compact`) is present
  and is what step 3 needs.

**Split.** (a1) steps 1–2, one batch; (a2) steps 3–4, one batch.

**Landed (a1)** 2026-11-02: `Statistics/Affinity` (`hellinger_affinity`,
`affinity_le_one`, `affinity_one_ae`, `truncated_gibbs`,
`truncated_gibbs_gap`) and `Statistics/WaldLocal` (`llr`,
`IsLocalSup`, `local_sup_cv`, `local_sup_negative`). Departures from
the plan above:

- The model is FisherInformation's: positive `p θ` over a measure `μ`
  on any `X`, `integral mu (p θ) = 1`, not `Density` over `R`; so
  neither `DensityKL` nor `expectation_density` is used.
- Strict Gibbs is not `kl_pos`. Wellner's `g(θ)` may be `-∞`, so the
  log-likelihood ratio is truncated below at `ln c`, and the bound is
  `∫ max(ln c, llr θ) p θ₀ ≤ 2 (A - 1 + √c)` with the affinity
  `A = ∫ √(p θ · p θ₀) < 1`; `√c = (1 - A)/2` makes it negative.
  Identifiability is Wellner's (e): `ae mu (p θ = p θ₀) -> θ = θ₀`.
- Wellner's (d) is a hypothesis: measurable `ψ n` with
  `IsLocalSup dTh p θ₀ θ (/ INR (S n)) (ψ n)`, a least upper bound
  of `llr θ'` over `dTh θ θ' < 1/(n+1)`. (b) is
  `p θ' x < p θ x + ε` for `dTh θ θ' < δ`; (c) is `llr θ' ≤ F` with
  `F · p θ₀` integrable. `dTh θ θ = 0` is assumed, no metric class.
- Dominated convergence (`|max(ln c, ψ n) p θ₀| ≤ |F p θ₀| + |ln c|
  p θ₀`) replaces monotone convergence.

`local_sup_negative` returns, merely, `n` and `c > 0` with
`∫ max(ln c, ψ n) p θ₀ dμ < 0`. For (a2): the observations are
`Y k : Ω → X` with law `with_density mu (p θ₀)`, and the strong law
(`Etemadi.etemadi`) runs on the real variables `max(ln c, ψ n) ∘ Y k`,
so (a2) needs independence of composites (`independent_compose`, per
(a1) above, for real variables; check it for `X`-valued ones) and
`E [g ∘ Y] = ∫ g p θ₀ dμ` (`WithDensity.integral_with_density` after
the law's change of variables). The cover is of
`{θ | ρ ≤ dTh θ₀ θ}`, which needs a closed subset of a compact space
to be compact.

**Checked against.** Wellner's handout pp. 2, 4–5 (text; p. 2
rendered); van der Vaart not read; the statements typechecked at
`05b6a89`.

**Landed (a2)** 2026-11-02: `Statistics/WaldSample`
(`PairwiseIndependentObs`, `EventuallyAS`, `eventually_as_trivial`,
`eventually_as_list`, since S22-4 (a) `ae (pmeasure P)` of an eventual
property and `ae_eventually_list`, `sample_expectation`, `sample_integrable`,
`sample_average_cv`) and `Statistics/WaldConsistency` (`log_lik`,
`IsMLE`, `WaldBall`, `wald_trunc`, `wald_cover`, `wald_ball_negative`,
`wald_separation`, `wald_consistency`); `WaldLocal` gained
`truncated_sup_bound` and `truncated_sup_integrable`. Departures:

- No closed-subset compactness: for each `ρ` the cover is of all of
  `Θ`, by `B(θ₀, ρ)` and the balls of `local_sup_negative`; a point at
  distance `≥ ρ` cannot lie in `B(θ₀, ρ)`, so it lies in a Wald ball.
  (`Compact.compact_meet_closed` exists if a later batch wants
  Wellner's `S`.)
- Independence of `X`-valued observations is a definition here
  (`PairwiseIndependentObs`, events `Y i ∈ A`, `Y j ∈ B`); the real
  composites' `IndependentRV` is then definitional. Identical
  distribution is `pushforward (Y k) P = pushforward (Y O) P` on every
  subset: Etemadi's `law` equality is on every subset, and `P` is only
  known non-negative on measurable ones, so `of_real_inj` cannot get it
  from equal `epushforward`s.
- `wald_consistency` is `merely`: the finite subcover is merely given,
  and the null sets over `ρ = 1/(r+1)` are chosen by `HasTrChoice 0
  nat`; `ae (pmeasure P)` of a proposition is a set
  (`AlmostEverywhere.ishset_ae`, which needs `Universes.TruncType` for
  `IsHSet HProp`).
- `IsCompact` is for `open_metric dTh`, which needs `IsMetric dTh`;
  `dist_self` replaces (a1)'s `hself`.

The finite subcover is on p. 3 of the handout (text, read 2026-11-02).

## Maximum likelihood (b)

**Statements.** Balakrishnan, 36-705 Intermediate Statistics, Lecture
19 (CMU, Fall 2019), Theorem 19.1 (p. 19-3): under fixed dimension,
three derivatives of `p(x; θ)` in `θ`, differentiation under the
integral, identifiability and `θ` interior,
`√n (θ̂ - θ) → N(0, 1/I(θ))`; the notes give a heuristic proof
(Taylor expansion of the score, the law of large numbers for the
second derivative, the central limit theorem for the score) and send
the reader to van der Vaart for rigour. The rigorous hypotheses below
(a third derivative of `log p` dominated by an integrable `M` near
`θ₀`, Cramér's conditions) are from memory of van der Vaart's Theorem
5.41; the row's chapter 5 was not read here.

**Route.**

1. The score sum `Σ ℓ'(θ₀, Xₖ) / √n` is asymptotically `N(0, I)`: the
   Lindeberg condition holds for i.i.d. summands with a finite second
   moment (dominated convergence), then `lindeberg_clt` and the delta
   method hint's `weak_conv_of_smooth`; rescale by `law_normal_scale`.
2. `(1/n) Σ ℓ''(θ₀, Xₖ) → -I` almost surely (`etemadi`).
3. Taylor with Lagrange remainder in `θ` on the event
   `{score_sum (θ̂ₙ) = 0, |θ̂ₙ - θ₀| < δ}`, whose probability tends to `1`:
   `0 = S'(θ₀) + (θ̂ₙ - θ₀) S''(θ₀) + (θ̂ₙ - θ₀)² S'''(θ̃)/2`, and
   `|S'''(θ̃)| ≤ Σ M(Xₖ)`.
4. Solve for `√n (θ̂ₙ - θ₀)`: a ratio whose numerator converges in law
   (step 1) and whose denominator converges in probability to `I`
   (steps 2–3 and consistency); Slutsky at law level
   (`weak_conv_of_close`) finishes.

**Lemmas in build order.**

```coq
(* over `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X}
   (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P} (l1 l2 l3 : R -> R -> R) (th0 delta : R)
   (f : nat -> X -> R) measurable, IndependentRVSeq P f, identically distributed;
   hd2/hd3 : l2, l3 the θ-derivatives of l1, l2; M integrable with |l3 th y| ≤ M y near th0;
   I > 0 with E l1 = 0, E l1² = I, E l2 = - I at th0;
   `{forall s (hs : 0 < s), IsMeasurableMap (dens (normal_density 0 s hs))} *)
Definition score_sum (n : nat) (th : R) (x : X) : R := sum_range (fun k => l1 th (f k x)) (S n).
Lemma lindeberg_iid (g : nat -> X -> R) `{forall k, IsMeasurableMap (g k)}
  (hl : forall k, law P (g k) = law P (g 0%nat))
  `{!IsIntegrable (pmeasure P) (fun x => g 0%nat x * g 0%nat x)} (eps : R) (he : 0 < eps)
  : Un_cv (fun n => lindeberg_sum P (fun k x => g k x / sqrt (INR (S n))) (S n) eps) 0.
Lemma law_normal_scale (c : R) (hc : 0 < c)
  : law (dprob (normal_density 0 1 Rlt_0_1)) (fun y => c * y) = dprob (normal_density 0 c hc).
Theorem mle_asymptotic_normal (that : nat -> X -> R) `{forall n, IsMeasurableMap (that n)}
  (hc : converges_in_probability P that (fun _ => th0))
  (hroot : Un_cv (fun n => P (fun x => Build_HProp (score_sum n (that n x) x = 0))) 1)
  (hs : 0 < / sqrt I)
  : weak_conv (fun n => law P (fun x => sqrt (INR (S n)) * (that n x - th0)))
      (dprob (normal_density 0 (/ sqrt I) hs)).
```

`l1` is `θ ↦ ∂ log p(y; θ)`; the batch ties it to the model by
`l1 th y = score th y` of the Fisher information hint, and gets
`E l1 = 0` and `E l1² = -E l2` from that hint's lemmas.

**Already in Quince.** `Lindeberg.lindeberg_clt`, `LindebergBound`
(`lindeberg_sum`, `row_sum`), `Etemadi.etemadi`, `Taylor.taylor_lagrange`,
`ConvergenceInProbability`, `Slutsky`, `DensityMeasure.dprob`,
`NormalDensity.normal_density`.

**Obstacles.**

- `law_normal_scale` equates two measures, a path between functions
  `(R -> HProp) -> R`; prove it on distribution functions and lift by
  `Measure/MeasureUnique`, or state the consumer on distribution
  functions.
- Measurability of `dens (normal_density 0 s hs)` for each `s` is a
  section hypothesis here; discharge it once by continuity
  (`continuity_normal`) and `borel_continuous_R`, built at the use site
  (`pitfalls.md`, Universes).
- The estimator's measurability is a hypothesis (an argmax need not be
  measurable without a selection theorem).
- Depends on the delta method hint's bridge and law-level Slutsky, the
  Fisher information hint's score identities, and (a) for consistency.

**Split.** (b1) step 1 with `lindeberg_iid` and `law_normal_scale`, one
batch in `Probability/`; (b2) steps 2–4, one batch.

**Checked against.** Balakrishnan's lecture 19, pp. 19-2 to 19-4
(text); Cramér's conditions and van der Vaart's Theorem 5.41 from
memory; the statements typechecked at `05b6a89`.

**Landed (b1)** 2026-11-02: `Probability/LindebergIid`
(`integrable_identical`, `scaled_tail`, `lindeberg_iid`),
`Probability/LindebergLevy` (`lindeberg_clt_weak`,
`measurable_div_div`, `lindeberg_levy`) and `Statistics/ScoreNormal`
(`sample_score_expectation`, `sample_score_integrable`, `score_clt`).
Departures:

- No `law_normal_scale`: `score_clt` and `lindeberg_levy` divide by
  `σ √(n + 1)` and converge to `N(0, 1)`, so (b2) should state
  `√(n I) (θ̂ₙ - θ₀) → N(0, 1)`, the standardised form, and needs no
  equality of measures. `Analysis/ImproperSubstitution` exists if the
  scaled form is wanted later.
- Identical distribution is `IdenticalLaws` (measurable sets) and
  independence `IndependentSeq`, from `Probability/IndependentSample`,
  not the hint's `law P (g k) = law P (g 0)`.
- `lindeberg_iid` takes `f k / √(n + 1)`; `lindeberg_levy` applies it to
  `f k / σ`. `ScoreNormal` assumes `p θ₀` and `score p p' θ₀`
  measurable, as `IsRegularModel` gives only `p'`.
- Universes: `lindeberg_clt` (so `lindeberg_clt_weak`) refuses a
  measurability proof of the array built by `measurable_real_mult` from
  the ambient σ-algebra; compose with the given `hm k` by
  `measurable_compose` (`lindeberg_levy`, `score_clt`).

For (b2): `ScoreNormal.score_clt` is step 1. `WaldSample.sample_average_cv`
gives step 2, but its hypotheses are `PairwiseIndependentObs` and equal
pushforwards on every subset, while `score_clt` takes `IndependentSeq`
and `IdenticalLaws` (measurable sets only); assume both forms, or
bridge them first (not checked whether Quince has the bridge). `Slutsky`
has `slutsky_plus` and `slutsky_mult` for step 4.

**Landed (b2a)** 2026-11-02: `Probability/SlutskyLaw`
(`weak_conv_mult_one`, `converges_in_probability_of_as`). `slutsky_mult`
and `slutsky_plus` take a limit `law P f0`, which `score_clt`'s `dprob`
is not; `weak_conv_mult_one` takes any law `Q0` but only multipliers
`g n → 1`, so (b2b) should normalise the denominator to tend to `1`
(divide by `I`), and use `weak_conv_of_close` for additive terms that
tend to `0` in probability, including the difference off the event
`{score sum at θ̂ₙ = 0, |θ̂ₙ - θ₀| < δ}`.

For (b2b), still needed: a second-order Taylor bound on an interval,
`|S(θ) - S(θ₀) - (θ - θ₀) S'(θ₀)| ≤ (θ - θ₀)² Σ M / 2` for
`|θ - θ₀| < δ`. `DerivativeBound.taylor1_bound` assumes the bound on
all of `R`; `Taylor.taylor_lagrange` goes through `derivs_upto`. The
measurability of the remainder at `θ̂ₙ` is another obstacle: keep it as
`S(θ̂ₙ) - S(θ₀) - (θ̂ₙ - θ₀) S'(θ₀)`, a combination of measurable maps,
not as a Lagrange point.

**Landed (b2b1)** 2026-11-02: `Analysis/TaylorLocal` (`derivative_local`,
`taylor_local`: `|l t - l a - (t - a) l' a| ≤ M (t - a)²` within `δ`, no
`½`), `Measure/MeasurableInverse` (`measurable_real_inv`, through
`/ 0 = 0` and the limit of `y / (y² + 1/(k+1))`) and
`Probability/ProbabilityAlgebra` (`prob_compl_cv`, `prob_join_cv`,
`close_off`, `converges_in_probability_plus_zero`,
`converges_in_probability_mult_zero`, `inv_clip`,
`converges_in_probability_inv_clip`). Route for (b2b2), with
`Δ = θ̂ₙ - θ₀`, `S₀ = Σ_{k≤n} ℓ'(θ₀, Y k)`, `D = Σ ℓ''(θ₀, Y k)`,
`R = Σ M(Y k)`, `c = √I √(n+1)`, `Tₙ = c Δ`, `Zₙ = S₀ / c`:

- `hₙ = (- D + (S₀ + Δ D) · / Δ) / ((n+1) I)`, measurable by
  `measurable_real_inv`. On `Eₙ` (where `S(θ̂ₙ) = 0`), `Tₙ hₙ = Zₙ`, also
  when `Δ = 0` (then `S₀ = 0`).
- On `Eₙ ∩ {|Δ| < δ}`, `S₀ + Δ D = -r` with `|r| ≤ Δ² R` (`taylor_local`
  summed), so `|hₙ - 1| ≤ |-D/((n+1)I) - 1| + |Δ| R/((n+1)I)`; the right
  side tends to `0` in probability (`converges_in_probability_of_as` on
  `sample_average_cv`, `mult_zero`, `plus_zero`), so `hₙ → 1` by
  `close_off` off `Eₙᶜ ∪ {|Δ| > δ/2}`.
- `Tₙ hₙ → N(0,1)`: close to `Zₙ` off `Eₙᶜ` (`close_off`,
  `weak_conv_of_close`, `score_clt`). Then `weak_conv_mult_one` with
  `inv_clip hₙ → 1`, and `Tₙ hₙ inv_clip hₙ = Tₙ` off `|hₙ - 1| > ½`.
- Hypotheses: assume `pushforward (Y k) P = pushforward (Y O) P` (all
  subsets, for `sample_average_cv`), which gives `IdenticalLaws`;
  `PairwiseIndependentObs` from `IndependentSeq` by
  `Independence.mutual_pairwise`; `E_θ₀ ℓ'' = - I` as a hypothesis
  (Quince has no second information identity).

**Landed (b2b2)** 2026-11-02: `Statistics/MLELocal` (`mle_factor`,
`mle_factor_mult`, `mle_factor_dist`, `measurable_mle_factor`,
`pairwise_of_independent_seq`, `score_sum_taylor`) and
`Statistics/MLENormal` (`mle_asymptotic_normal`), by the route above;
`ProbabilityAlgebra` gained `close_off_eq`. The theorem assumes
`E_θ₀ ℓ''(θ₀) = - I`, `0 < δ`, the all-subsets form of identical laws
and the measurability of `θ̂ₙ`, `ℓ''(θ₀, ·)` and `M`. Still open: the
second information identity `E ℓ'' = - I` from differentiation under
the integral (`Measure/DerivableIntegral`), which would remove that
hypothesis.

## The Neyman–Pearson lemma

**Statements.** Gentle, Theorem 7.1 (p. 518; no proof in the draft):
for `P₀`, `P₁` with densities over a common σ-finite measure and level
`α ∈ ]0, 1[`, (i) there is a test `δ` with `E_{P₀} δ = α` of the form
`1` where `L₁ > c L₀`, `γ` where `L₁ = c L₀`, `0` where `L₁ < c L₀`;
(ii) `δ` is most powerful; (iii) a test as powerful as `δ` agrees with
it `μ`-a.e. (the printed (7.15) writes `L(θ₁; X)` in its last line for
`L(P₁; X)`). The row's Lehmann and Romano, chapter 3, was not read.

**Route.**

1. Pointwise: for any test `φ` with values in `[0, 1]`,
   `(δ - φ)(p₁ - c p₀) ≥ 0`, by cases on the sign of `p₁ - c p₀`.
2. Integrate: `∫ (δ - φ) p₁ ≥ c ∫ (δ - φ) p₀ ≥ 0` when `φ` has level at
   most `δ`'s and `c ≥ 0`. This is (ii).
3. (i): `c ↦ P₀(p₁ > c p₀)` is non-increasing and right continuous
   (continuity from above), tends to `0` as `c → ∞` (where `p₀ > 0`
   the event shrinks to empty; where `p₀ = 0` it has `P₀`-measure
   `0`) and is at most `1` at `c = 0`. Take `c` the least value with
   `P₀(p₁ > c p₀) ≤ α` (completeness), and `γ` to fill the jump
   `P₀(p₁ = c p₀)`.
4. (iii) follows from equality in step 2: the integrand of step 1 is
   then `0` a.e.; a later batch.

**Lemmas in build order.**

```coq
(* over `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}
   (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu} (p0 p1 : X -> R), measurable, integrable,
   non-negative, each of integral 1 *)
Definition IsTest (phi : X -> R) : Type
  := prod (IsMeasurableMap phi) (forall x, prod (0 ≤ phi x) (phi x ≤ 1)).
Definition np_test (c gam : R) (x : X) : R
  := rind (fun y => Build_HProp (c * p0 y < p1 y)) x
     + gam * rind (fun y => Build_HProp (p1 y = c * p0 y)) x.
Lemma np_pointwise (c gam : R) (hg : 0 ≤ gam) (hg1 : gam ≤ 1) (phi : X -> R)
  (tphi : IsTest phi) (x : X)
  : 0 ≤ (np_test c gam x - phi x) * (p1 x - c * p0 x).
Theorem neyman_pearson (c gam : R) (hc : 0 ≤ c) (hg : 0 ≤ gam) (hg1 : gam ≤ 1)
  (phi : X -> R) (tphi : IsTest phi)
  (hlev : integral mu (fun x => phi x * p0 x) ≤ integral mu (fun x => np_test c gam x * p0 x))
  : integral mu (fun x => phi x * p1 x) ≤ integral mu (fun x => np_test c gam x * p1 x).
Theorem np_level_exists (alpha : R) (ha : 0 < alpha) (ha1 : alpha < 1)
  : merely {c : R & {gam : R & prod (prod (0 ≤ c) (prod (0 ≤ gam) (gam ≤ 1)))
      (integral mu (fun x => np_test c gam x * p0 x) = alpha)}}.
```

**Already in Quince.** `Measure/IndicatorReal.rind`, `IntegralLinear`
and monotonicity of `integral`, `Measure/WithDensity` (`with_density`,
`integral_with_density`: the hypotheses as measures),
`MeasureContinuity` (continuity from above, for step 3),
`Reals/Completeness`, `DistributionFunction.distribution_right_continuous`
(the same argument for a distribution function).

**Obstacles.**

- Scope: given the densities over a common measure, as Gentle states
  it, the lemma does not need Radon–Nikodym; the row's Radon–Nikodym
  prerequisite is only for producing densities from two arbitrary
  measures (`μ = P₀ + P₁`).
- `rind` of `Build_HProp (p1 y = c * p0 y)` needs `R` a set (it is) and
  measurability of the equality set, from measurability of `p1 - c p0`.
- Degenne's `testing_lower_bounds` (Lean) is for shapes only, behind the
  license gate.

**Split.** One batch for steps 1–3; step 4 in a later batch.

**Checked against.** Gentle p. 518 (text and rendered page); Lehmann
and Romano not read; the statements typechecked at `05b6a89`.

**Landed (a)** 2026-11-02: `Statistics/NeymanPearson` (`IsTest`,
`np_gap`, `np_reject`, `np_tie`, `np_test`, `np_pointwise`,
`neyman_pearson`), `Statistics/NeymanPearsonSize` (`np_size`,
`np_tie_mass`, `np_test_level`, `np_size_anti`, `np_size_small`,
`np_size_right`, `np_size_left`) and `Statistics/NeymanPearsonLevel`
(`np_size_zero`, `np_level_exists`), steps 1–3 of the route, with
`cv_eventually` and `cv_eventually_pos` added to `Analysis/LimitOrder`.
Departures: the test reads the sign of `p₁ - c p₀` (`level_gt` and
`measurable_real_eq` give measurability at once); step 3's limit at
infinity is replaced by Markov's bound `G(c) ≤ ∫ p₁ / c`, so no
dominated convergence is needed there; the infimum is `- sup` of the
negated set; and (i) returns a Σ, not `merely`, since `completeness`
returns one. Gentle p. 518 re-read (rendered page) on 2026-11-02.
Still open, as row (b): step 4, part (iii); note that it holds only
off `{p₁ = c p₀}` (on the tie set a most powerful test may randomise
differently), which Gentle's printed (iii) omits.

**Landed (b)** 2026-11-02: `Statistics/NeymanPearsonUnique`
(`np_product_split`, `integrable_np_product`, `np_gap_integral`,
`np_product_integral_zero`, `np_unique`, `np_unique_power`,
`np_unique_level`), step 4 of the route, and
`Statistics/NeymanPearsonLaws` (`np_dominating`, `IsLawDensity`,
`law_density_exists`, `np_densities_exist`, `law_density_expectation`,
`integrable_law_density`, `neyman_pearson_laws`, `np_unique_laws`), with
`ae_zero_of_integral` added to `Measure/IntegralAE`. (iii) is stated for
a test of level at most `δ`'s and power at least `δ`'s, and concludes
`φ = δ` `μ`-a.e. where `p₁ ≠ c p₀`; for `c > 0` it also has `δ`'s level.
The densities over `P₀ + P₁` come merely, under `HasTrChoice 0 nat`, as
`radon_nikodym` gives them. Lehmann and Romano still not read. Gentle
p. 518 re-read (rendered page) on 2026-11-02.

## The normal family

**Statements.** Gentle, section 2.9.1 (p. 186): the `d`-variate normal
`N_d(μ, Σ)` with density `(2π)^{-d/2} |Σ|^{-1/2} e^{-(x-μ)ᵀΣ⁻¹(x-μ)/2}`.
Table A.3 (p. 841): the χ²_ν density `y^{ν/2-1} e^{-y/2} / (Γ(ν/2) 2^{ν/2})`
on `y > 0` with mean `ν`; the `t` density
`Γ((ν+1)/2) / (Γ(ν/2) √(νπ)) (1 + y²/ν)^{-(ν+1)/2}`; the F density,
printed with `Γ(ν₁ + ν₂)` in the numerator where the usual constant is
`Γ((ν₁ + ν₂)/2)` (check before use). (1.126) (p. 57): `X²` for standard
normal `X` has the χ²₁ density. Cochran's theorems, pp. 430–432:
Theorem 5.10 (symmetric idempotent `A₁, …, A_k` summing to `I` have
`A_i A_j = 0` for `i ≠ j`), Theorem 5.11 (for symmetric `Aᵢ` with sum
`A`, any two of "A idempotent", "each `Aᵢ` idempotent", "`AᵢAⱼ = 0`"
imply the third), Theorem 5.13 (for `Y ~ N_d(μ, I)` and symmetric `Aᵢ`
of rank `rᵢ` summing to `I`, the `YᵀAᵢY` are independent noncentral
χ²). The row's Casella and Berger, chapter 5, was not read.

**Route.**

1. The χ² density on the reals as a `Density`, by `GammaReal.gamma`
   and the substitution `t = x/2` in Euler's integral; its mean by
   `gamma (s + 1) = s gamma s` (`GammaRecurrence`).
2. χ²₁ as the law of `Z²`: `P(Z² ≤ t) = 2 P(0 ≤ Z ≤ √t)`, then
   substitute `x = z²` (`ImproperSubstitution`); `GammaHalf` gives the
   constant `√π`.
3. Sums of independent normals are normal: by characteristic functions
   (Lévy (a) and (b)), the product of `e^{-σ₁²t²/2}` and
   `e^{-σ₂²t²/2}`. The density route needs convolution, an integral on
   `R²`.
4. Cochran's Theorem 5.10, by a route suggested here instead of
   Gentle's diagonalisation: for every `x`,
   `|x|² = Σ xᵀAᵢx = Σ |Aᵢx|²`; put `x = Aⱼ y` to get
   `Σ_{i ≠ j} |AᵢAⱼ y|² = 0`. No spectral theorem.
5. Later: the multivariate normal as the law of `μ + A Z` for
   independent standard normals `Z`, its linear forms normal (step 3),
   and its density once integration on `R`ⁿ and determinants meet
   (section 13's integration on `R`ⁿ (a), section 11's `Determinant`);
   Cochran's Theorem 5.13 needs orthonormal bases of the ranges, from
   section 11's spectral theorem.
6. The t and F densities, as quotients: (d4a)–(d4c), in the "Landed"
   paragraphs below.

**Lemmas in build order.**

```coq
(* over `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} *)
(* proposed *)
Definition chi2 (k : nat) (hk : 0 < INR k / 2) (x : R) : R
  := match LEM (Build_HProp (0 < x)) _ with
     | inl _ => Rpower x (INR k / 2 - 1) * exp (- (x / 2)) / (Rpower 2 (INR k / 2) * gamma (INR k / 2) hk)
     | inr _ => 0 end.
Theorem chi2_total (k : nat) (hk : 0 < INR k / 2) : is_improper (chi2 k hk) 1.
Theorem chi2_mean (k : nat) (hk : 0 < INR k / 2)
  : is_improper (fun x => x * chi2 k hk x) (INR k).
Lemma chi2_nonneg (k : nat) (hk : 0 < INR k / 2) (x : R) : 0 ≤ chi2 k hk x.
Definition chi2_density (k : nat) (hk : 0 < INR k / 2) : Density
  := Build_Density (chi2 k hk) (chi2_nonneg k hk) (chi2_total k hk).
Theorem chi2_one_law `{!IsMeasurableMap (dens (normal_density 0 1 Rlt_0_1))}
  (hk : 0 < INR 1 / 2) (F : R -> R) (hF : is_cdf (chi2_density 1 hk) F) (t : R)
  : distribution_function (law (dprob (normal_density 0 1 Rlt_0_1)) (fun y => y * y)) t = F t.

(* over a probability space P, with every normal density measurable *)
Theorem normal_add (Z1 Z2 : X -> R) `{!IsMeasurableMap Z1} `{!IsMeasurableMap Z2}
  (hi : IndependentRV P Z1 Z2) (m1 m2 s1 s2 : R) (h1 : 0 < s1) (h2 : 0 < s2)
  (l1 : law P Z1 = dprob (normal_density m1 s1 h1)) (l2 : law P Z2 = dprob (normal_density m2 s2 h2))
  (h12 : 0 < sqrt (s1 * s1 + s2 * s2)) (t : R)
  : distribution_function (law P (fun x => Z1 x + Z2 x)) t
    = distribution_function (dprob (normal_density (m1 + m2) (sqrt (s1 * s1 + s2 * s2)) h12)) t.

(* over `{Funext} *)
Theorem cochran_orthogonal {n k : nat} (A : Fin k -> matrix (R := R) n n)
  (hs : forall i, matrix_symmetric (A i)) (hid : forall i, matrix_mult (A i) (A i) = A i)
  (hsum : forall u v, sum_fin k (fun i => A i u v) = identity_matrix n u v)
  (i j : Fin k) (hij : i <> j) (u v : Fin n)
  : matrix_mult (A i) (A j) u v = 0.
```

**Already in Quince.** `Analysis/GammaReal` (`gamma`,
`gamma_nat_succ`), `GammaRecurrence`, `GammaHalf.gamma_half`,
`Rpower`, `ImproperLine.is_improper`, `ImproperSubstitution`,
`Probability/Density` (`Density`, `is_cdf`), `NormalDensity`
(`normal_density`, `normal_mean`, `normal_variance`),
`DensityMeasure.dprob`, `Algebra/Matrix` (`matrix`, `matrix_mult`,
`identity_matrix`), `MatrixTranspose` (`matrix_transpose`,
`matrix_trace`), `LinearAlgebra/Symmetric` (`matrix_symmetric`,
`gram`), `DotProduct.dot`, `Combinatorics/ListSum.sum_fin`.

**Obstacles.**

- `chi2` for `k = 1` has an integrable singularity at `0`, the case
  improper integrals at a finite end (closed 2026-10-21) were opened
  for; `GammaReal`'s `euler_head` is the model.
- `Rpower x y` is `exp (y ln x)`, defined for `x > 0` only in meaning;
  the `LEM` branch keeps it off `x ≤ 0`. `Analysis/RealPower.power`
  (`0` at zero) is the alternative.
- Numerals: `INR k / 2` avoids `nat` numerals above `4`
  (`pitfalls.md`, Notations).
- `normal_add` waits on Lévy (a) and (b); without them it is a
  convolution of densities on `R²`.
- Scope: the row lists "section 11's spectral theorem" for Cochran;
  the algebraic Theorem 5.10 does not need it (step 4), only the
  distributional Theorem 5.13 does.

**Split.** (a) steps 1–2, one batch; (b) step 4 (Cochran I and II), one
batch in `Statistics/` with `LinearAlgebra/`; (c) step 3 after Lévy;
(d) steps 5–6, the multivariate density, Cochran III, t and F, after
integration on `R`ⁿ (a), the spectral theorem and Gamma (d).

**Correction** 2026-11-02: step 1's `chi2_density` as a `Density` cannot
be built for `k = 1`: `Density`'s `dens_total` is `is_improper`, which
asks for Riemann integrability on every bounded interval, and
`x^{-1/2} e^{-x/2}` is unbounded at `0`. The map row was split into (a1)
(the gamma and χ² laws as Lebesgue densities), (a2) (χ²₁ as the law of
`Z²`), (b), (c) and (d) as above. For (a2), compare distribution
functions on the Lebesgue side: `P(Z² ≤ t) = 2 ∫_0^{√t} φ`, and the
substitution `x = z²` there is singular at `0`, so it needs the same
cut-off as `DensityHalfLine` or a change of variables for Lebesgue
integrals along `z ↦ z²` on `]0, ∞[`.

**Landed (a1)** 2026-11-02: `Probability/DensityHalfLine`
(`half_line`, `measurable_half_line`, `lintegral_improper_pos`: a map
continuous and non-negative on `]0, ∞[` with improper integrals on
`]0, 1]` and `[1, ∞[`, cut to `]0, ∞[`, is measurable with that Lebesgue
integral), `Statistics/GammaLaw` (`gamma_dens`, `gamma_dens_formula`,
`integral_euler`, `integral_gamma_dens`, `gamma_law`, `gamma_law_total`,
`gamma_dens_shift`, `gamma_dens_mean`) and `Statistics/ChiSquared`
(`chi2_dens`, `chi2_formula`, `chi2_total`, `chi2_mean`). The density is
`b / Γ(a)` times Euler's integrand at `b x`, so its mass is
`integral_dilate` applied to `Γ(a)`; the mean comes from
`x · dens(a, b) = (a / b) · dens(a + 1, b)`, with no second integral.
Gentle p. 841 re-read (rendered page).

**Landed (a2)** 2026-11-02: `Probability/HalfLineCdf`
(`lintegral_half_line_le`: a map continuous and non-negative on
`]0, ∞[` with improper integral `l` on `]0, t]`, cut to `]0, t]`, has
Lebesgue integral `l`) and `Statistics/ChiSquaredNormal` (`std_Phi`,
`sq_cdf`, `sq_dens`, `improper_sq_dens`, `chi2_one_dens`,
`normal_sq_le`, `chi2_one_law`). No substitution was needed: both
distribution functions are `Φ(√t) - Φ(-√t)`, the χ² side by
differentiating it. `chi2_one_law` compares distribution functions; the
equality of the two laws on every Borel set would need a uniqueness
theorem for measures with one distribution function.

**Landed (b)** 2026-11-02: `LinearAlgebra/SymmetricIdempotent`
(`idempotent`, `dot_apply_symmetric`, `matrix_ext_apply`,
`quad_form_idempotent`, `idempotent_contract`, `idempotent_of_cube`)
and `Statistics/Cochran` (`cochran_orthogonal`,
`cochran_idempotent_sum`, `cochran_idempotent_terms`, `cochran_one`),
over the reals, with the sum `A = A₁ + ⋯ + A_k` stated entrywise. Step
4's route needed one change: for idempotent `A ≠ I`, `|Aᵢ z|²` sums to
`zᵀAz = |Az|²`, which is at most `|z|²` by `idempotent_contract`.
Gentle's (a), (c) ⇒ (b) uses `A^{p+1} = A^p ⇒ A² = A`, which needs
diagonalisation in general; for symmetric `A` with `A³ = A²`,
`|A²x - Ax|² = 0` (`idempotent_of_cube`).

**Landed (c)** 2026-11-02: `Probability/NormalAffine`
(`normal_affine_at`, `expectation_normal_affine`:
`E_{N(m, s²)} g = E_{N(0, 1)} g(m + s ·)` for measurable `g`, by
`integral_translate` and `integral_dilate` on Lebesgue integrals, so no
improper Riemann substitution) and `Statistics/NormalSum`
(`normal_damp`, `char_fn_normal_affine`, `normal_damp_mult`,
`normal_add`), as step 3 and the proposed statement. Gentle's Table 1.1
(p. 59, rendered) states the sum rule.

**Landed (d1)** 2026-11-02: the row (d) was split into (d1) linear
forms, (d2) the law and density of `N_d(μ, Σ)`, (d3) Cochran's Theorem
5.13 and (d4) the t and F densities. (d1) is `Statistics/CharFnAffine`
(`char_fn_scale`, `phase`, `char_fn_shift`) and
`Statistics/GaussianLinear` (`linear_form`, `linear_form_measurable`,
`indep_next`, `char_fn_scaled_normal`, `char_fn_linear_form`,
`linear_form_normal`), over an independent sequence `Z : nat -> X -> R`
with `law P (Z k) = N(0, 1)`. For (d2), the coordinates of `μ + A Z` are
such forms, so each is normal; the joint law on `Fin d -> R` and its
density need section 13's `LinearIntegral` (`∫ f(A x) dx`) and the
product of `d` standard normal densities. Gentle's (1.130)–(1.131), p. 60
(rendered), derive the F density from two χ² laws, the route for (d4).
`Probability/NormalAffine`'s `measurable_normal_density` is now an
exported instance.

**Landed (d2a)** 2026-11-02: the row (d2) was split into (d2a), the
joint density of independent variables, and (d2b), the law of `μ + A Z`.
(d2a) is `Statistics/ProductDensity` (`vec_density f n y = Π fᵢ(yᵢ)`,
`measurable_vec_density`, `with_density_vec_box`) and
`Statistics/JointDensity` (`rv_vec Z n x i = Z (fin_to_nat i) x`,
`prob_rv_vec_box`, `joint_density`): for measurable `E ⊆ Fin n -> R`,
`pmeasure P (preimage (rv_vec Z n) E) = with_density (lebesgue_vec n)
(vec_density (fun k => dens (dd k)) n) E`, from `IndependentRVSeq P Z`
and `law P (Z k) = dprob (dd k)`. For (d2b): `P(μ + A Z ∈ E)` is that
integral over the preimage `{x : μ + A x ∈ E}`; `LinearIntegral`'s
`lintegral_linear` and the translation invariance in
`LebesgueVecInvariant` move it to `E`, giving the density
`|det A|⁻¹ φ_d(A⁻¹(x - μ))`; then `Σ = A Aᵀ` gives `|A⁻¹ v|² = vᵀΣ⁻¹v`
and `|det A| = |det Σ|^{1/2}`, and `Π φ(yᵢ) = (2π)^{-d/2} e^{-|y|²/2}`.
The universe pitfalls of 2026-11-02 under "Universes" in
docs/process/pitfalls.md apply to every integral over `lebesgue_vec`.

**Landed (d2b1)** 2026-11-02: the row (d2b) was split into (d2b1), the
density of `μ + A Z`, and (d2b2), its closed form. (d2b1) is
`Statistics/GaussianVector` (`vec_affine`, `gauss_affine`,
`std_normal_vec d = vec_density (fun _ => normal 0 1) d`,
`affine_density B μ x = |det B| φ_d(B (vec_shift μ x))`,
`gaussian_vector_density`): for `matrix_inverse A B` and measurable
`E`, `pmeasure P (preimage (gauss_affine A μ Z) E) = with_density
(lebesgue_vec d) (affine_density B μ) E`. For (d2b2): rewrite
`affine_density` pointwise; `Π φ(yᵢ) = (2π)^{-d/2} e^{-|y|²/2}` is a
`prod_fin` identity, `|B v|² = vᵀ Bᵀ B v = vᵀ Σ⁻¹ v` with `Σ = A Aᵀ`,
and `|det B| = |det Σ|^{-1/2}` from `DetMult.det_mult` and
`Determinant.det_transpose`; no measure theory is needed.

**Landed (d2b2)** 2026-11-02: `Statistics/MultivariateNormal`
(`gauss_cov A = A Aᵀ`, `mvn_density Σ S μ x = / sqrt (pow (2π) d * det Σ)
* exp (- quad_form S (vec_shift μ x) / 2)`, `std_normal_vec_formula`,
`quad_form_gram`, `matrix_inverse_unique`, `gauss_cov_inverse`,
`det_gauss_cov_pos`, `abs_det_inverse`, `affine_density_mvn`,
`gaussian_vector_mvn`). `S` is any inverse of `Σ`; it equals `Bᵀ B`.
For (d3): `quad_form` and `matrix_psd` are `LinearAlgebra/Semidefinite`'s.

**Landed (d3a)** 2026-11-02: the row (d3) was split into (d3a) the
noncentral χ² law, (d3b) Theorem 5.12's partial converse, (d3c) a common
orthonormal eigenbasis, (d3d) independence of functions of disjoint
coordinates and (d3e) Theorem 5.13. Gentle states Theorem 5.13 (p. 432,
rendered) for `Y ~ N_d(μ, I_d)` and symmetric `Aᵢ` of rank `rᵢ` with
`Σ Aᵢ = I_d`: the `YᵀAᵢY` are independent `χ²_{rᵢ}(μᵀAᵢμ)` iff
`Σ rᵢ = d`; Table A.3 (p. 841, rendered) gives `χ²_ν(λ)` the mean
`ν + λ`. (d3a) is `Statistics/NoncentralChiSquared` (`nc_chi2 r m E`,
`N_r(m, I)` of `{x : |x|² ∈ E}`; `measurable_sq_norm`,
`orthogonal_inverse`, `abs_det_orthogonal`, `std_normal_vec_orthogonal`,
`matrix_apply_vec_shift`, `orthogonal_swap`, `nc_chi2_rotate`,
`nc_chi2_invariant`, `nc_chi2_law`). Route for the rest:
(d3b) for symmetric `Aᵢ` with `Σ Aᵢ = I` and `Σ rank Aᵢ = d`
(`RankNullity.matrix_rank`, with `R_decpaths` as a local instance),
bases of the images concatenate to `d` vectors spanning `Rᵈ`, hence a
basis; so `x = Σ Aᵢ x` is the unique decomposition, and for `x` in the
image of `Aⱼ`, `Aⱼ x = x`, `Aᵢ x = 0`: `Aⱼ² = Aⱼ`, `AᵢAⱼ = 0`.
(d3c) `SpectralSymmetric.spectral_symmetric` on `A = Σ i·Aᵢ` gives an
orthogonal `Q` and eigenvalues `dⱼ`; `(l - dⱼ) Aₗ qⱼ = 0` puts each
column `qⱼ` in the image of exactly one `A_{b j}`, so `Aᵢ Q = Q Dᵢ`.
(d3d) for `Y = μ + Z` (`gauss_affine I μ Z`), `Y` and `μ + Q Z` have one
law (`gaussian_vector_mvn`, `gauss_cov Q = I`), and an event
`∩ {gᵢ(Y) ∈ Bᵢ}` is a preimage under `Y`, so independence passes from
`gᵢ(μ + Q Z)`; there `YᵀAᵢY` is `Σ_{b j = i} (Zⱼ + νⱼ)²`, `ν = Qᵀμ`, a
function of the coordinates in `b⁻¹(i)` of the independent sequence `Z`;
grouping them needs π-λ as in `Probability/SampleBlock`. (d3e) the law of
each `YᵀAᵢY` is `nc_chi2` (`nc_chi2_law` after reindexing the block,
`nc_chi2_invariant` for `|ν_{b⁻¹(i)}|² = μᵀAᵢμ`); the converse from
means, `Σ (rᵢ + δᵢ) = E YᵀY = d + |μ|²` and `Σ δᵢ = |μ|²`.

**Landed (d3b)** 2026-11-04: `LinearAlgebra/RankSum` (`fam_append`,
`fam_concat`, `rank_sum_le`: `rank (Σ Mᵢ) ≤ Σ rank Mᵢ` for an entrywise
sum, by the image bases put end to end; `idempotent_of_rank`: `C + A = I`
and `rank C + rank A ≤ n` give `A A = A`, as `ker A ⊆ Im C` with equal
dimensions) and `Statistics/CochranRank` (`cochran_rank_idempotent`,
needing no symmetry, and `cochran_rank`, which adds `cochran_one`). The
route differs from the (d3a) paragraph's: no concatenated basis of `Rᵈ`,
only `I - Aⱼ` as the sum with `Aⱼ` replaced by `0`. Rank sums are `nat`
`sum_fin`s under local `Plus nat`/`Zero nat` instances, as in
`Combinatorics/FinSubsets`. For (d3c), `cochran_rank` gives idempotent
`Aᵢ` with `AᵢAⱼ = 0`.

**Landed (d3c)** 2026-11-04: `LinearAlgebra/RankConj`
(`conj_diag_of_cols`, `rank_le_span`, `rank_outer_le_one`,
`rank_conj_indicator`, `sum_fin_fiber_sizes`) and `Statistics/CochranBasis`
(`cochran_weighted`, `cochran_label`, `cochran_common_basis`,
`cochran_basis`), by the (d3a) paragraph's route; `Dᵢ` is
`matrix_diag (fun j => kronecker k (b j) i)` and the size of `b⁻¹(i)` the
`nat` sum of `kronecker (R := nat) k (b j) i`. The weights are `of_nat`
of `fin_to_nat i`; `search_fin` finds the label. `Numbers/Nat` is
closed to these layers, so `nat` sums take local instances; under
`%nat`, `*` is `nat` multiplication, so write `leq a b` for a bound on
the rank of a real matrix written as a `fun`, and give
`kronecker (R := R)` when such a `fun` is an argument of a lemma. For
(d3d), `cochran_basis` gives `Q` and the blocks `b⁻¹(i)`.

**Landed (d3d1)** 2026-11-04: the row (d3d) was split into (d3d1), the
transfer along equal laws, and (d3d2), the grouping of disjoint
coordinate blocks. (d3d1) is `Probability/IndependentLaw`
(`preimage_sel_inter`, `independent_of_law`: for `V`, `V'` into any
measurable `W` with one law and measurable `gₖ : W -> R`,
`IndependentRVSeq` passes from `gₖ ∘ V'` to `gₖ ∘ V`) and
`Statistics/GaussianOrthogonal` (`gauss_cov_orthogonal`,
`measurable_gauss_affine`, `gauss_affine_orthogonal_law`,
`independent_gauss_rotate`: from `gₖ(gauss_affine Q μ Z)` to
`gₖ(gauss_affine I μ Z)`). For (d3d2): `IndependentRVSeq` is over `nat`
indices; a statement for blocks `b : Fin n -> nat` (labels past `k`
give constants) with `gᵢ` depending only on the coordinates in
`b⁻¹(i)` keeps that form. One route: the masked vectors
`Wᵢ = (j ↦ [b j = i] Z_j)` are an `IndependentSeq` in `Fin n -> R`, by
π-λ on boxes one index at a time as in `SampleBlock.block_independent`,
and `independent_seq_map` then gives the `gᵢ(Wᵢ)`.

**Landed (d3d2)** 2026-11-04: `Probability/IndependentGenerated`
(`MixedFamily`, `mutual_mixed_step`, `mutual_generated`: π-systems
`C k` of measurable events holding `⊤`, mutually independent when drawn
one from each, stay so on the generated σ-algebras; Durrett, 5th ed.,
Theorem 2.1.7, p. 46), `Probability/FibreSelection` (`fibre_sel`,
`label_sel`, `sel_prod_union`, `sel_prod_fibres`) and
`Probability/IndependentGroup` (`group_event`, `group_independent`,
`group_vec Z c n i`, the vector with `Z j` at the `j < n` with
`c j = i` and `0` elsewhere, `independent_group_vec`, an
`IndependentSeq` in `Fin n -> R`, and `independent_group_map`, an
`IndependentRVSeq` of measurable `gᵢ(group_vec … i)`; Durrett,
Theorems 2.1.9–2.1.10, p. 47). Labels are `c : nat -> nat`; for (d3e)
take `c = fin_extend 0 n (fun j => fin_to_nat (b j))` with
`JointDensity.fin_extend_at`, and write `YᵀAᵢY` at `μ + Q Z` as a
function of `group_vec Z c n i` (`(Qᵀμ)ⱼ` added on the block).

**Landed (d3e1)** 2026-11-04: the row (d3e) was split into (d3e1) the
independence, (d3e2) the laws and (d3e3) the converse with the mean.
(d3e1) is `Statistics/CochranIndependent` (`fin_extend_ge`,
`fin_of_lt`, `cochran_forms A l` = `fin_extend` of the `quad_form (A i)`
with `0` past `k`, `cochran_forms_at`, `measurable_quad_form`,
`cochran_form_block`: at `Q z + μ` the form of `Q Dᵢ Qᵀ` is
`Σ_j δ(b j, i) (zⱼ + νⱼ)²`, `ν = Qᵀμ`, by `quad_form_congr` with
`Q = (Qᵀ)ᵀ` and `quad_form_diag`; `cochran_labels b`, `cochran_block`,
`cochran_form_group`, and `cochran_independent`). For (d3e2): with
`cochran_basis`'s `Q`, `b` and `gauss_affine_orthogonal_law`, the law of
`YᵀAᵢY` is that of `cochran_block b ν (fin_to_nat i)` of the rotated
`Z`, a function of the `Zⱼ` with `b j = i`, of which there are
`rank Aᵢ`; reindexing that block to `Fin rᵢ` and `nc_chi2_law` give
`χ²_{rᵢ}(|ν_{b⁻¹(i)}|²)`; `μᵀAᵢμ = Σ_j δ(b j, i) νⱼ²` by
`quad_form_congr` and `quad_form_diag`, as in `cochran_form_block`.

**Landed (d3e2)** 2026-11-04: `Probability/IndependentReindex`
(`reindex_bound`, `independent_seq_reindex`: `k ↦ Z (σ k)` is independent
when `σ` has a left inverse, by `group_event_independent` with the
labels `τ`; `independent_seq_inj`, injective `σ` under excluded middle)
and `Statistics/CochranLaw` (`sum_fin_sub_enum`, `cochran_fibre`,
`cochran_fibre_count`, `cochran_noncentral_sum`, `cochran_index`, `t ↦ e t`
below `r` and `d + t` past it, `cochran_fibre_law`, `nc_chi2_transport`,
`cochran_law`: for `m : Fin (rank Aᵢ) -> R` with `|m|² = μᵀAᵢμ` the form
has the law `nc_chi2 (rank Aᵢ) m`, and `cochran_noncentrality`: such an
`m` exists). The fibre is listed by Combinatorics' `sub_enum`, not by a
permutation of `Fin d`. For (d3e3), the converse: the laws give
`E YᵀAᵢY = rᵢ + λᵢ` once the mean of `χ²_r(λ)` is known, and
`Σ YᵀAᵢY = YᵀY` has mean `d + |μ|²`, so `Σ rᵢ = d` follows from the
means alone; the mean of `χ²_r(λ)` is `Σ E(Zⱼ + mⱼ)² = r + |m|²`.

**Landed (d3e3)** 2026-11-04: `Statistics/NoncentralMean`
(`sum_fin_one`, `integrable_normal_id`, `normal_expectation_id`,
`normal_expectation_sq`, `normal_expectation_shift_sq`,
`integrable_sum_fin`, `expectation_sum_fin`, `expectation_same_law`,
`expectation_shift_sq`, `nc_chi2_mean_sum`, `nc_chi2_mean`: every random
variable on the space of `Z` with the law `χ²_r(|m|²)` is integrable with
mean `r + |m|²`) and `Statistics/CochranConverse` (`quad_form_sum`,
`quad_form_identity`, `INR_sum_fin`, `cochran_converse`; `INR_inj` moved to `Reals/Archimedean` on 2026-11-04). The
mean is stated for random variables on a space carrying `Z`, not as an
integral against the measure `nc_chi2 r m`, which would need a space
with an independent normal sequence or a Gaussian integral in `r`
dimensions. With (d3e1)–(d3e3) Gentle's Theorem 5.13 is complete.

**Landed (d4a)** 2026-11-04: the row (d4) was split into (d4a) the
density of a quotient, (d4b) the F density and (d4c) the t density.
(d4a) is `Probability/QuotientDensity`: `quotient_law` gives
`P(X/Y ∈ B) = ∫ 1_B(w) q(w) dw` with `q(w) = ∫ f_X(wv) f_Y(v) v dv`
in `[0, ∞]` (`quot_dens_e`), for independent `X`, `Y` (`IndependentRV`)
with laws `with_density lebesgue f_X`, `f_Y` on Borel sets and
`f_Y = 0` on `(-∞, 0]`; `quotient_density` turns it into
`with_density lebesgue q` when `q` is real. Its hypothesis `mXp`,
`(v, w) ↦ f_X(vw)` measurable on `R × R`, is separate from `f_X`
measurable (see docs/process/pitfalls.md, Universes). For (d4b), Gentle's
Example 1.15 (p. 60, rendered) takes `Y₁/Y₂` for independent χ²
variables: for `w > 0`, `q(w) ∝ w^{ν₁/2-1} ∫ v^{(ν₁+ν₂)/2-1}
e^{-(w+1)v/2} dv`, a Gamma integral (`GammaLaw.integral_gamma_dens`
with rate `(w+1)/2`), then `F = (ν₂/ν₁) W` by a dilation
(`lintegral_undilate`). For (d4c), `Z/√(V/ν)` needs the law of
`√(V/ν)` first.

**Landed (d4b)** 2026-11-04: `Statistics/FDensity`. `gamma_law_div`:
`Y/c` has law `Γ(a, bc)`. `gamma_ratio_law`: for independent `X` of law
`Γ(a₁, b₁)` and `Y` of law `Γ(a₂, b₂)`, `X/Y` has density
`gamma_ratio_dens`, `K(w) = b₁^{a₁} b₂^{a₂} Γ(a₁+a₂)/(Γ(a₁)Γ(a₂)) ·
w^{a₁-1}/(b₁w+b₂)^{a₁+a₂}` on `w > 0`. `f_law` is the law of
`(Y₁/m)/(Y₂/n)` for independent `χ²_m`, `χ²_n`, with density `f_dens`;
`f_dens_formula` is Table A.3's form, with `Γ((m+n)/2)` where the table
prints `Γ(ν₁+ν₂)`. The proof rescales only the numerator,
`(Y₁/(m/n))/Y₂`: feeding `gamma_law_div`'s output for `Y₂/n` into the
`Y` slot of `gamma_ratio_law` is a universe inconsistency even in a
term with no stated type. For (d4c), take `fY` the density of
`√(V/ν)` (a new transformation lemma: `x ↦ √(x/ν)` is increasing on
`x > 0`) and `fX` the standard normal density in `quotient_density`;
if its law lands in the `Y` slot, check the universes on a one-line
`exact` before building on it.

**Landed (d4c)** 2026-11-04: `Probability/QuotientMap` and
`Statistics/TDensity`. The route above, a density for `√(V/ν)`, was not
taken: it needs a change of variables through the square root, which
the library lacks. Instead `quotient_map_law` gives `X/g(Y)` the density
`w ↦ ∫ f_X(w g(v)) f_Y(v) g(v) dv` for `g > 0` on `(0, ∞)`, by
`quot_pair_law` at `(g(Y), X)` and `lintegral_pushforward` along `g`. At
`g(v) = √(v/ν)` the integrand is `t(w)` times the
`Γ((ν+1)/2, (1 + w²/ν)/2)` density at `v` (`t_integrand`), and `t_law`
gives `Z/√(V/ν)` the density `t_dens`, Table A.3's
`Γ((ν+1)/2)/(Γ(ν/2)√(νπ)) (1 + w²/ν)^{-(ν+1)/2}`. No universe clash:
`t_law` feeds `V`'s χ² law to `quotient_map_density` directly.

**Checked against.** Gentle pp. 24, 57, 59, 60, 186, 430–432 and 841 (text; pp. 24, 59, 60, 430, 432
and 841 rendered); step 4's route is this hint's; Casella and Berger
not read; the statements typechecked at `05b6a89`.

## Large deviations

**Statements.** Poisat, *Introduction to Large Deviations* (lecture
notes, Université Paris-Dauphine PSL, dated 2025-12-19), Theorem 1.1
(Cramér's theorem on the real line, p. 3): for i.i.d. real `Xᵢ` with
`M(λ) = E e^{λX₁} < ∞` for every `λ`, and `a > E X₁`,
`lim (1/n) log P(Σ Xᵢ ≥ an) = -I(a)` with
`I(a) = sup_λ (aλ - log M(λ))`. The notes' proof (pp. 3–4, as
exercises): the upper bound `P(Σ Xᵢ ≥ an) ≤ e^{-λan} M(λ)ⁿ` for
`λ ≥ 0` by Markov's inequality; the lower bound by the tilted law
`P_λ(X₁ ∈ A) = E(e^{λX₁} 1_{X₁ ∈ A}) / M(λ)` (1.6) and the central limit
theorem under it, for `a` below the top of the support. The row's
Dembo and Zeitouni, chapter 2, was not read.

**Route.** Stated without `log` of a probability, as two inequalities.

1. `E e^{λSₙ} = M(λ)ⁿ` by independence (`expectation_block_prod`);
   `M > 0`.
2. Upper bound for every `n` and `λ ≥ 0` by `SubGaussian.chernoff`; at
   the supremum, `P ≤ e^{-n I(a)}`.
3. The tilted mean `m(λ) = E[X e^{λX}] / M(λ)` is continuous
   (dominated convergence, every exponential moment finite), equals
   `E X` at `0`, and exceeds any `b` below the top of the support for
   large `λ`; the intermediate value theorem gives `m(λ) = b` for any
   `E X < b` with `P(X ≥ c) > 0` for some `c > b`.
4. Lower bound, suggested here instead of the notes' central limit
   theorem: take `b` slightly above `a` and `λ` with `m(λ) = b`. On
   `{an ≤ Sₙ ≤ n(b + η)}`, `1 ≥ e^{λ(Sₙ - n(b + η))}`, so
   `P(Sₙ ≥ an) ≥ e^{-λn(b+η)} M(λ)ⁿ Qₙ(an ≤ Sₙ ≤ n(b + η))`, where
   `Qₙ(A) = E[e^{λSₙ} 1_A] / M(λ)ⁿ`. Under `Qₙ` the sum has mean `nb` and
   variance `n v(λ)` (independence again), so Chebyshev sends `Qₙ` of
   that window to `1`. This needs only `Probability/MarkovIntegral`'s
   `chebyshev`, not a central limit theorem under the tilted law.
5. Let `b ↓ a` and `η ↓ 0`: `λb - log M(λ) ≤ I(b)`, and `I` is
   continuous on the interior of its domain (convex; section 14's
   convexity rows).

**Lemmas in build order.**

```coq
(* over `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X}
   (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
   (f : nat -> X -> R) (hm : forall k, IsMeasurableMap (f k)) (hi : IndependentRVSeq P f)
   (hlaw : forall k, law P (f k) = law P (f 0))
   (hexp : forall lam, IsIntegrable (pmeasure P) (fun x => exp (lam * f 0%nat x))) *)
Definition mgf (lam : R) : R := expectation P (fun x => exp (lam * f 0%nat x)).
Definition rate_set (a : R) : R -> HProp
  := fun s => merely {lam : R & s = a * lam - ln (mgf lam)}.
Definition partial_sum (n : nat) (x : X) : R := sum_range (fun k => f k x) n.
Lemma mgf_pos (lam : R) : 0 < mgf lam.
Lemma mgf_sum (n : nat) (lam : R)
  : expectation P (fun x => exp (lam * partial_sum n x)) = pow (mgf lam) n.
Theorem cramer_upper (a lam : R) (hl : 0 ≤ lam) (n : nat)
  : P (ge_event (partial_sum n) (INR n * a)) ≤ exp (- (INR n * (a * lam - ln (mgf lam)))).
Definition tilted_mean (lam : R) : R
  := expectation P (fun x => f 0%nat x * exp (lam * f 0%nat x)) / mgf lam.
Lemma tilted_mean_continuous (lam : R) : continuity_pt tilted_mean lam.
Lemma tilted_mean_reaches (b : R) (hb0 : expectation P (f 0%nat) < b)
  (hb1 : merely {c : R & prod (b < c) (0 < P (ge_event (f 0%nat) c))})
  : merely {lam : R & prod (0 ≤ lam) (tilted_mean lam = b)}.
Theorem cramer_lower (a I : R) (hI : is_lub (rate_set a) I)
  (ha0 : expectation P (f 0%nat) < a)
  (ha1 : merely {c : R & prod (a < c) (0 < P (ge_event (f 0%nat) c))})
  (eps : R) (he : 0 < eps)
  : merely {N : nat & forall n, (N <= n)%nat
      -> exp (- (INR n * (I + eps))) ≤ P (ge_event (partial_sum n) (INR n * a))}.
```

**Already in Quince.** `SubGaussian.chernoff`, `MarkovIntegral`
(`markov`, `chebyshev`, `ge_event`), `IndependentBlock.expectation_block_prod`,
`Hoeffding.independent_seq_compose` (functions of independent
variables independent), `IntermediateValue.ivt_value`,
`DominatedConvergence`, `Reals/Completeness.is_lub`,
section 14's convexity (`Analysis/ConvexFunction`,
`ConvexTangent`), `Analysis/Ln`.

**Obstacles.**

- `ln` and `exp` are axioms until S5-8; `mgf_pos` keeps `ln` on
  positive arguments.
- As for `Hoeffding`, the independence route takes `HasTrChoice 0 nat`
  through `IndependentBlock` until S6-16.
- `rate_set a` may have no upper bound (`I(a) = ∞`, above the support);
  `cramer_lower`'s `ha1` excludes that case, and `cramer_upper` is
  stated per `λ`, so it needs no supremum.
- The measurability of `exp (λ f)` is built at each use
  (`measurable_exp_scal`, as section 6's former Bernstein hint
  (`git show 298414b:docs/hints/06-probability.md`) said).

**Split.** (a) steps 1–2, one batch; (b) steps 3–5, one batch.

**Landed (a), 2026-11-04.** The map row is split into (a) and (b).
`Statistics/CramerUpper` defines `mgf P g lam` and `rate_set P g a` over
one variable `g` (so `mgf P (f 0%nat) lam`), and states the sum as
`sum_range (fun k => f k x) n`, without `partial_sum`. It has
`integrable_of_exp` (`g` integrable from `e^{±g}`), `mgf_ge_exp_mean`
(Jensen, `e^{λ E g} ≤ M(λ)`, from `exp_tangent`), `mgf_pos`,
`exp_sum_moment` and `mgf_sum` (`E e^{λ Sₙ} = e^{n ln M(λ)}`, not
`pow`), `cramer_upper` as above, and `cramer_upper_rate`
(`P(Sₙ ≥ na) ≤ e^{-n I}` for `is_lub (rate_set P (f 0) a) I` and
`E f 0 ≤ a`). `IndependentBlock` no longer needs `HasTrChoice 0 nat`,
so neither does the file. For (b), `chebyshev` under the tilted law
needs the tilted measure `A ↦ E[e^{λ Sₙ} 1_A] / M(λ)ⁿ` as a probability
measure, or the window bound written directly as an expectation.

**Landed (b1), 2026-11-04.** Row (b) is split into (b1) and (b2).
`Statistics/CramerTilt` and `CramerLower` write the window bound directly as an
expectation, with no tilted measure: `tilted_spread P g lam b` is
`E[e^{λg}(g - b)²] / M(λ)`, `exp_sum_square_moment` gives
`E[e^{λSₙ}(Sₙ - nb)²] = n V e^{n ln M(λ)}` from the hypothesis
`E[e^{λ f 0}(f 0 - b)] = 0`, and `cramer_lower_tilted` uses the window
`|Sₙ - nb| < n(b - a)`, symmetric about `nb`, so its rate is
`λ(2b - a) - ln M(λ) = (λa - ln M(λ)) + 2λ(b - a) ≤ I(a) + 2λ(b - a)`.
For (b2) this avoids step 5's continuity of `I`: fix `λ₀ ≥ 0` with
tilted mean above `a`; for `b ∈ (a, m(λ₀)]` the intermediate value
theorem on `[0, λ₀]` gives `λ_b ≤ λ₀`, so `2λ_b(b - a) ≤ 2λ₀(b - a)`
is small for `b` near `a`. `integrable_exp_square` and
`square_le_exp` (`t² ≤ 4(eᵗ + e⁻ᵗ)`, now in `Analysis/ExpBounds`) bound the moments that step 3's
continuity needs.

**Landed (b2), 2026-11-04.** `Statistics/TiltedMean` defines
`tilted_mean P g lam` and proves its continuity without dominated
convergence: `mgf_near` and `mul_exp_near` bound the change of `M` and
of `E[g e^{λg}]` by `8 (M(μ+2) + M(μ-2)) |λ - μ|` for `|λ - μ| ≤ 1`.
`tilted_mean_above` takes `λ = 1 + 1/((c - b)² P(g ≥ c))` explicitly, so
the limit argument the (b1) note worried about is one pointwise bound;
`tilted_mean_ivt` and `tilted_mean_reaches` follow, and
`tilted_moment_zero` is `cramer_lower_tilted`'s hypothesis.
`Statistics/CramerRate.cramer_lower_rate` takes `c` explicitly (not
`merely`) and `E X ≤ a` (not `<`). Together with `cramer_upper_rate`
this is Theorem 1.1 without logarithms of probabilities; a statement
with `ln` and limits is not written.

**Checked against.** Poisat's notes pp. 3–4 (text; p. 3 rendered); step
4's Chebyshev window is this hint's route; Dembo and Zeitouni not read;
the statements typechecked at `05b6a89`.

## The Glivenko–Cantelli theorem

**Statements.** Gentle, Theorem 1.71 (p. 136): for i.i.d. `X₁, …, Xₙ`
with distribution function `F` and empirical distribution function
`Fₙ`, `sup_x |Fₙ(x, ω) - F(x)| → 0` with probability one. The proof
there starts from the strong law at each fixed `x`, notes that the
exceptional sets depend on `x`, and works with the left limits as well
(p. 136). The row's van der Vaart, chapter 19, was not read here.

**Route.**

1. At one point: `Fₙ(t) → F(t)` and the left version
   `(1/n) #{Xₖ < t} → F(t-)` almost surely, by `etemadi` applied to the
   indicators `rind (ray_le t) ∘ Xₖ` (bounded, so integrable; pairwise
   independent and identically distributed as compositions).
2. A grid: for `k`, points `t₀ < … < t_k` with `t₀` and `t_k` in the
   tails and `F(t_{j+1}-) - F(t_j) ≤ 1/(k+1)`, by quantiles
   (completeness) and `distribution_lim_neg`/`distribution_lim_pos`.
3. Sandwich: between grid points, monotonicity of `Fₙ` and `F` bounds
   `|Fₙ - F|` by the grid errors plus `1/(k+1)`.
4. Union of the countably many null sets over `k` and grid points
   (`null_sup`); `etemadi` returns each null set as data, so no
   countable choice.

**Lemmas in build order.**

```coq
(* proposed *)
Definition ecdf `{Univalence} `{ExcludedMiddle} {X : Type} (f : nat -> X -> R) (n : nat) (t : R)
  (x : X) : R
  := sum_range (fun k => rind (ray_le t) (f k x)) (S n) * / INR (S n).
Definition left_limit_cdf (Q : (R -> HProp) -> R) (t : R) : R
  := Q (fun y => Build_HProp (y < t)).

(* over `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}
   (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
   (f : nat -> X -> R) (hm : forall k, IsMeasurableMap (f k))
   (hind : forall i j, i <> j -> IndependentRV P (f i) (f j))
   (hlaw : forall k, law P (f k) = law P (f 0%nat)),
   Local Notation F := (distribution_function (law P (f 0%nat))) *)
Lemma ecdf_point (t : R)
  : {N : X -> HProp & prod (prod (is_measurable N) (P N = 0))
      (forall x, ~ N x -> Un_cv (fun n => ecdf f n t x) (F t))}.
Lemma ecdf_left_point (t : R)
  : {N : X -> HProp & prod (prod (is_measurable N) (P N = 0))
      (forall x, ~ N x -> Un_cv (fun n => sum_range (fun k => rind (fun y => Build_HProp (y < t)) (f k x)) (S n) * / INR (S n))
                                (left_limit_cdf (law P (f 0%nat)) t))}.
Lemma cdf_grid (k : nat)
  : merely {t : nat -> R & forall j, (j < k)%nat
      -> left_limit_cdf (law P (f 0%nat)) (t (S j)) - F (t j) ≤ / INR (S k)}.
Theorem glivenko_cantelli
  : {N : X -> HProp & prod (prod (is_measurable N) (P N = 0))
      (forall x, ~ N x -> forall eps, 0 < eps -> merely {M : nat & forall n, (M <= n)%nat
         -> forall t, Rabs (ecdf f n t x - F t) ≤ eps})}.
```

`cdf_grid` as typechecked omits the tail conditions
(`F (t 0) ≤ 1/(k+1)`, `1 - F(t k) ≤ 1/(k+1)` in left-limit form); a
batch adds them.

**Already in Quince.** `Etemadi.etemadi`, `NullEvents` (`null_join`,
`null_sup`), `DistributionFunction` (`distribution_function`,
`distribution_mono`, `distribution_right_continuous`,
`distribution_lim_neg`, `distribution_lim_pos`),
`IndicatorReal.rind`, `Borel.ray_le`, `RandomVariable.law`.

**Obstacles.**

- Indicator compositions keep pairwise independence and equal laws;
  the composition lemma for `IndependentRV` exists in `Hoeffding`
  (`independent_seq_compose`) for sequences, so a pairwise form may be
  needed.
- `rind` is defined by `LEM`; measurability of `rind (ray_le t) ∘ f k`
  needs the closed ray Borel (`DistributionFunction`'s rays, under
  `ExcludedMiddle`).
- `cdf_grid` produces its grid by a finite sequence of infima, one per
  `j`, by completeness; it is the only non-constructive step.
- Section 20's VC rows generalise the node; none exists to reuse.

**Split.** One batch.

**Checked against.** Gentle p. 136 (text and rendered page); van der
Vaart not read; the statements typechecked at `05b6a89`.

**Landed** 2026-11-04: `Probability/DistributionQuantile`
(`left_distribution`, `distribution_left_limit`, `quantile_exists`,
`quantile_total`), `Statistics/EmpiricalCDF` (`ecdf`, `ecdf_left`,
`sample_freq_cv`, `ecdf_point`, `ecdf_left_point`) and
`Statistics/GlivenkoCantelli` (`grid_sandwich`, `cv_common_index`,
`glivenko_cantelli`, with the statement proposed above). `cdf_grid` was
not needed: the grid is `quantile_total` at the levels `j/(m+1)`,
`1 ≤ j ≤ m`, so no tail conditions, and `grid_sandwich` takes the two
directions by inductions over `j`. Compositions with `rind B` keep
pairwise independence and equal laws directly, as in
`Statistics/WaldSample`; no pairwise form of `independent_seq_compose`
was added.

## Bayesian inference

**Statements.** Gentle, section 4.2 (p. 337): a prior is conjugate when
the posterior lies in the prior's family; for an exponential-class
likelihood (4.22) the conjugate prior has the form (4.23); Example 4.2
(p. 337 on), the binomial likelihood with a beta prior. Miller, "A
detailed treatment of Doob's theorem", arXiv 1801.03122v1, Assumption
2.1 (a measurable, identifiable family on Borel subsets of complete
separable metric spaces), Theorem 2.2 (Doob's theorem for estimators,
p. 3), Corollary 2.3 (p. 4), Theorem 2.4 (posterior consistency at
`Π`-almost every `θ`, p. 4); the proof (pp. 5–6) uses the uniformly
integrable martingale `E(g(T) | X₁, …, Xₙ)`, its limit `E(g(T) | X)`,
and measurable recovery of `θ` from the whole sequence (Theorem 4.1,
p. 7, through the Lusin–Souslin theorem). The Bernstein–von Mises
theorem is a far target; van der Vaart's chapter 10, cited by the row,
was not read, and its statement is not given here.

**Route.**

1. Conjugacy as an identity of kernels: the beta kernel
   `θ^{a-1} (1-θ)^{b-1}` times the binomial likelihood `θᵏ (1-θ)^{n-k}`
   is the beta kernel at `(a + k, b + n - k)`. The normalising constant
   is the kernel's improper integral, which exists for `a, b > 0`
   (improper at both ends, as `GammaReal`'s Euler integral); the
   posterior mean `(a + k)/(a + b + n)` needs `B(a+1, b)/B(a, b) =
   a/(a+b)`, which is section 5's Gamma (d) or one integration by parts.
2. Doob's theorem for a finite parameter set, suggested here instead of
   Miller's argument: with positive prior and densities, the posterior
   of `θ₀` is `1 / (1 + Σ_{θ ≠ θ₀} (π θ / π θ₀) exp(-n Lₙ(θ)))` with
   `Lₙ(θ) = (1/n) Σ log (p θ₀ / p θ)(Xₖ) → KL(θ₀, θ) > 0` almost surely
   (`etemadi`); a finite sum of terms going to `0`.
3. The general theorem, Miller's route: a probability space carrying
   `T ~ Π` and the conditionally i.i.d. `Xₖ` (an infinite product of
   measures, absent); the Lévy upward theorem identifying the limit of
   `E(g(T) | X₁..ₙ)` as `E(g(T) | X)` (present since 2026-11-13:
   `Probability/LevyUpward`); measurable recovery.

**Lemmas in build order.**

```coq
(* over `{ExcludedMiddle} *)
(* proposed *)
Definition beta_kernel (a b th : R) : R
  := match LEM (Build_HProp (prod (0 < th) (th < 1))) _ with
     | inl _ => exp ((a - 1) * ln th + (b - 1) * ln (1 - th))
     | inr _ => 0 end.
Lemma beta_kernel_integrable (a b : R) (ha : 0 < a) (hb : 0 < b)
  : {B : R & prod (0 < B) (is_improper (beta_kernel a b) B)}.
Theorem beta_binomial_conjugate (a b : R) (n k : nat) (th : R) (h0 : 0 < th) (h1 : th < 1)
  : beta_kernel a b th * (pow th k * pow (1 - th) (n - k)%nat)
    = beta_kernel (a + INR k) (b + INR (n - k)%nat) th.

(* over `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X Th : Type} `{IsSigmaAlgebra X}
   `{Finite Th} `{DecidablePaths Th} (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
   (prior : Th -> R) (hprior : forall th, 0 < prior th)
   (d : Th -> Density) (th0 : Th) `{forall th, IsMeasurableMap (dens (d th))}
   (hpos : forall th y, 0 < dens (d th) y) (f : nat -> X -> R) measurable,
   pairwise independent, law P (f k) = dprob (d th0) *)
Definition likelihood (n : nat) (th : Th) (x : X) : R
  := prod_range (fun k => dens (d th) (f k x)) n.
Definition posterior (n : nat) (th : Th) (x : X) : R
  := prior th * likelihood n th x / fsum (fun th' => prior th' * likelihood n th' x).
Theorem posterior_consistent_finite
  (hkl : forall th, th <> th0 -> {k : R & prod (0 < k) (is_kl (d th0) (d th) k)})
  : {N : X -> HProp & prod (prod (is_measurable N) (P N = 0))
      (forall x, ~ N x -> Un_cv (fun n => posterior n th0 x) 1)}.
```

**Already in Quince.** `Probability/Conditional.bayes` and
`StatsBook/BayesTh.bayes_theorem` (the finite Bayes rule; `StatsBook/`
is out of `Statistics/`'s reach), `Etemadi.etemadi`, `DensityKL.is_kl`,
`MartingaleConvergence.martingale_convergence`, `Analysis/GammaReal`
(Euler's integral, the model for the Beta kernel's two improper ends),
`Hierarchy/RangeSum.prod_range`, `Combinatorics/FiniteSum.fsum`.

**Obstacles.**

- Step 2 needs the strict KL inequality, the same `kl_pos` as maximum
  likelihood (a); build it once.
- Step 3 needs three pieces: an infinite product of probability
  measures (present since 2026-11-13: `Probability/InfiniteProduct`,
  `seq_infinite_prod`, by `Measure/HahnKolmogorov`; the measurability
  in `θ` since 2026-11-14: `Probability/InfiniteProductMeasurable`,
  `measurable_seq_iid_prod`), the Lévy upward
  theorem (present since 2026-11-13: `Probability/LevyUpward`,
  `levy_upward`, for conditional expectations given by their defining
  property, `F∞` any σ-algebra of measurable sets holding every `F n`
  and generated by their union), and measurable recovery, absent.

**Split.** (a) step 1, conjugate families, landed 2026-11-04 as
`Statistics/BetaBinomial` and `GammaPoisson` over `BetaLaw` and
`Posterior`: the beta kernel is `Analysis/BetaReal.beta_integrand`
(`Rpower`, not the `exp`/`ln` kernel proposed above), and the
likelihood is `binp` with `k` successes and `m` failures, so no
truncated subtraction appears; (b) step 2,
posterior consistency on a finite parameter set, one batch; (c) step 3,
Doob's theorem, after the product measure and the Lévy upward theorem;
(d) Bernstein–von Mises, the far target, after (c), maximum likelihood
(b) and the total-variation distance, all of which it needs.

**Landed (b)** 2026-11-04: `Statistics/LikelihoodRatio` and
`PosteriorFinite`. Step 2 holds without `kl_pos` and without Etemadi:
identifiability is `~ ae mu (p θ = p θ₀)`, and `Affinity`'s
`truncated_gibbs_gap` gives a level `c` at which `max (ln c) (llr)` has
negative mean, so `WaldSample.sample_average_cv` bounds the log
likelihood ratio sums by `(n + 1) m / 2`. The parameter set needs no
`DecidablePaths` hypothesis (`FiniteDecidable` gives it from `Finite`);
the null events of the finitely many alternatives join under `merely`
(`AlmostEverywhere.ae_forall_finite`, before S22-4 (a)
`holds_as_finite`), so `posterior_consistent` concludes
`merely (ae (pmeasure P) …)`. The likelihood counts `n + 1` observations.

**Checked against.** Gentle p. 337 (text); Miller arXiv 1801.03122v1,
LaTeX source pp. 3–7 with page numbers from its PDF; step 2's route is
this hint's; van der Vaart not read; the statements typechecked at
`05b6a89`.
