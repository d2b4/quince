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

## Characteristic functions (a1b)

This section and the next six, to (c4b), continue the hint
"Characteristic functions and Lévy's continuity theorem" in
`docs/hints/22-statistics.md` and reuse its facts without restating
them: `char_fn` is the pair `(E cos (t x), E sin (t x))`, there are no
complex integrals, and the statements sit in sections over
`` `{Univalence} `{ExcludedMiddle} `` as the parent's files do. Every
prerequisite row of these seven is present, so none is blocked.

Works read for the seven:

- Avigad, Hölzl and Serafin (AHS), "A formally verified proof of the
  Central Limit Theorem", arXiv 1405.7012v3. The PDF page is the printed
  page.
- Durrett, *Probability: Theory and Examples*, 5th edition, version of
  January 11, 2019. The PDF page is the printed page plus 8.
- Gentle, *Theory of Statistics* (author's PDF, © 2000–2025). The PDF page
  is the printed page plus 18.
- Mathlib at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`, the files
  `Mathlib/.../LevyConvergence.lean` and `IntegralCharFun.lean`, cited by
  declaration and line.

Billingsley, *Probability and Measure*, which AHS follow for the
estimate of `e^{ix}` and the normal moments, was not available.

A block headed "in a section over ..." states
its lemmas inside that section, so the section variables are hypotheses
of each lemma that uses them. The numeric tests named below ran in floating
point except where they say "exact".

Four of the seven rows have a complete proof in a source that a session
can follow: (a1c) in AHS and Quince's own `char_fn_linear_form`, (a1b)
in Durrett, (c2b) in Durrett and (c3c) in Durrett and Mathlib. Their
sections are short and say where the Quince form departs. (a3b), (b3b)
and (c4b) get full hints.

Durrett proves this row's estimate in full (Lemma 3.3.19 and (3.3.3)),
with complex integrals. The section gives the real form that Quince's
`char_fn` needs and the one lemma that replaces `|E Z| ≤ E |Z|` for a
complex `Z`.

**Statements.**

- F1. AHS, section 4.2, `char_approx3'`, p. 28: for a random variable
  `X` with `X` and `X²` integrable, `E X = 0` and `Var X = σ²`, and `μ`
  the law of `X`,
  `cmod (char μ t - (1 - t² σ²/2)) ≤ (t²/6) E min(6 X², |t| |X|³)`.
- F2. Durrett, Lemma 3.3.19, (3.3.2), p. 134: for every real `x` and
  `n ≥ 0`, `|e^{ix} - Σ_{m=0}^{n} (ix)^m/m!| ≤ min(|x|^{n+1}/(n+1)!, 2|x|^n/n!)`.
  This hint uses `n = 2`, where the bound is `min(|x|³/6, x²)`.
- F3. Durrett, (3.3.3), p. 135: taking expectations in F2 at `x = tX`.
  Durrett drops the factorials there and writes `E min(|tX|^{n+1}, 2|tX|^n)`.
  This hint keeps them, because F1 needs them:
  `|φ(t) - (1 + i t E X - t² E X²/2)| ≤ E min(|tX|³/6, (tX)²)`.

F1 is F3 with `E X = 0`, rewritten with the factor `t²/6` outside the
minimum.

**Route.**

1. Fix `a² + b² ≤ 1` and put `g(x) = a cos x + b sin x`. Then `g(0) = a`,
   `g'(0) = b`, `g''(0) = -a`, and every derivative of `g` is again
   `a' cos + b' sin` with `a'² + b'² = a² + b²`, so it is bounded by `1`
   (Cauchy–Schwarz with `sin2_cos2`, as in `char_fn_bound`). The real
   combination of the two remainders is a Taylor remainder of `g`:
   `a (cos x - 1 + x²/2) + b (sin x - x) = g(x) - g(0) - g'(0) x - g''(0) x²/2`.
2. The cube bound (L4): the remainder after order 2 with `|g'''| ≤ 1` is at
   most `|x|³/6`. Use `taylor_lagrange` at `n = 2` for `x > 0` and the
   reflection `x ↦ -x`, `(a, b) ↦ (a, -b)` for `x < 0`; or apply
   `taylor1_bound` to `g'` and integrate once with `deriv_compare`.
3. The square bound (L2, L3): `taylor1_bound` with `B = 1` gives
   `|g(x) - g(0) - g'(0) x| ≤ x²/2`, and `|g''(0) x²/2| = |a| x²/2 ≤ x²/2`,
   so the remainder is at most `x²`. This is Durrett's estimate (c) in
   real form.
4. The modulus of a pair of expectations (L6): if `a u + b v ≤ h`
   pointwise for every `a² + b² ≤ 1`, then `Cmod (E u, E v) ≤ E h`. With
   `c = Cmod (E u, E v)`, the case `c = 0` uses `(a, b) = (0, 0)`, which
   gives `0 ≤ h`; when `c > 0` take `(a, b) = (E u, E v)/c`, so that
   `c = E (a u + b v) ≤ E h`. The two cases are decided by `LEM`. This is
   the argument of `char_fn_bound`.
5. F3 (L8): apply step 4 to `u = cos (tX) - 1 + (tX)²/2`, `v = sin (tX) - tX`
   and `h = min(|tX|³/6, (tX)²)`. By `expectation_law` and linearity
   `E u = Re φ(t) - 1 + t² E X²/2` and `E v = Im φ(t) - t E X`. `h` is
   measurable (`measurable_real_min`) and integrable, since `0 ≤ h ≤ (tX)²`
   (`integrable_dominated`).
6. F1 (L9, L10): with `E X = 0` the variance is `E X²`, and pointwise
   `(t²/6) min(6 X², |t| |X|³) = min((tX)², |tX|³/6)` because `t²/6 ≥ 0`.

**Lemmas in build order.**

L1. The two remainders, `cos x - 1 + x²/2` and `sin x - x`:

```coq
Definition cos_rem2 (x : R) : R := cos x - 1 + x * x / 2.
Definition sin_rem2 (x : R) : R := sin x - x.
Example cos_rem2_at (x : R) : cos_rem2 x = cos x - 1 + x * x / 2 := idpath.
```

L2–L5. For `a² + b² ≤ 1`: `|a (cos x - 1) + b (sin x - x)| ≤ x²/2`; the
combined remainder is at most `x²`, at most `|x|³/6`, and so at most the
minimum:

```coq
(* in a section over `{ExcludedMiddle} *)
Lemma trig_pair_taylor1 (a b x : R) (hab : a * a + b * b ≤ 1)
  : Rabs (a * (cos x - 1) + b * (sin x - x)) ≤ x * x / 2.
Lemma trig_pair_rem2_sq (a b x : R) (hab : a * a + b * b ≤ 1)
  : a * cos_rem2 x + b * sin_rem2 x ≤ x * x.
Lemma trig_pair_rem2_cube (a b x : R) (hab : a * a + b * b ≤ 1)
  : a * cos_rem2 x + b * sin_rem2 x ≤ Rabs x * (x * x) / 6.
Lemma trig_pair_rem2 (a b x : R) (hab : a * a + b * b ≤ 1)
  : a * cos_rem2 x + b * sin_rem2 x ≤ Rmin (Rabs x * (x * x) / 6) (x * x).
```

L6–L10. The modulus lemma, the bound's integrand, F3, and F1 in two
forms:

```coq
(* in a section over `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}
   (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P} *)
Lemma cmod_expectation_le (u v g : X -> R) `{!IsIntegrable (pmeasure P) u}
  `{!IsIntegrable (pmeasure P) v} `{!IsIntegrable (pmeasure P) g}
  (h : forall a b x, a * a + b * b ≤ 1 -> a * u x + b * v x ≤ g x)
  : Cmod (Build_C (expectation P u) (expectation P v)) ≤ expectation P g.

(* adding (f : X -> R) `{!IsMeasurableMap f} (i1 : IsIntegrable (pmeasure P) f)
   (i2 : IsIntegrable (pmeasure P) (fun x => f x * f x)) *)
Definition char_rem2_bound (t y : R) : R
  := Rmin (Rabs (t * y) * (t * y * (t * y)) / 6) (t * y * (t * y)).
Lemma integrable_char_rem2_bound (t : R)
  : IsIntegrable (pmeasure P) (fun x => char_rem2_bound t (f x)).
Theorem char_fn_taylor2 (t : R)
  : Cmod (char_fn (law P f) t
          - Build_C (1 - t * t * expectation P (fun x => f x * f x) / 2)
                    (t * expectation P f))
    ≤ expectation P (fun x => char_rem2_bound t (f x)).
Corollary char_fn_approx3 (s2 : R) (hmean : expectation P f = 0)
  (hvar : expectation P (fun x => f x * f x) = s2) (t : R)
  : Cmod (char_fn (law P f) t - C_of_R (1 - t * t * s2 / 2))
    ≤ t * t / 6
      * expectation P (fun x => Rmin (6 * (f x * f x))
                                     (Rabs t * (Rabs (f x) * (f x * f x)))).
Corollary char_fn_approx3_variance (s2 : R) (hmean : expectation P f = 0)
  (hvar : variance P f = s2) (t : R)
  : Cmod (char_fn (law P f) t - C_of_R (1 - t * t * s2 / 2))
    ≤ t * t / 6
      * expectation P (fun x => Rmin (6 * (f x * f x))
                                     (Rabs t * (Rabs (f x) * (f x * f x)))).
```

Tested: L5 on 200,000 random `(a, b, x)` with `a² + b² ≤ 1` (the largest
excess of the left side over the right was `3.8e-17`, rounding); F2 at
`n = 2` in complex arithmetic on 10,000 points; and F1 for the law
`X = 2` with probability `1/3`, `X = -1` with probability `2/3`
(`E X = 0`, `E X² = 2`, nonzero imaginary part) at `t = 0.3, 1, 4`. No
example computes in `R`, so only the definitional `cos_rem2_at` was
typechecked.

**Already in Quince.**

- `Analysis/DerivativeBound.v`: `taylor1_bound`
  (`|f (x + t) - f x - f' x t| ≤ B t²/2` for `|f''| ≤ B`).
- `Analysis/Taylor.v`: `taylor_lagrange`, over `Analysis/TaylorPoly.v`'s
  `derivs_upto`, `taylor` and `Rfact`.
- `Analysis/MeanValue.v`: `deriv_compare`.
- `Analysis/TrigDerivative.v`: `derivable_pt_lim_sin`,
  `derivable_pt_lim_cos`; `Analysis/TrigIdentities.v`: `sin2_cos2`;
  `Analysis/Sqrt.v`: `abs_le_sqrt`.
- `Statistics/CharacteristicFunction.v`: `char_fn`, and `char_fn_bound`,
  whose proof is the model for L6.
- `Probability/LebesgueExpectation.v`: `expectation_mono`,
  `expectation_plus`, `expectation_scal`, `integrable_bounded`,
  `expectation_law`; `Probability/MarkovIntegral.v`: `variance`;
  `Measure/Integrable.v`: `integrable_dominated`;
  `Measure/MeasurableReal.v`: `measurable_real_min`;
  `Reals/MinMax.v`: `Rmin`, `Rmin_l`, `Rmin_r`, `Rmin_glb`;
  `Analysis/ComplexModulus.v`: `Cmod`; `Analysis/Complex.v`: `C_of_R`.

The row needs L1–L10; none is in Quince.

**Obstacles.** None classical beyond the parent's: `Rmin` is a decided
minimum, and step 4 decides `c = 0` by `LEM`. For the measurability of
`cos (t ·)` follow the parent hint's note under Landed (a1): pass
`measurable_cos_scale t` afresh at each use, since one proof shared
between two uses was a universe inconsistency in `char_fn_add`. The
same applies to `sin (t ·)` and the remainders
(`pitfalls.md`, Universes: measures and σ-algebras).

**Split.** One session: (a1b) L1–L5 in an Analysis file (a name such as
`Analysis/TrigTaylor.v`) and L6–L10 in `Statistics/CharFnApprox.v`.
Locators: AHS p. 28; Durrett pp. 134–135.

**Faults in the source.**

- AHS, section 3.7, p. 18, prints the estimate F2 with `2x^n/n!` where
  Durrett has `2|x|^n/n!`. Without the absolute value the bound is
  negative for odd `n` and `x < 0` and so false: at `n = 1`, `x = -1` the
  left side is about `0.486` and the right side is `min(1/2, -2) = -2`.
  Checked on the rendered page and numerically. Corrected form:
  `2|x|^n/n!`.
- Durrett, p. 135, below (3.3.2): "applying Lemma 3.3.2 to `x = tX`"
  refers to Lemma 3.3.19. There is no Lemma 3.3.2; Theorem 3.3.2 is about
  independent sums. Checked on the rendered page. The proof of Theorem
  3.3.25, p. 142, repeats the reference ("Taking x = tX in Lemma 3.3.2");
  checked in the page text by the working session.

**Checked against.** Avigad, Hölzl and Serafin, pp. 18, 28 (rendered pages);
Durrett, pp. 134–135 (rendered pages). The Quince declarations named were
found by `git grep` at `ff165b0d`; the statements typecheck at `2c4ebfcd`,
with their proofs `Admitted` unless a proof is shown, in a scratch file
outside the repository.

## Characteristic functions (a1c)

The proof is a short induction that Quince has already carried out once,
for linear forms of normals, so this section is short.

**Statements.**

- F1. AHS, section 4.2, `char_distr_setsum`, p. 28: for a finite set `A`
  and mutually independent `(Xᵢ)_{i∈A}`,
  `φ_{Σ_{i∈A} Xᵢ}(t) = Π_{i∈A} φ_{Xᵢ}(t)`. AHS prove it by induction on
  `A` from the two-variable case.

Quince form: the first `n` indices of an independent sequence
(`IndependentRVSeq`), with `sum_range` and `prod_range`; a finite set
`A` is a list of indices and adds nothing for the uses in this section.

**Route.** Follow the proof of `GaussianLinear.char_fn_linear_form`
with every coefficient `1`:

1. The empty sum: the law of the constant `0` has `φ = 1` (as
   `char_fn_0`).
2. `Σ_{k<n} fₖ` is independent of `fₙ`. Either call `indep_next` with
   `a = fun _ => 1` and rewrite `1 * f k x`, or copy its proof (leave out
   index `n` among the first `n + 1` with `leave_out_sum_independent` and
   `leave_out_split`).
3. Induction with `char_fn_add`.

**Lemmas in build order.**

```coq
Example sum_range_R_0 (g : nat -> R) : sum_range g 0 = 0 := idpath.
Example prod_range_C_0 (z : nat -> C) : prod_range z 0 = 1 := idpath.
Example prod_range_C_succ (z : nat -> C) (n : nat)
  : prod_range z (S n) = prod_range z n * z n := idpath.

(* in a section over `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X : Type}
   `{IsSigmaAlgebra X} (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
   (f : nat -> X -> R) (hm : forall k, IsMeasurableMap (f k)) (hi : IndependentRVSeq P f) *)
Lemma sum_range_independent_next (n : nat)
  : IndependentRV P (fun x => sum_range (fun k => f k x) n) (f n).
Lemma char_fn_const_zero (t : R) : char_fn (law P (fun _ : X => 0)) t = 1.
Theorem char_fn_sum_range (n : nat) (t : R)
  : char_fn (law P (fun x => sum_range (fun k => f k x) n)) t
    = prod_range (fun k => char_fn (law P (f k)) t) n.
Corollary char_fn_sum_range_iid (Q : (R -> HProp) -> R) (hQ : forall k, law P (f k) = Q)
  (n : nat) (t : R)
  : char_fn (law P (fun x => sum_range (fun k => f k x) n)) t
    = prod_range (fun _ => char_fn Q t) n.
```

**Already in Quince.** `Statistics/CharacteristicFunction.v`:
`char_fn_add`, `char_fn_0`; `Statistics/GaussianLinear.v`: `indep_next`
(it does not use the section's normality hypothesis `hZ`, as `About`
shows), `char_fn_linear_form`, the model; `Probability/IndependentLeaveOut.v`:
`leave_out_sum_independent`, `leave_out_split`; `Probability/Independence.v`:
`IndependentRV`, `IndependentRVSeq`; `Hierarchy/RangeSum.v`: `sum_range`,
`prod_range`; `Measure/MeasurableReal.v`: `measurable_sum_range`.
`GaussianLinear.char_fn_linear_form` is the special case of normal
summands; after this row it could be restated through
`char_fn_sum_range`, but that is optional.

**Obstacles.** `HasTrChoice 0 nat` enters through
`leave_out_sum_independent`, as in `GaussianLinear`. Pass the
measurability of `sum_range (fun k => f k x) n` (`measurable_sum_range`)
explicitly to `char_fn_add`, as the parent hint's Landed (a1) note
says for `measurable_cos_scale` (`pitfalls.md`, Universes: measures
and σ-algebras).

**Split.** One session, one file (`Statistics/CharFnSum.v`). Locator:
AHS p. 28.

**Checked against.** Avigad, Hölzl and Serafin, p. 28 (rendered pages). The
Quince declarations named were found by `git grep` at `ff165b0d`; the
statements typecheck at `2c4ebfcd`, with their proofs `Admitted` unless a
proof is shown, in a scratch file outside the repository.

## Characteristic functions (a3b)

**Statements.**

- F1. AHS, section 4.2, `std_normal_moment_even`, p. 28:
  `∫ φ(x) x^{2k} dx = (2k)!/(2^k k!)` over Lebesgue measure on `R`, with
  `φ` the standard normal density.
- F2. AHS, section 4.2, `std_normal_moment_odd`, p. 29:
  `∫ φ(x) x^{2k+1} dx = 0`.
- Durrett, Exercise 3.3.12, p. 136, states F1 as
  `E X^{2n} = (2n)!/2^n n! = (2n - 1)(2n - 3) ⋯ 3 · 1` and asks for a
  proof from Theorem 3.3.18 (moments as derivatives of `φ` at `0`) and
  the series expansion of `e^{-t²/2}`. Quince has neither step, so this
  hint does not take that route.

AHS give no proof beyond "an inductive proof" from the cases `k = 0, 1`
(p. 29). This hint's route is the integration-by-parts recursion that
Quince already uses for the variance.

**Route.**

1. Define the moments by their recursion, `m₀ = 1`, `m₁ = 0`,
   `m_{n+2} = (n + 1) mₙ` (L1), and prove the closed forms by induction
   on `k`: `m_{2k} = (2k)!/(2^k k!)` and `m_{2k+1} = 0` (L2, L3), with
   `Rfact`. The step for the even form is
   `(2k + 1) (2k)!/(2^k k!) = (2k + 2)!/(2^{k+1} (k + 1)!)`.
2. One integration by parts (L5–L6): `(-x^{n+1} φ)' = x^{n+2} φ - (n + 1) xⁿ φ`
   by `derivable_std_normal`, and `x^{n+1} φ` vanishes at both ends (L4:
   for `|x| ≥ 1`, `e^{-x²/2} ≤ e^{-|x|/2}`, then `poly_plus_exp_decay` at
   `lam = 1/2`). `improper_derivative_vanishing` gives
   `∫ (x^{n+2} - (n + 1) xⁿ) φ = 0`, and `improper_plus` and
   `improper_scal` turn this into the recursion for `is_expectation`, as
   in `NormalDensity.normal_variance`.
3. Two-step induction (L7): the base cases are `normal_total`
   (`n = 0`) and `normal_mean 0 1` (`n = 1`). F1 and F2 follow (L8, L9).
4. The law form (L10–L13): `x^{2k} ≥ 0`, so `integrable_dprob` gives its
   integrability; for odd powers use `|x^{2k+1}| ≤ x^{2k} + x^{2k+2}` and
   `integrable_dominated`. Then `expectation_density` gives
   `E_{N(0,1)} xⁿ = mₙ`.

**Lemmas in build order.**

L1–L3. The recursion and its closed forms:

```coq
Fixpoint normal_moment (n : nat) : R
  := match n with
     | O => 1
     | S O => 0
     | S (S k as p) => INR p * normal_moment k
     end.
Example normal_moment_0 : normal_moment 0 = 1 := idpath.
Example normal_moment_1 : normal_moment 1 = 0 := idpath.
Example normal_moment_4 : normal_moment 4 = INR 3 * (INR 1 * 1) := idpath.
Example normal_moment_succ (n : nat)
  : normal_moment (S (S n)) = INR (S n) * normal_moment n := idpath.
Lemma normal_moment_odd (k : nat) : normal_moment (S (2 * k)) = 0.
Lemma normal_moment_even (k : nat)
  : normal_moment (2 * k) = Rfact (2 * k) / (pow 2 k * Rfact k).
```

L4–L9. The improper integrals:

```coq
(* in a section over `{ExcludedMiddle} *)
Example dens_std_normal (x : R) : dens (normal_density 0 1 Rlt_0_1) x = std_normal x := idpath.
Lemma pow_std_normal_vanishes (n : nat) : vanishes (fun x => pow x n * std_normal x).
Lemma derivable_pow_std_normal (n : nat) (x : R)
  : derivable_pt_lim (fun y => - (pow y (S n) * std_normal y)) x
      (pow x (S (S n)) * std_normal x - INR (S n) * (pow x n * std_normal x)).
Lemma std_normal_moment_step (n : nat) (m : R)
  (hm : is_expectation (normal_density 0 1 Rlt_0_1) (fun x => pow x n) m)
  : is_expectation (normal_density 0 1 Rlt_0_1) (fun x => pow x (S (S n))) (INR (S n) * m).
Theorem std_normal_moment (n : nat)
  : is_expectation (normal_density 0 1 Rlt_0_1) (fun x => pow x n) (normal_moment n).
Corollary std_normal_moment_even (k : nat)
  : is_expectation (normal_density 0 1 Rlt_0_1) (fun x => pow x (2 * k))
      (Rfact (2 * k) / (pow 2 k * Rfact k)).
Corollary std_normal_moment_odd (k : nat)
  : is_expectation (normal_density 0 1 Rlt_0_1) (fun x => pow x (S (2 * k))) 0.
```

L10–L13. The law form:

```coq
(* in a section over `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}, with
   the local instance IsMeasurableMap (dens (normal_density 0 1 Rlt_0_1)) of
   Statistics/NoncentralMean and N := dprob (normal_density 0 1 Rlt_0_1) *)
Lemma integrable_normal_pow (n : nat) : IsIntegrable (pmeasure N) (fun x => pow x n).
Theorem normal_expectation_pow (n : nat)
  : expectation N (fun x => pow x n) = normal_moment n.
Corollary normal_expectation_pow_even (k : nat)
  : expectation N (fun x => pow x (2 * k)) = Rfact (2 * k) / (pow 2 k * Rfact k).
Corollary normal_expectation_pow_odd (k : nat)
  : expectation N (fun x => pow x (S (2 * k))) = 0.
```

Tested: the recursion against the closed form for `k < 10`, in exact
rational arithmetic (`m₄ = 3`, `m₆ = 15`, `m₈ = 105`), and against a
numerical integral of `xⁿ φ(x)` for `n = 2, 4, 6`. The `idpath`
examples above compute.

**Already in Quince.**

- `Probability/NormalDensity.v`: `normal_density`, `normal_total`,
  `normal_mean`, `normal_variance` (the model for step 2), `std_normal`,
  `derivable_std_normal`, `std_normal_vanishes`.
- `Analysis/ImproperSubstitution.v`: `vanishes`,
  `improper_derivative_vanishing`; `Analysis/ImproperAlgebra.v`:
  `improper_ext`, `improper_plus`, `improper_scal`.
- `Analysis/ExpPolyDecay.v`: `poly_plus_exp_decay`.
- `Probability/Density.v`: `is_expectation`;
  `Probability/DensityIntegrable.v`: `integrable_dprob`;
  `Probability/DensityMeasure.v`: `dprob`, `expectation_density`;
  `Measure/Integrable.v`: `integrable_dominated`.
- `Statistics/NoncentralMean.v`: `normal_expectation_id` and
  `normal_expectation_sq`, the cases `n = 1, 2` for the integrands `x`
  and `x * x`. `pow x 2` is not syntactically `x * x`, so keep both and
  derive nothing twice: either prove the old lemmas from
  `normal_expectation_pow` or leave them.

**Obstacles.** None classical beyond `LEM` in the improper-integral
library. Put L1–L9 in `Probability` (beside `NormalDensity`) and L10–L13
where `NoncentralMean` is, or both in one Statistics file.

**Split.** One session, one or two files. Locators: AHS pp. 28–29;
Durrett p. 136.

**Checked against.** Avigad, Hölzl and Serafin, pp. 28–29 (rendered pages);
Durrett, p. 136 (rendered pages), p. 134 (page text). The Quince
declarations named were found by `git grep` at `ff165b0d`; the statements
typecheck at `2c4ebfcd`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## Characteristic functions (b3b)

**Statements.**

- F1. AHS, section 4.3, p. 29: if `a < b` are continuity points of a
  probability measure `μ` (`μ{a} = μ{b} = 0`), then
  `μ(a, b] = lim_{T→∞} (1/2π) ∫_{-T}^{T} (e^{-ita} - e^{-itb})/(it) φ(t) dt`.
  AHS give only a sketch.
- F2. Durrett, Theorem 3.3.11, p. 128, proof p. 129: for any `a < b`, the
  limit exists and equals `μ(a, b) + ½ μ({a, b})`.
- F3. Durrett, Exercise 1.7.5, p. 42, used on p. 129 for
  `S(T) = ∫₀ᵀ sin x/x dx → π/2`. Read with the correction under "Faults in
  the source": `S(a) = π/2 - cos a ∫₀^∞ e^{-ay}/(1 + y²) dy - sin a ∫₀^∞ y e^{-ay}/(1 + y²) dy`,
  so `|S(a) - π/2| ≤ 2/a` for `a ≥ 1`.

Departures, each stated next to the lemma it concerns:

- The integrand is complex. Its imaginary part is odd in `t`, because
  `φ(-t)` is the conjugate of `φ(t)`, so it integrates to `0` over
  `[-T, T]`. The hint states the real part,
  `K(t) = ((sin tb - sin ta)/t) Re φ(t) + ((cos ta - cos tb)/t) Im φ(t)`,
  written with `sinc` so that it is continuous at `t = 0`.
- `∫_{-T}^{T} K` is `inversion_integral`, a difference of two values of
  `Primitive.primitive`, so it needs no integrability hypothesis.
- The sine-integral bound is `|Si(u) - π/2| ≤ 1/u + 1/u²` for every
  `u > 0`. This is what the proof gives, and it implies Durrett's `2/u`
  for `u ≥ 1`.
- Durrett proves the identity in F3 by Fubini on a strip, and the limit
  in F2 by bounded convergence as `T → ∞`. This route uses neither: it
  differentiates in a parameter (steps 2 and 6) and bounds the limit
  explicitly (step 7).

**Route.**

1. `sinc x = sin x / x`, with `sinc 0 = 1`, decided by `LEM`. It is even,
   `|sinc| ≤ 1` (from `sin_lipschitz` at `0`), and continuous. Put
   `Si(u) = primitive sinc 0 u`. Then `Si' = sinc`, and `Si` is odd.
2. The damped integral `F(a, y) = ∫₀ᵃ e^{-xy} sinc x dx`
   (`damped_sine`). Its value at `y = 0` is `Si(a)`. For `Y > 0`,
   `|F(a, Y)| ≤ ∫₀ᵃ e^{-xY} dx ≤ 1/Y`. By `param_derivative`,
   `∂_y F(a, y) = -∫₀ᵃ e^{-xy} sin x dx`, and `FTC_Riemann` with the
   primitive `-e^{-xy}(y sin x + cos x)/(1 + y²)` gives
   `∫₀ᵃ e^{-xy} sin x dx = (1 - e^{-ay}(y sin a + cos a))/(1 + y²)`.
3. Integrate in `y` over `[0, Y]` (`FTC_Riemann` again):
   `Si(a) - F(a, Y) = arctan Y - R(a, Y)`, where
   `R(a, Y) = ∫₀^Y e^{-ay}(y sin a + cos a)/(1 + y²) dy` and
   `∫₀^Y dy/(1 + y²) = arctan Y` (`arctan_primitive`). Since
   `|y sin a + cos a| ≤ 1 + y` and `1/(1 + y²) ≤ 1`, the remainder satisfies
   `|R(a, Y)| ≤ ∫₀^Y e^{-ay}(1 + y) dy ≤ 1/a + 1/a²`
   (`ImproperExp.exp_decay` primitives).
4. `arctan Y → π/2` (L11): take `K = tan (π/2 - ε')` with
   `ε' = min(ε, π/4)`; `arctan` is increasing (`tan_strict_incr`,
   `tan_arctan`, `arctan_tan`). Combining steps 2–4 gives
   `|Si(a) - π/2| ≤ 1/Y + (π/2 - arctan Y) + 1/a + 1/a²` for every
   `Y > 0`, and so the bound of L17. `|Si| ≤ 4` (L18) follows:
   `|Si(u)| ≤ |u|` for `|u| ≤ 1`, and `π/2 + 2 ≤ 4` from `pi_bounds`.
5. The kernel (L19–L27). By the addition formulas (`sin_cos_plus`) and
   linearity, `K(t) = E [(x - a) sinc ((x - a) t) - (x - b) sinc ((x - b) t)]`,
   which is Durrett's integrand `(sin t(x - a) - sin t(x - b))/t`. Its
   modulus is at most `b - a` (`sin_lipschitz`). `K` is even.
6. Exchange without Fubini (L28). Let
   `H(T) = E [2 Si((x - a) T) - 2 Si((x - b) T)]`. Both `I(T) = ∫_{-T}^{T} K`
   and `H` vanish at `T = 0` and have derivative `2 K(T)`: `I` by
   `derivable_pt_lim_primitive` and evenness, and `H` by
   `derivable_integral` with the constant bound `2 (b - a)` from step 5.
   `deriv_zero_const` then gives `I = H`. This is Durrett's (∗).
7. The limit with an explicit bound (L29). Put
   `D_T(x) = 2 Si((x - a) T) - 2 Si((x - b) T)` and
   `h(x) = π sgn(x - a) - π sgn(x - b)`, which is `2π` on `(a, b)`, `π` at
   `a` and `b`, and `0` outside. Then
   `E h = 2π (Q(a, b) + ½ (Q{a} + Q{b}))`. For `δ > 0`:
   - if `|x - a| ≥ δ` and `|x - b| ≥ δ`, then
     `|D_T(x) - h(x)| ≤ 4 (1/(Tδ) + 1/(Tδ)²)`, by L17 and oddness;
   - at `x = a` and at `x = b`, `|D_T(x) - h(x)| ≤ 2 (1/(T(b - a)) + 1/(T(b - a))²)`;
   - everywhere, `|D_T(x) - h(x)| ≤ 16 + 2π ≤ 24`, by L18.

   `Q(0 < |x - a| < 1/(n + 1)) → 0` by `measure_continuous_above`,
   because the sets decrease to the empty set; the same holds at `b`. So
   choose `δ` first and then `T`. Quince's `dominated_convergence` runs
   along `nat`-indexed sequences, so this bound replaces Durrett's
   bounded convergence in the real parameter `T`.
8. F1 (L30): `F(b) - F(a) = Q(a, b) + Q{b}`, and `Q{a} = Q{b} = 0` at
   continuity points.

**Lemmas in build order.**

L1–L18. The sine integral (`Analysis` layer):

```coq
(* in a section over `{ExcludedMiddle} *)
Definition sinc (x : R) : R
  := match LEM (x = 0) _ with
     | inl _ => 1
     | inr _ => sin x / x
     end.
Lemma sinc_0 : sinc 0 = 1.
Lemma sinc_mult (x : R) : x * sinc x = sin x.
Lemma sinc_opp (x : R) : sinc (- x) = sinc x.
Lemma sinc_abs_le (x : R) : Rabs (sinc x) ≤ 1.
Lemma continuity_pt_sinc (x : R) : continuity_pt sinc x.
Definition sine_integral (u : R) : R := primitive sinc continuity_pt_sinc 0 u.
Lemma sine_integral_0 : sine_integral 0 = 0.
Lemma derivable_pt_lim_sine_integral (u : R) : derivable_pt_lim sine_integral u (sinc u).
Lemma sine_integral_opp (u : R) : sine_integral (- u) = - sine_integral u.
Lemma arctan_limit (eps : R) (he : 0 < eps)
  : {K : R & forall Y, K ≤ Y -> pi / 2 - eps < arctan Y}.
Lemma continuity_damped_sinc (y x : R) : continuity_pt (fun z => exp (- (z * y)) * sinc z) x.
Definition damped_sine (a y : R) : R
  := primitive (fun z => exp (- (z * y)) * sinc z) (continuity_damped_sinc y) 0 a.
Lemma damped_sine_0 (a : R) : damped_sine a 0 = sine_integral a.
Lemma damped_sine_bound (a Y : R) (ha : 0 ≤ a) (hY : 0 < Y) : Rabs (damped_sine a Y) ≤ / Y.
Lemma derivable_pt_lim_damped_sine (a y : R) (ha : 0 ≤ a)
  : derivable_pt_lim (damped_sine a) y
      (- ((1 - exp (- (a * y)) * (y * sin a + cos a)) / (1 + y * y))).
Theorem sine_integral_near (u : R) (hu : 0 < u)
  : Rabs (sine_integral u - pi / 2) ≤ / u + / (u * u).
Corollary sine_integral_bound (u : R) : Rabs (sine_integral u) ≤ 4.
```

L19–L30. The inversion formula (`Statistics` layer):

```coq
(* in a section over `{Univalence} `{ExcludedMiddle} (Q : (R -> HProp) -> R)
   `{!IsProbabilityMeasure Q} *)
Definition sinc_diff (a b t : R) : R := b * sinc (t * b) - a * sinc (t * a).
Definition cosc_diff (a b t : R) : R
  := b * (sin (t * b / 2) * sinc (t * b / 2)) - a * (sin (t * a / 2) * sinc (t * a / 2)).
Definition inversion_kernel (a b t : R) : R
  := sinc_diff a b t * Re (char_fn Q t) + cosc_diff a b t * Im (char_fn Q t).
Lemma sinc_diff_mult (a b t : R) : t * sinc_diff a b t = sin (t * b) - sin (t * a).
Lemma cosc_diff_mult (a b t : R) : t * cosc_diff a b t = cos (t * a) - cos (t * b).
Lemma continuity_inversion_kernel (a b t : R) : continuity_pt (inversion_kernel a b) t.
Lemma inversion_kernel_even (a b t : R) : inversion_kernel a b (- t) = inversion_kernel a b t.
Definition inversion_integral (a b T : R) : R
  := primitive (inversion_kernel a b) (continuity_inversion_kernel a b) 0 T
     - primitive (inversion_kernel a b) (continuity_inversion_kernel a b) 0 (- T).
Lemma inversion_kernel_expectation (a b t : R)
  : inversion_kernel a b t
    = expectation Q (fun x => (x - a) * sinc ((x - a) * t) - (x - b) * sinc ((x - b) * t)).
Lemma sinc_increment_bound (a b x t : R) (hab : a ≤ b)
  : Rabs ((x - a) * sinc ((x - a) * t) - (x - b) * sinc ((x - b) * t)) ≤ b - a.
Theorem inversion_exchange `{HasTrChoice 0 nat} (a b T : R) (hab : a ≤ b)
  : inversion_integral a b T
    = expectation Q (fun x => 2 * sine_integral ((x - a) * T) - 2 * sine_integral ((x - b) * T)).
Theorem levy_inversion `{HasTrChoice 0 nat} (a b : R) (hab : a < b) (eps : R) (he : 0 < eps)
  : merely {K : R & forall T, K ≤ T
              -> Rabs (/ (2 * pi) * inversion_integral a b T
                       - (Q (open_interval a b) + / 2 * (Q (point a) + Q (point b)))) < eps}.
Corollary levy_inversion_continuity `{HasTrChoice 0 nat} (a b : R) (hab : a < b)
  (ha : Q (point a) = 0) (hb : Q (point b) = 0) (eps : R) (he : 0 < eps)
  : merely {K : R & forall T, K ≤ T
              -> Rabs (/ (2 * pi) * inversion_integral a b T
                       - (distribution_function Q b - distribution_function Q a)) < eps}.
Example inversion_kernel_at (a b t : R)
  : inversion_kernel a b t
    = (b * sinc (t * b) - a * sinc (t * a)) * Re (char_fn Q t)
      + (b * (sin (t * b / 2) * sinc (t * b / 2)) - a * (sin (t * a / 2) * sinc (t * a / 2)))
        * Im (char_fn Q t)
  := idpath.
```

Tested: L17 on a grid of `u ∈ (0, 30]` (the largest excess of
`|Si(u) - π/2|` over `1/u + 1/u²` was `-0.0013`, so the bound held
everywhere on the grid), and `|Si| ≤ 4` on the same grid; the identity of
step 3 at `(a, Y) = (1, 3), (5, 0.7), (2.5, 10)`, with `|F(a, Y)| ≤ 1/Y`;
the closed form of step 2; L22, L23 and the expectation form of L26
(against the real part of `(e^{-ita} - e^{-itb})/(it) e^{itx}`) on 1,000
random points; and the whole formula for `½δ₀ + ½δ₁` on `(0, 1)` (target
`½`; `0.4998` at `T = 1000`) and for `δ₀` on `(-1, 1)` (target `1`;
`0.9996` at `T = 1000`), through L28's right side.

**Already in Quince.**

- `Analysis/Primitive.v`: `primitive`, `derivable_pt_lim_primitive`,
  `primitive_increment` (so `inversion_integral` is `RiemannInt` over
  `[-T, T]` when `T ≥ 0`).
- `Analysis/Arctan.v`: `arctan`, `arctan_primitive`, `arctan_bounds`,
  `tan_strict_incr`, `tan_arctan`, `arctan_tan`; `Analysis/Pi.v`: `pi`,
  `atan_density`, `pi_bounds`.
- `Analysis/ParamDerivative.v`: `param_derivative`; `Analysis/FTC.v`:
  `FTC_Riemann`; `Analysis/MeanValue.v`: `deriv_zero_const`;
  `Analysis/ImproperExp.v`: `exp_decay`,
  `derivable_pt_lim_exp_decay_primitive`; `Analysis/ExpDerivative.v`:
  `derivable_pt_lim_exp_comp`.
- `Analysis/TrigBounds.v`: `sin_lipschitz`, `sin_abs_le`;
  `Analysis/TrigIdentities.v`: `sin_cos_plus`, `sin_cos_neg`.
- `Measure/DerivableIntegral.v`: `derivable_integral`;
  `Measure/MeasureContinuity.v`: `measure_continuous_above`;
  `Measure/LebesgueIntervals.v`: `point`; `Probability/DistributionFunction.v`:
  `distribution_function`.
- `Statistics/CharFnContinuity.v`: `char_fn_re_continuous`,
  `char_fn_im_continuous` (continuity of `K`).

Quince has no sine integral and no Dirichlet integral `∫₀^∞ sin x/x dx`
(`git grep` for `sinc` finds only a comment in
`Statistics/TruncationBound.v`). (b3) was proved without inversion, so
nothing else depends on this row.

**Obstacles.**

- `sinc` and `sgn` are decided by `LEM`; continuity of `sinc` at `0` needs
  `|sin x - x| ≤ |x|³/6` (`CosZero.sin_ge_cubic` and its mirror, or
  (a1b)'s L4 at `(a, b) = (0, 1)`).
- `derivable_integral` takes `HasTrChoice 0 nat`, so L28–L30 do too.
- With `Analysis/Complex` imported, write `(2 : R)` and `(4 : R)` where the
  scope is ambiguous (parent hint, Landed (a2)).

**Split.**

- (b3b1) L1–L18, `Analysis/SineIntegral.v`. One session. Locator:
  Durrett p. 42 (with the correction below).
- (b3b2) L19–L30, `Statistics/LevyInversion.v`, over (b3b1). One
  session. Locators: Durrett pp. 128–129; AHS p. 29.

**Faults in the source.** Durrett, Exercise 1.7.5, p. 42, prints
`∫₀ᵃ (sin x)/x dx = arctan(a) - (cos a) ∫₀^∞ e^{-ay}/(1 + y²) dy - (sin a) ∫₀^∞ y e^{-ay}/(1 + y²) dy`.
Integrating in `y` first gives `∫₀^∞ dy/(1 + y²) = π/2`, not `arctan(a)`.
Corrected: `π/2` in place of `arctan(a)`, and the conclusion
`|∫₀ᵃ (sin x)/x dx - π/2| ≤ 2/a`. It gives the limit `S(T) → π/2`
that the proof of Theorem 3.3.11 cites on p. 129. Checked numerically at `a = 1, 2, 10`: the `π/2`
form agrees with `Si(a)` to `10⁻⁶`, while the `arctan` form is off by
`0.785` at `a = 1`. The printed inequality with `arctan(a)` happens to
hold on `[1, 31]` in the same test, but the exercise's argument does not
give it.

**Checked against.** Avigad, Hölzl and Serafin, p. 29 (rendered pages);
Durrett, pp. 42, 128–129 (rendered pages). The Quince declarations named
were found by `git grep` at `ff165b0d`; the statements typecheck at
`2c4ebfcd`, with their proofs `Admitted` unless a proof is shown, in a
scratch file outside the repository.

## Characteristic functions (c2b)

Durrett proves Skorokhod's representation on the line in full (Theorem
3.2.8, pp. 118–119), and Quince has the quantile law that his proof
uses, so this section is short. It lists only the departures.

**Statements.**

- F1. Gentle, Theorem 1.36, p. 88: if `Xₙ →d X`, there are `Yₙ =d Xₙ`
  and `Y =d X` with `Yₙ → Y` almost surely. Gentle states it for random
  vectors and leaves the proof as an exercise. The row and this hint are
  on the line.
- F2. Durrett, Theorem 3.2.8, p. 118: if `Fₙ ⇒ F_∞`, there are `Yₙ`,
  `1 ≤ n ≤ ∞`, with distribution `Fₙ` and `Yₙ → Y_∞` a.s. The proof is on
  `Ω = (0, 1)` with Lebesgue measure and `Yₙ(x) = sup{y : Fₙ(y) < x}`.
- F3. AHS, section 4.1, theorem `Skorohod`, p. 25: the same, with
  `Yₙ x → Y x` for every `x` of the sample space.

**Route.** Durrett's two steps, (a) `lim inf ≥` and (b) `lim sup ≤`
(p. 119), with these departures:

1. Quince's `quantile G u = inf {t | u ≤ G t}` is Durrett's
   `sup {y : F(y) < u}` for `u ∈ (0, 1)`. Off `(0, 1)` every quantile is
   `0` (`QuantileLaw`), so there is nothing to prove there.
2. Durrett's exceptional set is "countable since the `(a_x, b_x)` are
   disjoint and each nonempty interval contains a different rational
   number". Replace it by an inclusion that needs no enumeration and no
   choice. If `u ∈ (0, 1)` is not a value `F₀(grid_point j)` of `F₀` on
   the grid, then `F₀` is not constant `= u` on any open interval, since
   such an interval contains a grid point (`grid_point_between`). Hence
   `F₀(y) < u` below the quantile and `F₀(y) > u` above it (L2, L3). The
   exceptional set lies inside `{F₀(grid_point j) | j}`, a countable union
   of points of Lebesgue measure `0` (`lebesgue_point`, `ae_countable`).
3. Continuity points of `F₀` in any open interval come from
   `monotone_continuity_point`, and weak convergence gives convergence at
   them (`weak_conv_iff_distribution`).
4. The conclusion is stated with distribution functions, as
   `GaussianLinear.linear_form_normal` is. Equal laws on Borel sets
   need (b4)'s route through `MeasureUnique`.
5. AHS's everywhere form (L7): set `Yₙ` and `Y` to `0` on the null set
   `ae_null` of L5, decided by `LEM`. That set is measurable, so the maps
   stay measurable, and the distribution functions change by a null set
   only.

**Lemmas in build order.**

```coq
(* in a section over `{Univalence} `{ExcludedMiddle} *)
Definition law_quantile (Q : (R -> HProp) -> R) `{!IsProbabilityMeasure Q} : R -> R
  := quantile (distribution_function Q) (distribution_mono Q) (distribution_lim_neg Q)
       (distribution_lim_pos Q).
Example law_quantile_at (Q : (R -> HProp) -> R) `{!IsProbabilityMeasure Q}
  : law_quantile Q
    = quantile (distribution_function Q) (distribution_mono Q) (distribution_lim_neg Q)
        (distribution_lim_pos Q)
  := idpath.
Lemma lt_of_lt_quantile (Q : (R -> HProp) -> R) `{!IsProbabilityMeasure Q} (u y : R)
  (p : open_interval 0 1 u) (h : y < law_quantile Q u)
  : distribution_function Q y < u.
Lemma le_of_quantile_lt (Q : (R -> HProp) -> R) `{!IsProbabilityMeasure Q} (u y : R)
  (p : open_interval 0 1 u) (h : law_quantile Q u < y)
  : u ≤ distribution_function Q y.
Lemma lt_of_quantile_lt (Q : (R -> HProp) -> R) `{!IsProbabilityMeasure Q} (u y : R)
  (p : open_interval 0 1 u) (hu : forall j, u <> distribution_function Q (grid_point j))
  (h : law_quantile Q u < y)
  : u < distribution_function Q y.

(* adding (Q : nat -> (R -> HProp) -> R) `{forall n, IsProbabilityMeasure (Q n)}
   (Q0 : (R -> HProp) -> R) `{!IsProbabilityMeasure Q0}
   (hF : forall t, continuity_pt (distribution_function Q0) t
         -> Un_cv (fun n => distribution_function (Q n) t) (distribution_function Q0 t)) *)
Theorem quantile_converges (u : R) (p : open_interval 0 1 u)
  (hu : forall j, u <> distribution_function Q0 (grid_point j))
  : Un_cv (fun n => law_quantile (Q n) u) (law_quantile Q0 u).
(* adding `{HasTrChoice 0 nat} *)
Theorem quantile_converges_ae
  : ae (pmeasure unit_uniform)
      (fun u => Un_cv (fun n => law_quantile (Q n) u) (law_quantile Q0 u)).

(* back in the first section *)
Theorem skorokhod `{HasTrChoice 0 nat} (Q : nat -> (R -> HProp) -> R)
  `{forall n, IsProbabilityMeasure (Q n)} (Q0 : (R -> HProp) -> R) `{!IsProbabilityMeasure Q0}
  (w : weak_conv Q Q0)
  : (forall n t, distribution_function (law unit_uniform (law_quantile (Q n))) t
                 = distribution_function (Q n) t)
    * (forall t, distribution_function (law unit_uniform (law_quantile Q0)) t
                 = distribution_function Q0 t)
    * ae (pmeasure unit_uniform)
        (fun u => Un_cv (fun n => law_quantile (Q n) u) (law_quantile Q0 u)).
Theorem skorokhod_pointwise `{HasTrChoice 0 nat} (Q : nat -> (R -> HProp) -> R)
  `{forall n, IsProbabilityMeasure (Q n)} (Q0 : (R -> HProp) -> R) `{!IsProbabilityMeasure Q0}
  (w : weak_conv Q Q0)
  : {Y : nat -> R -> R & {Y0 : R -> R &
      (forall n, IsMeasurableMap (Y n)) * IsMeasurableMap Y0
      * (forall n t, distribution_function (law unit_uniform (Y n)) t
                     = distribution_function (Q n) t)
      * (forall t, distribution_function (law unit_uniform Y0) t = distribution_function Q0 t)
      * (forall u, Un_cv (fun n => Y n u) (Y0 u))}}%type.
```

These are L1–L7 in order. Tested by hand on `Fₙ` uniform on
`(0, 1 + 1/n)`, where `qₙ(u) = u (1 + 1/n) → u`.

**Already in Quince.** `Statistics/QuantileLaw.v`: `quantile`,
`quantile_spec`, `quantile_le`, `le_of_quantile_le`, `measurable_quantile`,
`quantile_law_distribution`; `Probability/UnitUniform.v`: `unit_uniform`;
`Probability/DistributionFunction.v`: `distribution_mono`,
`distribution_lim_neg`, `distribution_lim_pos`,
`distribution_right_continuous` (the right-continuity that
`le_of_quantile_le` asks for); `Analysis/MonotoneContinuity.v`:
`monotone_continuity_point`; `Measure/RealDense.v`: `grid_point`,
`grid_point_between`; `Measure/LebesgueBorel.v`: `lebesgue_point`;
`Measure/AlmostEverywhere.v`: `ae` (a record carrying its null set
`ae_null`); `Measure/AELimit.v`: `ae_countable`;
`Probability/WeakConverse.v`: `weak_conv_iff_distribution`. Section 6's
Convergence in distribution (c2), countable atoms, is not needed on this
route.

**Obstacles.** `LEM` decides the order comparisons and step 5's case
split. `HasTrChoice 0 nat` enters through `quantile_law_distribution` and
`ae_countable`. In a `{_ & _ * _}` type write `%type` or `prod`
(`pitfalls.md`, Notations).

**Split.** One session, `Statistics/Skorokhod.v`. Locators: Durrett
pp. 118–119; Gentle p. 88; AHS p. 25.

**Faults in the source.** None found. Durrett's countability argument is
sound; step 2 replaces it only to avoid enumerating a countable set.

**Checked against.** Gentle, p. 88 (rendered pages); Durrett, pp. 118–119
(rendered pages); Avigad, Hölzl and Serafin, p. 25 (rendered pages). The
Quince declarations named were found by `git grep` at `ff165b0d`; the
statements typecheck at `2c4ebfcd`, with their proofs `Admitted` unless a
proof is shown, in a scratch file outside the repository.

## Characteristic functions (c3c)

Durrett, Theorem 3.3.17 (ii), pp. 132–133, and Mathlib's
`isTightMeasureSet_of_tendsto_charFun` both give complete proofs, and
Quince's `CharFnTight.tight_of_char_fn` is the same proof with a limit
known to be a characteristic function. So this section is short. The one
missing piece is bounded convergence when the limit is only measurable.

**Statements.**

- F1. Mathlib `LevyConvergence.lean`, `isTightMeasureSet_of_tendsto_charFun`,
  line 44: on a finite-dimensional real inner product space, if
  `charFun (μ n) t → f t` for every `t` and `f` is continuous at `0`, then
  `{μ n}` is tight. On `R` this is the row.
- F2. Durrett, Theorem 3.3.17 (ii), p. 132: if `φₙ(t)` converges
  pointwise to a limit `φ(t)` that is continuous at `0`, then the `μₙ` are
  tight, and they converge weakly to the measure with characteristic
  function `φ`. The tightness part is on pp. 132–133.

Quince form: only the real parts need converge, to a real `f`
continuous at `0`. This is weaker than F1's hypothesis, as
`tight_of_char_fn`'s is.

**Route.**

1. `f 0 = 1`, since `Re φₙ(0) = 1` (`char_fn_0`) and limits are unique.
2. Bounded convergence to an arbitrary pointwise limit `g` (L1): `g` is
   measurable (`measurable_real_lim`) and bounded, so `piece g a b` is
   integrable (`integrable_piece`), and `dominated_convergence` applies
   exactly as in `riemann_bounded_convergence`, without
   `RiemannInt g`.
3. If `g ≤ c` on `[a, b)`, then `∫ piece g ≤ c (b - a)` (L2), so the Riemann
   integrals of `1 - Re φₙ` over `[-u, u]` are eventually below
   `2u · ε/4 + ε'` (L3). Choose `u` from the continuity of `f` at `0`.
4. Then follow `tight_of_char_fn`'s proof with this eventual bound in
   place of `I₀`: `truncation_bound` for `n ≥ K` and `tail_small_finite`
   for `n < K`.

**Lemmas in build order.**

```coq
(* in a section over `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} *)
Theorem riemann_bounded_limit (f : nat -> R -> R) (g : R -> R)
  (cf : forall n x, continuity_pt (f n) x)
  (B : R) (hb : forall n x, Rabs (f n x) ≤ B) (hl : forall x, Un_cv (fun n => f n x) (g x))
  (a b : R) (hab : a ≤ b) (pf : forall n, Riemann_integrable (f n) a b)
  : Un_cv (fun n => RiemannInt (f n) a b (pf n)) (integral lebesgue (piece g a b)).
Lemma integral_piece_le (g : R -> R) (a b c : R)
  `{!IsIntegrable lebesgue (piece g a b)} (hab : a ≤ b) (hg : forall y, a ≤ y -> y < b -> g y ≤ c)
  : integral lebesgue (piece g a b) ≤ c * (b - a).
Lemma riemann_bounded_limsup (f : nat -> R -> R) (g : R -> R)
  (cf : forall n x, continuity_pt (f n) x)
  (B : R) (hb : forall n x, Rabs (f n x) ≤ B) (hl : forall x, Un_cv (fun n => f n x) (g x))
  (a b c : R) (hab : a ≤ b) (hg : forall y, a ≤ y -> y < b -> g y ≤ c)
  (pf : forall n, Riemann_integrable (f n) a b) (eps : R) (he : 0 < eps)
  : merely {K : nat & forall n, (K <= n)%nat -> RiemannInt (f n) a b (pf n) < c * (b - a) + eps}.

(* adding (Q : nat -> (R -> HProp) -> R) `{forall n, IsProbabilityMeasure (Q n)} *)
Lemma char_limit_0 (f : R -> R)
  (hc : forall t, Un_cv (fun n => Re (char_fn (Q n) t)) (f t))
  : f 0 = 1.
Theorem tight_of_char_limit (f : R -> R) (cf : continuity_pt f 0)
  (hc : forall t, Un_cv (fun n => Re (char_fn (Q n) t)) (f t))
  : tight Q.
```

These are L1–L5. No numeric test applies, since L5 is a tightness
statement; L1 is `riemann_bounded_convergence` with its continuity
hypothesis on `g` dropped.

**Already in Quince.** `Measure/RiemannBoundedConvergence.v`:
`riemann_bounded_convergence` (the model for L1);
`Measure/DominatedConvergence.v`: `dominated_convergence`,
`integrable_dominated_limit`; `Measure/MeasurableLimit.v`:
`measurable_real_lim`; `Measure/LebesgueRiemann.v`: `integrable_piece`;
`Measure/LebesgueContinuous.v`: `lebesgue_riemann_continuous`;
`Statistics/CharFnTight.v`: `tight`, `tight_of_char_fn` (the model for
L5), `tail_small_finite`; `Statistics/TruncationBound.v`:
`truncation_bound`; `Statistics/CharacteristicFunction.v`: `char_fn_0`.

A corollary, not part of the row: with `tight_subseq`, `char_fn_weak`,
`levy_uniqueness` and `Un_cv_of_subseq`, L5 gives the rest of Durrett's
3.3.17 (ii), that `f` is the real part of a characteristic function and
the `Qₙ` converge weakly to its law. It needs the imaginary parts to
converge too. The hint proposes no row for it.

**Obstacles.** `HasTrChoice 0 nat`, through `integrable_piece` and
`lebesgue_riemann_continuous`, as in (c3b).

**Split.** One session, beside `CharFnTight` (L1–L3 in
`Measure/RiemannBoundedConvergence.v` or a new Measure file, L4–L5 in a
Statistics file). Locators: Mathlib `LevyConvergence.lean` line 44;
Durrett pp. 132–133.

**Checked against.** Durrett, p. 132 (page text), pp. 132–133 (rendered
pages); Mathlib at `56a00585`. The Quince declarations named were found by
`git grep` at `ff165b0d`; the statements typecheck at `2c4ebfcd`, with their
proofs `Admitted` unless a proof is shown, in a scratch file outside the
repository.

## Characteristic functions (c4b)

**Statements.**

- F1. Mathlib `LevyConvergence.lean`,
  `ProbabilityMeasure.tendsto_iff_tendsto_charFun`, line 214: on a
  finite-dimensional real inner product space `E`, probability measures
  `μ n` converge weakly to `μ₀` if and only if
  `charFun (μ n) t → charFun μ₀ t` for every `t : E`.
- F2. Mathlib `IntegralCharFun.lean`,
  `measureReal_abs_dual_gt_le_integral_charFunDual`, line 153: for a
  probability measure `μ` on a real normed space `E`, `L : StrongDual ℝ E`
  and `r > 0`,
  `μ.real {x | r < |L x|} ≤ 2⁻¹ * r * ‖∫ t in -2 * r⁻¹..2 * r⁻¹, 1 - charFunDual μ (t • L)‖`.
- F3. Durrett, Theorem 3.10.5, p. 200: random vectors `Xₙ ⇒ X_∞` if and
  only if `φₙ(t) → φ_∞(t)`. Theorem 3.10.6 (Cramér–Wold), p. 200:
  `θ · Xₙ ⇒ θ · X_∞` for every `θ ∈ R^d` suffices.

Durrett's proof of 3.10.5 reduces to tightness of the coordinates and
then argues "as in the proof of Theorem 3.3.17". That needs Helly's
theorem in `R^d` (Theorem 3.10.3, p. 199, whose last step is left to the
reader) and uniqueness (Theorem 3.10.4, p. 199). Mathlib's proof
(`tendsto_of_tendsto_charFun`, line 201) uses tightness (line 44) and
`tendsto_of_tight_of_separatesPoints` (line 152), which rests on
Prokhorov's compactness theorem. Quince has none of these in `R^d`.

Quince form and departures:

- `E` is `Fin d -> R` with `dot`. Quince has no class of
  finite-dimensional inner product spaces with a Borel σ-algebra
  (`git grep` finds only `LinearAlgebra/InnerProduct.IsInnerProduct`),
  and every such space is isometric to this one.
- F2 holds for any measurable `L : X -> R` on any probability space,
  with no norm. It is `truncation_bound` for the law of `L`, and its
  proof is one line (L4, with proof).
- Weak convergence is tested on bounded continuous `g` for the sup
  metric, the topology of `Measure/VecGrid`'s local `open_vec`.

**Route.** Tightness and Stone–Weierstrass, with no Helly and no
separate uniqueness theorem. The idea follows the (b2) plan of the
parent hint (`CharFnCompact`) and the shape of Mathlib's
`tendsto_of_tight_of_separatesPoints`.

1. Definitions (L1–L3): `weak_conv_vec`; `char_fn_vec Q t` is the
   characteristic function of the law of `t · x` at `1`, so its parts are
   `E cos (t · x)` and `E sin (t · x)` (L6).
2. The easy direction (L9): `cos (t · x)` and `sin (t · x)` are bounded
   and continuous.
3. Tightness (L10–L12): `φ` of the law of `t · x` at `s` is `char_fn_vec`
   at `s t` (L7), so each coordinate's characteristic functions converge,
   and `tight_of_char_fn` makes each coordinate tight. A union bound over
   the `d` coordinates gives one box `[-M, M]^d` carrying `1 - ε` of every
   `Qₙ`; enlarge `M` for `Q0` by `tail_small`.
4. Approximation on a box (L13–L17). Put
   `uᵢ(x) = cos (c xᵢ + c (M + 1))` with `c = π/(2(M + 1))`, which is
   `CharFnInterval.ucos` in each coordinate. The polynomials in the `uᵢ`
   (`IsCosPolyVec`) form a function algebra on the compact box
   `[-(M + 1), M + 1]^d` (`compact_box`, as a subtype like
   `ExpSpan.box_space`). It contains the constants and separates points,
   because each `ucos` is strictly decreasing there (`ucos_decreasing`).
   So `stone_weierstrass` gives `p` within `ε` of `g` on the box. Off the
   box each `uᵢ(xᵢ)` is a value `uᵢ(yᵢ)` with `yᵢ` in the interval
   (`ucos_value`), so `p(x) = p(y)` for a `y` in the box (L15), and
   `|p| ≤ B + ε` everywhere. Products of cosines are cosine sums
   (`cos_mult_cos`), so `p` is a `cosine_sum_vec` (L14).
5. Convergence on cosine sums (L18):
   `E cos (w · x + b) = cos b Re φ(w) - sin b Im φ(w)`, which is linear
   in the list.
6. The theorem (L19): split `|Eₙ g - E₀ g|` into `|Eₙ (g - p)|`,
   `|Eₙ p - E₀ p|` and `|E₀ (p - g)|`. The outer two are at most
   `ε + 2 (B + ε) ε` by the box bound, as in
   `CharFnCompact.expectation_near_poly`. The iff (L20) adds step 2.
   Cramér–Wold (L21): weak convergence of each line gives convergence of
   `char_fn_vec` at every `t` by `char_fn_weak` at `s = 1`.

**Lemmas in build order.**

L1–L4. Definitions and the functional truncation bound:

```coq
(* with the local instance  #[local] Instance open_vec_scratch (n : nat)
   : Open (Fin n -> R) := open_metric sup_dist,  as Measure/VecGrid's open_vec *)
Definition weak_conv_vec `{Univalence} `{ExcludedMiddle} {d : nat}
  (Q : nat -> ((Fin d -> R) -> HProp) -> R) (Q0 : ((Fin d -> R) -> HProp) -> R) : Type
  := forall g : (Fin d -> R) -> R, IsContinuous g -> forall c : R, (forall x, Rabs (g x) ≤ c)
     -> Un_cv (fun n => expectation (Q n) g) (expectation Q0 g).
Definition char_fn_vec `{Univalence} `{ExcludedMiddle} {d : nat}
  (Q : ((Fin d -> R) -> HProp) -> R) (t : Fin d -> R) : C
  := char_fn (law Q (fun x => dot t x)) 1.
Definition tight_vec {d : nat} (Q : nat -> ((Fin d -> R) -> HProp) -> R) : Type
  := forall i : Fin d, tight (fun n => law (Q n) (fun x => x i)).

(* in a section over `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}
   (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P} (L : X -> R) `{!IsMeasurableMap L} *)
Theorem truncation_bound_functional (u I : R) (hu : 0 < u)
  (hI : is_integral (fun t => 1 - Re (char_fn (law P L) t)) (- u) u I)
  : P (level_gt (fun x => Rabs (L x)) (2 / u)) ≤ / u * I.
Proof.
  exact (truncation_bound (law P L) (IsProbabilityMeasure0 := isprobabilitymeasure_law P L)
           u I hu hI).
Qed.
```

L5–L12. Lines, the easy direction, tightness:

```coq
(* in a section over `{Univalence} `{ExcludedMiddle} {d : nat} *)
Lemma measurable_dot_l (t : Fin d -> R) : IsMeasurableMap (fun x : Fin d -> R => dot t x).
Lemma char_fn_vec_line (Q : ((Fin d -> R) -> HProp) -> R) `{!IsProbabilityMeasure Q}
  (t : Fin d -> R) (s : R)
  : char_fn (law Q (fun x => dot t x)) s = char_fn_vec Q (fun i => s * t i).
Lemma char_fn_vec_parts (Q : ((Fin d -> R) -> HProp) -> R) `{!IsProbabilityMeasure Q}
  (t : Fin d -> R)
  : char_fn_vec Q t
    = Build_C (expectation Q (fun x => cos (dot t x))) (expectation Q (fun x => sin (dot t x))).
(* adding (Q : nat -> ((Fin d -> R) -> HProp) -> R) `{forall n, IsProbabilityMeasure (Q n)}
   (Q0 : ((Fin d -> R) -> HProp) -> R) `{!IsProbabilityMeasure Q0} *)
Theorem char_fn_vec_weak (w : weak_conv_vec Q Q0) (t : Fin d -> R)
  : Un_cv (fun n => Re (char_fn_vec (Q n) t)) (Re (char_fn_vec Q0 t))
    * Un_cv (fun n => Im (char_fn_vec (Q n) t)) (Im (char_fn_vec Q0 t)).
Lemma weak_conv_line
  (hc : forall t, Un_cv (fun n => Re (char_fn_vec (Q n) t)) (Re (char_fn_vec Q0 t))
                  * Un_cv (fun n => Im (char_fn_vec (Q n) t)) (Im (char_fn_vec Q0 t)))
  `{HasTrChoice 0 nat} (t : Fin d -> R)
  : weak_conv (fun n => law (Q n) (fun x => dot t x)) (law Q0 (fun x => dot t x)).
Theorem tight_vec_of_char_fn `{HasTrChoice 0 nat}
  (hc : forall t, Un_cv (fun n => Re (char_fn_vec (Q n) t)) (Re (char_fn_vec Q0 t)))
  : tight_vec Q.
Lemma tight_vec_box (ht : tight_vec Q) (eps : R) (he : 0 < eps)
  : merely {M : R & forall n,
      Q n (fun x => Build_HProp (~ vec_box (fun _ => - M) (fun _ => M) x)) < eps}.
```

L13–L18. Cosine sums and the box approximation:

```coq
Fixpoint cosine_sum_vec {d : nat} (l : list (R * ((Fin d -> R) * R))) (x : Fin d -> R) : R
  := match l with
     | nil => 0
     | (c, (w, b)) :: l' => c * cos (dot w x + b) + cosine_sum_vec l' x
     end.
Example cosine_sum_vec_nil {d : nat} (x : Fin d -> R) : cosine_sum_vec nil x = 0 := idpath.
Inductive IsCosPolyVec {d : nat} (c s : R) : ((Fin d -> R) -> R) -> Type :=
| cospoly_const (k : R) : IsCosPolyVec c s (fun _ => k)
| cospoly_coord (i : Fin d) : IsCosPolyVec c s (fun x => cos (c * x i + s))
| cospoly_plus (p q : (Fin d -> R) -> R)
    : IsCosPolyVec c s p -> IsCosPolyVec c s q -> IsCosPolyVec c s (fun x => p x + q x)
| cospoly_mult (p q : (Fin d -> R) -> R)
    : IsCosPolyVec c s p -> IsCosPolyVec c s q -> IsCosPolyVec c s (fun x => p x * q x).

(* in a section over `{Funext} `{ExcludedMiddle} {d : nat} *)
Lemma cospoly_cosine_sum_vec (c s : R) (p : (Fin d -> R) -> R) (hp : IsCosPolyVec c s p)
  : {l : list (R * ((Fin d -> R) * R)) & forall x, p x = cosine_sum_vec l x}.
Lemma cospoly_box_value (M : R) (hM : 0 ≤ M) (p : (Fin d -> R) -> R)
  (hp : IsCosPolyVec (pi / ((M + 1) + (M + 1))) (pi / ((M + 1) + (M + 1)) * (M + 1)) p)
  (x : Fin d -> R)
  : {y : Fin d -> R & prod (vec_box (fun _ => - (M + 1)) (fun _ => M + 1) y) (p y = p x)}.

(* in a section over `{Univalence} `{ExcludedMiddle} {d : nat} *)
Theorem approx_cosine_sum_vec (g : (Fin d -> R) -> R) `{!IsContinuous g} (B : R)
  (hB : forall x, Rabs (g x) ≤ B) (M eps : R) (hM : 0 ≤ M) (he : 0 < eps)
  : merely {l : list (R * ((Fin d -> R) * R)) &
      prod (forall x, vec_box (fun _ => - M) (fun _ => M) x -> Rabs (cosine_sum_vec l x - g x) ≤ eps)
           (forall x, Rabs (cosine_sum_vec l x) ≤ B + eps)}.
(* adding Q and Q0 as above *)
Lemma expectation_cosine_sum_vec_cv
  (hc : forall t, Un_cv (fun n => Re (char_fn_vec (Q n) t)) (Re (char_fn_vec Q0 t))
                  * Un_cv (fun n => Im (char_fn_vec (Q n) t)) (Im (char_fn_vec Q0 t)))
  (l : list (R * ((Fin d -> R) * R)))
  : Un_cv (fun n => expectation (Q n) (cosine_sum_vec l))
      (expectation Q0 (cosine_sum_vec l)).
```

L19–L21. The theorem, the iff and Cramér–Wold:

```coq
(* in the section of L5–L12 *)
Theorem levy_continuity_vec `{HasTrChoice 0 nat}
  (hc : forall t, Un_cv (fun n => Re (char_fn_vec (Q n) t)) (Re (char_fn_vec Q0 t))
                  * Un_cv (fun n => Im (char_fn_vec (Q n) t)) (Im (char_fn_vec Q0 t)))
  : weak_conv_vec Q Q0.
Corollary levy_continuity_vec_iff `{HasTrChoice 0 nat}
  : weak_conv_vec Q Q0
    <-> (forall t, Un_cv (fun n => Re (char_fn_vec (Q n) t)) (Re (char_fn_vec Q0 t))
                   * Un_cv (fun n => Im (char_fn_vec (Q n) t)) (Im (char_fn_vec Q0 t))).
Corollary cramer_wold `{HasTrChoice 0 nat}
  (hw : forall t : Fin d -> R,
        weak_conv (fun n => law (Q n) (fun x => dot t x)) (law Q0 (fun x => dot t x)))
  : weak_conv_vec Q Q0.
Example dot_fin_0 (t x : Fin 0 -> R) : dot t x = 0 := idpath.
```

When typechecked, L19–L21 sat before L13–L18 in one section; a session
builds them after L18. L4 is proved; it is the row's second clause.
Test: in dimension `1`, L19 is `levy_continuity` up to the identification
`dot t x = t x`, which is a check on the statement's shape, not a proof.

**Already in Quince.**

- `Statistics/TruncationBound.v`: `truncation_bound`;
  `Probability/RandomVariable.v`: `law`, `isprobabilitymeasure_law`.
- `Statistics/CharFnTight.v`: `tight`, `tight_of_char_fn`;
  `Statistics/CharFnContinuity.v`: `tail_small`;
  `Statistics/CharacteristicFunction.v`: `char_fn_weak`;
  `Statistics/CharFnAffine.v`: `char_fn_scale`.
- `Probability/StoneWeierstrass.v`: `stone_weierstrass`;
  `Topology/CompactBox.v`: `compact_box`; `DeepLearning/ExpSpan.v`:
  `box_space`, `exp_span_dense` (the model for a box as a compact
  subtype); `Statistics/CharFnInterval.v`: `ucos`, `ucos_decreasing`,
  `ucos_value`, `approx_poly_cos` (the one-dimensional step 4);
  `Statistics/CharFnCompact.v`: `expectation_near_poly`,
  `char_fn_eq_compact`; `Analysis/CosineSum.v`: `cosine_sum`,
  `cos_mult_cos`.
- `Measure/VecGrid.v`: `measurable_vec_continuous`;
  `Measure/VecSigma.v`: `measurable_vec_coord`;
  `LinearAlgebra/DotProduct.v`: `dot`;
  `Probability/LebesgueExpectation.v`: `expectation_law`.

Quince lacks every statement of the row, any characteristic function on
`R^d`, and weak convergence on `R^d`. It also lacks the multivariate
Helly theorem and the multivariate inversion formula, which this route
does not need. `Measure/VecBoxUnique.measure_vec_unique` would give
uniqueness of laws on `R^d` from L19 if a later row wants it.

**Obstacles.**

- The topology on `Fin d -> R` is a local instance in each file
  (`BoxContinuous`, `VecGrid`, `CompactBox`, `SupContinuous`); the new
  files declare the same `open_metric sup_dist`, so that
  `measurable_vec_continuous` and `compact_box` apply by conversion.
- `stone_weierstrass` on a subtype of `Fin d -> R`: follow `ExpSpan`, and
  read its universe note at `exp_span_dense` first. The parent's Landed
  (b2) note says `stone_weierstrass` took the subtype of `R` with the
  compactness term inline; a separate lemma `IsCompact (⊤ : box -> HProp)`
  fails (`pitfalls.md`, Universes: diagnosis and sections).
- `%type` or `prod` in `{_ & _ * _}`: a `%type` around a term reaches
  into `- (M + 1)` and fails with "has type R while it is expected to
  have type Type", as in L15's first attempt (`pitfalls.md`, Notations).
- `HasTrChoice 0 nat` through `tight_of_char_fn`.

**Split.**

- (c4b1) L1–L12: definitions, the functional truncation bound, lines,
  the easy direction, tightness and the box. One session,
  `Statistics/CharFnVec.v`. Locators: Mathlib `IntegralCharFun.lean`
  line 153; Durrett p. 200.
- (c4b2) L13–L17: `cosine_sum_vec`, `IsCosPolyVec` and the box
  approximation. One session, an Analysis file for L13–L15 and
  `Statistics/CharFnVecApprox.v`. Locators: none beyond the parent's
  (b2) plan; Durrett p. 199 for the role of the box.
- (c4b3) L18–L21: convergence on cosine sums, the continuity theorem,
  the iff and Cramér–Wold. One session, `Statistics/LevyContinuityVec.v`.
  Locators: Mathlib `LevyConvergence.lean` lines 201 and 214; Durrett
  p. 200.

**Faults in the source.** None found. Durrett leaves the last step of
Theorem 3.10.3 to the reader ("We leave it to the reader to check that
Fₙ ⇒ F", p. 199); this route does not use that theorem.

**Checked against.** Mathlib at `56a00585`; Durrett, pp. 199–200 (page
text). The Quince declarations named were found by `git grep` at `ff165b0d`;
the statements typecheck at `2c4ebfcd`, with their proofs `Admitted` unless
a proof is shown, in a scratch file outside the repository.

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

## Sufficiency (b4b)

The work read for this hint and the next: Gentle, *Theory of Statistics*
(the author's PDF, © 2000–2025): printed page `p` is PDF page `p + 18`;
cited by printed page.

Burkholder (1961) was not available; what is said of it is from memory
and marked so.

Continues "Sufficiency (b)". This row does not need (b4): the route
below proves sufficiency of the permutation-invariant σ-algebra
directly from the definition `IsSufficientSigma`, without the
factorisation and without the Doob–Dynkin lemma. It is therefore not
blocked, although its map row says "over (b4)".

**Statements.**

- F1. Gentle, Corollary 3.1.1 (p. 222): "The order statistics of a
  random sample from a distribution dominated by a σ-finite measure are
  sufficient."
- F2. Gentle, the remark after it (p. 222): "Actually, the requirement
  that the distribution be dominated by a σ-finite measure is not
  necessary. The proof is a simple exercise in permutations."
- Gentle's justification of F1 (p. 222) cites the joint density of the
  order statistics, (1.141) (p. 64),
  `n! ∏_{i=1}^n f(x_(i)) I_{x_(1) ≤ ⋯ ≤ x_(n)}`, and Exercise 1.46
  (p. 150); see "Faults in the source".
- Sufficiency is Gentle's Definition 3.3 (p. 222), in Quince
  `DominatedSufficiency.IsSufficientSigma`: one function is a version
  of every member's `P_θ(B | G)`.

This hint states F1 and F2 for the σ-algebra `G_sym` of
permutation-invariant Borel sets of `Rⁿ`, then identifies `G_sym` with
the σ-algebra the order statistics generate (step 7). The general
theorem behind both:

- F3 (this hint's form). Let `I` be a finite, inhabited set of
  measurable maps `s_i : X → X` closed under composition
  (`s_i ∘ s_j = s_{r(i,j)}`, with `i ↦ r(i, j)` a bijection for each
  `j`), and let every member of the family satisfy
  `P_θ(s_i⁻¹ U) = P_θ(U)` for measurable `U`. Then the σ-algebra of
  measurable sets `U` with `s_i⁻¹ U = U` for all `i` is sufficient, and
  the common version of `P_θ(B | G)` is the orbit average
  `k_B(x) = (1/|I|) Σ_i 1_B(s_i x)`.

F1 for densities over Lebesgue measure on `R` is F3 with `X = Rⁿ` and
`I` the permutations of `Fin n`; F2 is F3 with the `n`-fold product of
any law.

**Route.**

1. `G_sym` (the invariant sets) is a σ-algebra: preimages commute with
   complements and countable unions.
2. The orbit average is invariant: `k_B(s_j x) = k_B(x)`, by
   reindexing the sum along `i ↦ r(i, j)`.
3. So `k_B` is `G_sym`-measurable: it is a finite sum of measurable
   functions, and its preimages are invariant by step 2.
4. `k_B` is a version of `P_θ(B | G_sym)` under every member: for
   invariant measurable `A`, `A ∩ s_i⁻¹ B = s_i⁻¹ (A ∩ B)`, so
   `∫ 1_B(s_i x) 1_A(x) dP_θ = P_θ(A ∩ B)` by the invariance of
   `P_θ`, and averaging over `i` gives `∫ k_B 1_A dP_θ = ∫ 1_B 1_A dP_θ`.
   `k_B` does not depend on `θ`, so this is sufficiency (F3).
5. F1 over Lebesgue measure: the product density `∏ p_θ(x_i)` is
   symmetric (`prod_fin_equiv`), and Lebesgue measure on `Rⁿ` is
   invariant under permutations (`lebesgue_vec_permute`), so each
   `p_θ^{⊗n} · λⁿ` is invariant on measurable sets, by the change of
   variables along the permutation and `MeasureAgree`.
6. F2: the `n`-fold product `Q^{⊗n}` of a probability measure `Q` on
   `R` is invariant under permutations, since both sides agree on boxes
   and boxes form a generating π-system (`Measure/VecBoxUnique`'s
   `is_vec_box`, with `Measure/SigmaFiniteUnique`). Quince has
   Lebesgue measure on `Rⁿ` (`lebesgue_vec`, built by recursion through
   `prod_measure` and `vec_snoc`), but no `n`-fold product of a general
   law on `Fin n → R`; building it the same way is the first piece of
   (x3).
7. Order statistics: any measurable `srt : Rⁿ → Rⁿ` with
   `srt x` a permutation of `x` and `srt (x ∘ e) = srt x` generates
   exactly `G_sym`. A set `srt⁻¹ V` is invariant; conversely an
   invariant measurable `U` equals `srt⁻¹ U`, because `srt x` is a
   permutation of `x`. Such a map exists (the sort): its `k`-th
   coordinate is `x_(k) = max_{|S| = n−k+1} min_{i ∈ S} x_i`, a finite
   max–min of coordinates, hence continuous and Borel.

**Lemmas in build order.**

L1–L7 (F3, steps 1–4):

```coq
(* over `{Univalence} `{ExcludedMiddle} {X Th : Type} `{Measurable X} `{!IsSigmaAlgebra X}
   {I : Type} `{Finite I} (s : I -> X -> X) `{ms : forall i, IsMeasurableMap (s i)}
   (r : I -> I -> I) (hr : forall j, IsEquiv (fun i => r i j))
   (hs : forall i j x, s i (s j x) = s (r i j) x)
   (mu : Th -> (X -> HProp) -> ennreal) `{forall th, IsMeasure (mu th)}
   (hfin : forall th U, mu th U <> infty)
   (hinv : forall th i U, is_measurable U -> mu th (preimage (s i) U) = mu th U) *)
(* L1, proposed *)
Definition invariant_sigma (U : X -> HProp) : Type
  := (is_measurable U * (forall i, preimage (s i) U = U))%type.
(* L2 *)
Lemma issigmaalgebra_invariant : @IsSigmaAlgebra X invariant_sigma.
(* L3, proposed *)
Definition orbit_average (B : X -> HProp) (x : X) : R
  := fsum (fun i => rind B (s i x)) / INR (fcard I).
(* L4 *)
Lemma orbit_average_invariant (B : X -> HProp) (j : I) (x : X)
  : orbit_average B (s j x) = orbit_average B x.
(* L5 *)
Lemma measurable_orbit_average (B : X -> HProp) (mB : is_measurable B)
  : @IsMeasurableMap X R invariant_sigma _ (orbit_average B).
(* L6 *)
Theorem cond_exp_orbit_average (inh : I) (th : Th) (B : X -> HProp) (mB : is_measurable B)
  : IsCondExpOf (mu th) invariant_sigma (rind B) (orbit_average B).
(* L7: F3 *)
Theorem sufficient_invariant (inh : I) : IsSufficientSigma invariant_sigma mu.

(* test, with its proof: a one-element family averages to the indicator *)
Example orbit_average_unit `{Univalence} `{ExcludedMiddle} {X : Type} (B : X -> HProp) (x : X)
  : orbit_average (I := Unit) (fun _ y => y) B x = rind B x / INR 1.
Proof. unfold orbit_average. rewrite (fsum_contr (fun _ : Unit => rind B x)). reflexivity. Qed.
```

L8–L12 (F1 over Lebesgue measure, step 5): the permutations of
`Fin n` act by `x ↦ x ∘ e`, composition reverses order
(`r e e' = e' ∘ e`), and the identity makes the family inhabited.

```coq
(* over `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} *)
(* L8, proposed *)
Definition vec_permute {n : nat} (e : Fin n <~> Fin n) (x : Fin n -> R) : Fin n -> R
  := fun i => x (e i).
(* L9, with its proof *)
Lemma vec_permute_compose {n : nat} (e e' : Fin n <~> Fin n) (x : Fin n -> R)
  : vec_permute e (vec_permute e' x) = vec_permute (e' oE e) x.
Proof. reflexivity. Qed.
(* L10 *)
Lemma vec_density_permute (p : R -> R) (n : nat) (e : Fin n <~> Fin n) (x : Fin n -> R)
  : vec_density (fun _ => p) n (vec_permute e x) = vec_density (fun _ => p) n x.
(* L11 *)
Lemma sample_law_permute (p : R -> R) `{!IsMeasurableMap p} (p0 : forall t, 0 ≤ p t)
  (n : nat) (e : Fin n <~> Fin n) (U : (Fin n -> R) -> HProp) (mU : is_measurable U)
  : with_density (lebesgue_vec n) (vec_density (fun _ => p) n) (preimage (vec_permute e) U)
    = with_density (lebesgue_vec n) (vec_density (fun _ => p) n) U.
(* L12: F1 over Lebesgue measure, for the invariant σ-algebra *)
Theorem sufficient_symmetric {Th : Type} (p : Th -> R -> R)
  `{forall th, IsMeasurableMap (p th)} (p0 : forall th t, 0 ≤ p th t) (n : nat)
  (hfin : forall th U, with_density (lebesgue_vec n) (vec_density (fun _ => p th) n) U <> infty)
  : IsSufficientSigma (invariant_sigma (I := Fin n <~> Fin n) vec_permute)
      (fun th => with_density (lebesgue_vec n) (vec_density (fun _ => p th) n)).
```

L13–L15 (step 7). `sigma_of_map S` is the σ-algebra a map generates,
proposed in this file's (b4c) hint as `sigma_of_map`; build it here if
(b4c) (x2) has not landed.

```coq
(* over `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} (n : nat) *)
(* L13, proposed *)
Definition IsSortMap (srt : (Fin n -> R) -> (Fin n -> R)) : Type
  := ((forall x, merely {e : Fin n <~> Fin n & srt x = vec_permute e x})
      * (forall (e : Fin n <~> Fin n) x, srt (vec_permute e x) = srt x))%type.
(* L14 *)
Theorem sigma_of_sort_invariant (srt : (Fin n -> R) -> (Fin n -> R)) `{!IsMeasurableMap srt}
  (hs : IsSortMap srt) (U : (Fin n -> R) -> HProp)
  : sigma_of_map srt U <-> invariant_sigma (I := Fin n <~> Fin n) vec_permute U.
(* L15 *)
Lemma sort_map_exists : merely {srt : (Fin n -> R) -> (Fin n -> R)
                                & (IsMeasurableMap srt * IsSortMap srt)%type}.
```

L16 (F2, step 6), not typechecked because the measure it needs is
absent: for a probability measure `Q` on `R` and its proposed `n`-fold
product `Q^{⊗n}` on `Fin n → R` (`vec_prod_measure Q n`, built as
`lebesgue_vec` is), `Q^{⊗n}(x ∘ e ∈ U) = Q^{⊗n}(U)` for measurable `U`;
then `sufficient_invariant` gives F2 for any family `{Q_θ^{⊗n}}`.

**Already in Quince.**

- `Statistics/RaoBlackwell`: `IsCondExpOf` (a version: `G`-measurable,
  integrable, the set integrals over `G`); `IsSufficientFor`.
- `Statistics/DominatedSufficiency`: `IsSufficientSigma` (the goal's
  shape), `sufficient_sigma_full` (the full σ-algebra is sufficient).
- `Combinatorics/FiniteSum.fsum`, `FiniteSumTypes.fsum_contr`;
  `LinearAlgebra/PermSum.prod_fin_equiv` (a product over `Fin n`
  reindexed by a permutation), for L10.
- `Measure/LebesgueVecInvariant.lebesgue_vec_permute` (Lebesgue measure
  on `Rⁿ` is invariant under `x ↦ x ∘ e` on measurable sets), for L11,
  with `Measure/ChangeOfVariables.integral_pushforward` and
  `Measure/MeasureAgree.lintegral_agree`.
- `Statistics/ProductDensity.vec_density`; `Measure/LebesgueVec`
  (`lebesgue_vec`), `Measure/VecSigma` (`measurable_vec`),
  `Measure/VecBoxUnique` (boxes, a generating π-system) for L16.
- `Measure/IndicatorReal` (`rind`, `measurable_rind`).

Quince lacks: the invariant σ-algebra, a σ-algebra generated by a map,
a sort map, and an `n`-fold product of a general law on `Fin n → R`.

**Obstacles.**

- `fsum` needs `Finite I`. For `Fin n <~> Fin n` instance search finds
  `Combinatorics/FiniteClosure.finite_aut`, which needs `Funext`
  (typechecked; `Univalence` supplies it). If it is not
  found, see `pitfalls.md`, "Instance search: missing or wrong
  instances".
- The `merely` in L13: a permutation sorting `x` is found by comparing
  coordinates, which needs decidable order; under `ExcludedMiddle` it
  exists merely, which is enough for L14 (its goal is a proposition).
- L15's max–min formula needs no case split once `Rmax` and `Rmin`
  are used; its measurability goes coordinate by coordinate, each
  coordinate a finite max–min of measurable coordinates. The
  σ-algebra on `Fin n → R` is resized and read at two universe
  instances (`Measure/VecSigma.measurable_vec_change` moves between
  them), so read `pitfalls.md`, "Universes: measures and σ-algebras",
  before L15 and L16.
- L7's `inh : I` keeps the average a division by a positive count; for
  the permutations take `equiv_idmap`.

**Split.**

- (b4b x1) L1–L7, F3. One file, `Statistics/InvariantSufficiency`.
  Locators: Gentle p. 222 (Definition 3.3; the remark F2).
- (b4b x2) L8–L12, F1 over Lebesgue measure. One file,
  `Statistics/OrderSufficiency`. Locators: Gentle Corollary 3.1.1,
  p. 222; (1.141), p. 64.
- (b4b x3) L16, F2: the `n`-fold product of a law on `Fin n → R`, its
  boxes and its permutation invariance, then `sufficient_invariant`.
  Two or three files (`Probability/VecProduct`). Locator: Gentle p. 222
  (the remark).
- (b4b x4) L13–L15, the order statistics generate the invariant
  σ-algebra; after (b4c) (x2) or with `sigma_of_map` built here.
  Locator: Gentle p. 222.

**Faults in the source.**

- Gentle p. 222 and Exercise 1.46 (p. 150) say the joint PDF of the
  order statistics, (1.141), "is equal to" (Exercise 1.46) or "is the
  same as" (p. 222) the joint PDF of the unordered variables,
  `∏ f(xᵢ)`. They are different functions: (1.141) carries the factor
  `n!` and the indicator of `x_(1) ≤ ⋯ ≤ x_(n)`; at `n = 2` it is
  `2 f(y₁) f(y₂) 1{y₁ ≤ y₂}` against `f(x₁) f(x₂)` (checked by hand).
  What the corollary needs is that `∏ f(xᵢ) = ∏ f(x_(i))`, so the
  joint density is a function of the order statistics, with `h = 1` in
  the factorisation (3.23). The route above does not use either form.

**Checked against.** Gentle, pp. 64, 150, 222 (rendered pages). The Quince
declarations named were found by `git grep` at `ff165b0d`; the statements
typecheck at `2c4ebfcd`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## Sufficiency (b4c)

Continues "Sufficiency (b)". The row is not blocked: the route uses
(b2) and (b3b), which are present, and not (b4).

**Statements.**

- F1. Gentle, p. 222 (in the discussion after Definition 3.3): "a
  function of a sufficient statistic may not be sufficient, but if a
  sufficient statistic can be defined as a measurable function of
  another statistic, then that other statistic is necessarily
  sufficient (exercise)."
- What the source asks: Gentle states F1 with no hypothesis beyond
  Definition 3.3's setting (a sample `X` from `P ∈ 𝒫`); he names no
  dominating measure there. Domination appears only in Theorem 3.1 on
  the same page, "Let 𝒫 be a family of distributions dominated by a
  σ-finite measure ν". The row's "(a dominated family)" is therefore
  this hint's hypothesis, not Gentle's, and it is needed: from memory,
  Burkholder (1961, *Ann. Math. Statist.*, "Sufficiency in the
  undominated case") gives an undominated family and σ-algebras
  `G ⊆ G'` with `G` sufficient and `G'` not, and taking `S` the
  identity into `(X, G')` and `T` the identity into `(X, G)` turns it
  into a counterexample to F1 for statistics. That paper was not read;
  a session should state F1 with domination and cite Gentle's
  Theorem 3.1 for the hypothesis.

This hint's forms:

- F2 (σ-algebras). Let `𝒫 = {P_θ}` be finite measures dominated by a
  σ-finite `ν`, and `G ⊆ G'` sub-σ-algebras of the measurable sets. If
  `G` is sufficient, so is `G'`.
- F3 (statistics, Gentle's F1 under domination). If `T = g ∘ S` with
  `g` measurable and `σ(T)` sufficient, then `σ(S)` is sufficient,
  since `σ(T) ⊆ σ(S)`.

**Route.**

1. If the family is empty, any `k` is a common version; otherwise
   (`ExcludedMiddle` on `merely Th`) the Halmos–Savage lemma
   (`halmos_savage`) gives members `θᵢ` with the family's null sets,
   and `DominatedFactor.hs_measure` is a finite `λ` dominating the
   family.
2. For measurable `B`, take a version `k` of `E_λ(1_B | G')`
   (`CondExpL1Exists.cond_exp_l1_exists`, `λ` finite), clamped to
   `[0, 1]` if convenient (`cond_exp_clamp`). It does not depend on `θ`.
3. For each `θ`, `density_of_sufficient_hs` gives, merely, a
   `G`-measurable `f_θ ≥ 0` with `P_θ = f_θ · λ` on measurable sets.
   `f_θ` is `G'`-measurable because `G ⊆ G'`, and integrable under `λ`
   because `P_θ` is finite (L2); so is `1_B f_θ`.
4. `DensityVersion.cond_exp_of_density` (with `ν := λ`, `G := G'`,
   `g := f_θ`) makes `k` a version under `f_θ · λ`, and
   `DensityVersion.cond_exp_of_agree` carries it to `P_θ`, which agrees
   with `f_θ · λ` on measurable sets.
5. `IsCondExpOf` is a proposition (L1), so the merely given `f_θ` of
   step 3 is eliminated inside each `θ`; no choice over `Th` is needed.
6. F3: `σ(g ∘ S) ⊆ σ(S)` (L6), then F2 (L7).

**Lemmas in build order.**

```coq
(* over `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X Th : Type} `{Measurable X}
   `{!IsSigmaAlgebra X} (mu : Th -> (X -> HProp) -> ennreal) `{forall th, IsMeasure (mu th)}
   (hfin : forall th U, mu th U <> infty)
   (G G' : (X -> HProp) -> Type) (sG : @IsSigmaAlgebra X G) (sG' : @IsSigmaAlgebra X G')
   (hGG' : forall U, G U -> G' U) (sub' : forall U, G' U -> is_measurable U) *)
(* L1: being a version is a proposition; no such instance exists at 2c4ebfcd *)
Lemma ishprop_iscondexpof (m : (X -> HProp) -> ennreal) `{!IsMeasure m} (T0 k : X -> R)
  : IsHProp (IsCondExpOf m G' T0 k).
(* L2: a density of a finite measure is integrable *)
Lemma integrable_density_of_agree (nu : (X -> HProp) -> ennreal) `{!IsMeasure nu}
  (th : Th) (f : X -> R) `{!IsMeasurableMap f} (f0 : forall x, 0 ≤ f x)
  (e : mu th ⊤ = with_density nu f ⊤)
  : IsIntegrable nu f.
(* L3: F2 *)
Theorem sufficient_sigma_mono `{IsHSet Th} (nu : (X -> HProp) -> ennreal) `{!IsMeasure nu}
  (em : Exhaustion nu) (dom : forall th, abs_cont (mu th) nu)
  (suff : IsSufficientSigma G mu)
  : IsSufficientSigma G' mu.

(* L4, proposed: the σ-algebra a map generates, and that it is one *)
Definition sigma_of_map {X Y : Type} `{Measurable Y} (S : X -> Y) (U : X -> HProp) : Type
  := merely {V : Y -> HProp & (is_measurable V * (U = preimage S V))%type}.
Lemma issigmaalgebra_sigma_of_map `{Univalence} `{HasTrChoice 0 nat} {X Y : Type}
  `{IsSigmaAlgebra Y} (S : X -> Y)
  : @IsSigmaAlgebra X (sigma_of_map S).
(* L5, with its proof *)
Lemma sigma_of_map_measurable {X Y : Type} `{IsSigmaAlgebra X} `{Measurable Y} (S : X -> Y)
  `{!IsMeasurableMap S} (U : X -> HProp)
  : sigma_of_map S U -> is_measurable U.
Proof.
  refine (Trunc_rec _). intros [V [mV e]].
  exact (transport is_measurable e^ (IsMeasurableMap0 V mV)).
Qed.
(* L6, with its proof *)
Lemma sigma_of_map_compose {X Y Z : Type} `{Measurable Y} `{Measurable Z} (S : X -> Y)
  (g : Y -> Z) `{!IsMeasurableMap g} (U : X -> HProp)
  : sigma_of_map (fun x => g (S x)) U -> sigma_of_map S U.
Proof.
  intro h. strip_truncations. destruct h as [V [mV e]].
  exact (tr (preimage g V; (IsMeasurableMap0 V mV, e))).
Qed.
(* L7: F3, Gentle's exercise with domination *)
Theorem sufficient_of_function `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}
  {X Y Z Th : Type} `{Measurable X} `{!IsSigmaAlgebra X} `{Measurable Y} `{!IsSigmaAlgebra Y}
  `{Measurable Z} `{!IsSigmaAlgebra Z} `{IsHSet Th}
  (mu : Th -> (X -> HProp) -> ennreal) `{forall th, IsMeasure (mu th)}
  (hfin : forall th U, mu th U <> infty)
  (nu : (X -> HProp) -> ennreal) `{!IsMeasure nu} (em : Exhaustion nu)
  (dom : forall th, abs_cont (mu th) nu)
  (S : X -> Y) `{!IsMeasurableMap S} (g : Y -> Z) `{!IsMeasurableMap g}
  (suff : IsSufficientSigma (sigma_of_map (fun x => g (S x))) mu)
  : IsSufficientSigma (sigma_of_map S) mu.
```

L5 and L6 were proved when typechecked. L3's `IsHSet Th` is
`halmos_savage`'s hypothesis. L1 follows from
`Measure/MeasurableMap.ishprop_ismeasurablemap`,
`Measure/Integrable.ishprop_isintegrable` and `R` being a set.

**Already in Quince.**

- `Statistics/HalmosSavage.halmos_savage` (members `θᵢ` with the
  family's null sets; takes `IsHSet Th`, `Exhaustion ν` and
  `merely Th`).
- `Statistics/DominatedFactor`: `hs_measure` (the finite measure
  `λ = Σ cᵢ P_θᵢ`), `hs_measure_finite`, `density_of_sufficient_hs`
  (a sufficient `G` gives each member, merely, a `G`-measurable density
  with respect to `λ`), `cond_exp_clamp`; `factor_of_sufficient` is the
  same machinery with `ν`.
- `Statistics/DensityVersion.cond_exp_of_density` (a version under `ν`
  is a version under `g · ν` for `G`-measurable `g ≥ 0` with `T₀ g`
  integrable) and `cond_exp_of_agree` (measures equal on the measurable
  sets have the same versions).
- `Measure/CondExpL1Exists.cond_exp_l1_exists` (a version of
  `E_μ(f | G)` exists, merely, for finite `μ`).
- `Measure/WithDensity.with_density` is `lintegral ν (of_real (f · 1_U))`,
  so L2 unfolds it at `U = ⊤`, with `f ≥ 0`.
- `Measure/MeasurableMap.ishprop_ismeasurablemap`,
  `Measure/Integrable.ishprop_isintegrable`, for L1.
- `Statistics/DominatedSufficiency.IsSufficientSigma`;
  `sufficient_of_density` is the same proof with a single family of
  densities given as data, which step 3 does not have.

Quince lacks a σ-algebra generated by a map (L4); (b4) needs one too.

**Obstacles.**

- Step 3 gives each density merely, per `θ`; collecting them into
  `g : Th → X → R` for `sufficient_of_density` would need choice over
  `Th`. Step 5 avoids it.
- `ExcludedMiddle` decides whether the family is inhabited (step 1).
- `sigma_of_map` uses an equality of predicates `U = preimage S V`,
  which needs `Univalence` (as `Subsets` does), and countable unions
  in L4 need `HasTrChoice 0 nat` to choose the `Vₙ`.

**Split.**

- (b4c x1) L1–L3, F2. One file, `Statistics/SufficientMono`. Locators:
  Gentle p. 222 (the exercise; Theorem 3.1 for the domination).
- (b4c x2) L4–L7, F3. One file, `Measure/SigmaOfMap` for L4–L6 and
  L7 in `Statistics/SufficientMono`. Locator: Gentle p. 222.

**Checked against.** Gentle, p. 222 (rendered pages). Not read: Burkholder
(1961), counterexample. The Quince declarations named were found by `git
grep` at `ff165b0d`; the statements typecheck at `2c4ebfcd`, with their
proofs `Admitted` unless a proof is shown, in a scratch file outside the
repository.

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

## Maximum likelihood (a4)

The work read: Wellner, Statistics 581, "Revision of Section 4.4:
Consistency of Maximum Likelihood Estimates" (handout dated 11/30/2001,
6 pages); printed page = PDF page.

Continues "Maximum likelihood (a)", which already follows this
handout's Theorems 2 and 3 for the log-likelihood ratio. Wellner's
handout proves Theorems 1 and 2 and Lemma 1 completely (pp. 2–4), so
this row gets the short treatment: a session follows the handout. The
row is not blocked.

**Statements.** Wellner, Statistics 581 handout (11/30/2001), setting
A–B (p. 1): `X, X₁, …, Xₙ` i.i.d. `P` on `(𝒳, 𝒜)`, `f(·, θ)` measurable
and in `L¹(P)`, `g(θ) = P f(·, θ)`, `ℙₙ f = (1/n) Σ f(Xᵢ)`.

- F1. Theorem 1 (Le Cam; p. 2): (a) `Θ` compact, (b) `f(x, ·)`
  continuous for all `x`, (c) `|f(x, θ)| ≤ F(x)` with `E F(X) < ∞`; then
  `sup_θ |ℙₙ f(·, θ) − P f(·, θ)| → 0` almost surely.
- F2. Theorem 2 (p. 2): (a) as above, (b) `f(x, ·)` upper
  semicontinuous, (c) `f(x, θ) ≤ F(x)` with `E F(X) < ∞`, (d) for all
  `θ` and small `ρ > 0`, `sup_{|θ' − θ| < ρ} f(x, θ')` measurable; then
  `limsup_n sup_θ ℙₙ f(·, θ) ≤ sup_θ g(θ)` almost surely.
- F3. Lemma 1 (p. 4): under F2's conditions `g` is upper
  semicontinuous.

**Proofs.** Theorem 2, pp. 2–3 (monotone convergence for the ball
suprema `ψ(x, θ, ρ)`, a finite subcover, the strong law on each ball);
Theorem 1, pp. 3–4 (condition (d) from a countable dense subset, `g`
continuous by dominated convergence, Theorem 2 for `f − g` and
`g − f`); Lemma 1, p. 4 (Fatou).

**Gaps a session must fill.**

1. Suprema as data. As in `WaldLocal`, condition (d) is a hypothesis
   giving measurable `ψ θ n` that are least upper bounds over the ball
   of radius `1/(n+1)` (`IsBallSup` below; `WaldLocal.IsLocalSup` is
   its instance at `llr`, by `idpath`). Wellner's condition for all
   sufficiently small `ρ > 0` becomes one for every `ρ = 1/(n+1)`.
2. `sup_θ g(θ)` need not be computed: F2 is stated for any upper bound
   `G` of `g`, which is equivalent.
3. The finite subcover is indexed by a Σ-type of pairs `(θ, n)` whose
   ball supremum has mean below `g(θ) + ε`, as `WaldConsistency`'s
   `WaldBall` is, so no choice over `Θ` is made.
4. Lemma 1 by the ball suprema instead of Fatou: `g(θ') ≤ P ψ(·, θ, ρ)`
   for `θ'` in the ball, and `P ψ(·, θ, 1/(n+1)) → g(θ)`; this uses
   (d), which Lemma 1 assumes, and gives the ε–δ form directly.
5. Theorem 1's countable dense subset of a ball: `Θ` is a compact
   metric space, so it has finite `1/(m+1)`-nets, chosen for all `m` by
   `HasTrChoice 0 nat`; the net points in the open ball are dense in
   it. With continuity this gives the measurable ball suprema of `f`
   and `−f` (L11).
6. The sample is `WaldSample`'s: maps `Y k : Ω → X`, pairwise
   independent (`PairwiseIndependentObs`), identically distributed; the
   strong law for one function (L4) is `WaldSample.sample_average_cv`
   without its density `q`: `etemadi` applied to `h ∘ Y k`.

**Typechecked statements:**

```coq
(* L1, proposed *)
Definition IsBallSup {X Th : Type} (dTh : Th -> Th -> R) (f : Th -> X -> R) (th : Th) (rho : R)
  (s : X -> R) : Type
  := prod (forall x th', dTh th th' < rho -> f th' x ≤ s x)
          (forall x b, (forall th', dTh th th' < rho -> f th' x ≤ b) -> s x ≤ b).
(* test, with its proof *)
Example islocalsup_ballsup `{Univalence} `{ExcludedMiddle} {X Th : Type} (dTh : Th -> Th -> R)
  (p : Th -> X -> R) (th0 th : Th) (rho : R) (s : X -> R)
  : IsLocalSup dTh p th0 th rho s = IsBallSup dTh (llr p th0) th rho s
  := idpath.

(* over `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
   {Om : Type} `{Measurable Om} `{!IsSigmaAlgebra Om}
   (P : (Om -> HProp) -> R) `{!IsProbabilityMeasure P}
   (Y : nat -> Om -> X) `{hY : forall k, IsMeasurableMap (Y k)}
   (hind : PairwiseIndependentObs P Y)
   (hident : forall k, pushforward (Y k) P = pushforward (Y O) P)
   {Th : Type} (dTh : Th -> Th -> R) `{!IsMetric dTh}
   (f : Th -> X -> R) `{hf : forall th, IsMeasurableMap (f th)}
   `{hint : forall th, IsIntegrable (pmeasure P) (fun w => f th (Y O w))}
   (F : X -> R) `{!IsMeasurableMap F} `{!IsIntegrable (pmeasure P) (fun w => F (Y O w))} *)
(* L2, L3, proposed: Wellner's ℙₙ h (over n + 1 observations) and P h *)
Definition sample_mean (h : X -> R) (n : nat) (w : Om) : R
  := sum_range (fun k => h (Y k w)) (S n) * / INR (S n).
Definition pop_mean (h : X -> R) : R := expectation P (fun w => h (Y O w)).
Example sample_mean_single (h : X -> R) (w : Om)
  : sample_mean h 0 w = (0 + h (Y O w)) * / INR 1
  := idpath.
(* L4 *)
Lemma sample_mean_cv (h : X -> R) `{!IsMeasurableMap h}
  `{!IsIntegrable (pmeasure P) (fun w => h (Y O w))}
  : ae (pmeasure P) (fun w => Un_cv (fun n => sample_mean h n w) (pop_mean h)).

(* further over (b), (c), (d) of Theorem 2:
   (husc : forall th x eps, 0 < eps -> merely {delta : R & prod (0 < delta)
              (forall th', dTh th th' < delta -> f th' x < f th x + eps)})
   (hF : forall th x, f th x ≤ F x)
   (psi : Th -> nat -> X -> R)
   (hsup : forall th n, IsBallSup dTh f th (/ INR (S n)) (psi th n))
   `{hpsi : forall th n, IsMeasurableMap (psi th n)} *)
(* L5 *)
Lemma ball_sup_cv (th : Th) (x : X) : Un_cv (fun n => psi th n x) (f th x).
(* L6 *)
Lemma ball_sup_integrable (th : Th) (n : nat)
  : IsIntegrable (pmeasure P) (fun w => psi th n (Y O w)).
(* L7 *)
Lemma ball_sup_mean_cv (th : Th) : Un_cv (fun n => pop_mean (psi th n)) (pop_mean (f th)).
(* L8: F3, Lemma 1 *)
Theorem pop_mean_usc (th : Th) (eps : R) (he : 0 < eps)
  : merely {delta : R & prod (0 < delta)
      (forall th', dTh th th' < delta -> pop_mean (f th') < pop_mean (f th) + eps)}.
(* L9: F2 at one ε *)
Theorem lecam_upper (cTh : @IsCompact Th (open_metric dTh) ⊤) (G : R)
  (hG : forall th, pop_mean (f th) ≤ G) (eps : R) (he : 0 < eps)
  : merely (ae (pmeasure P) (fun w => merely {M : nat & forall n, (M <= n)%nat
               -> forall th, sample_mean (f th) n w ≤ G + eps})).
(* L10: F2 *)
Theorem lecam_upper_ae `{HasTrChoice 0 nat} (cTh : @IsCompact Th (open_metric dTh) ⊤) (G : R)
  (hG : forall th, pop_mean (f th) ≤ G)
  : merely (ae (pmeasure P) (fun w => forall eps, 0 < eps
       -> merely {M : nat & forall n, (M <= n)%nat
            -> forall th, sample_mean (f th) n w ≤ G + eps})).

(* back in the outer context *)
(* L11: Theorem 1's condition (d) from continuity *)
Lemma ball_sup_of_continuous `{HasTrChoice 0 nat} (cTh : @IsCompact Th (open_metric dTh) ⊤)
  (hcont : forall th x eps, 0 < eps -> merely {delta : R & prod (0 < delta)
             (forall th', dTh th th' < delta -> Rabs (f th' x - f th x) < eps)})
  (hF : forall th x, Rabs (f th x) ≤ F x) (th : Th) (rho : R) (hr : 0 < rho)
  : merely {s : X -> R & prod (IsMeasurableMap s) (IsBallSup dTh f th rho s)}.
(* L12 *)
Lemma pop_mean_continuous
  (hcont : forall th x eps, 0 < eps -> merely {delta : R & prod (0 < delta)
             (forall th', dTh th th' < delta -> Rabs (f th' x - f th x) < eps)})
  (hF : forall th x, Rabs (f th x) ≤ F x) (th : Th) (eps : R) (he : 0 < eps)
  : merely {delta : R & prod (0 < delta)
      (forall th', dTh th th' < delta -> Rabs (pop_mean (f th') - pop_mean (f th)) < eps)}.
(* L13: F1, Theorem 1 *)
Theorem lecam_uniform `{HasTrChoice 0 nat} (cTh : @IsCompact Th (open_metric dTh) ⊤)
  (hcont : forall th x eps, 0 < eps -> merely {delta : R & prod (0 < delta)
             (forall th', dTh th th' < delta -> Rabs (f th' x - f th x) < eps)})
  (hF : forall th x, Rabs (f th x) ≤ F x)
  : merely (ae (pmeasure P) (fun w => forall eps, 0 < eps
       -> merely {M : nat & forall n, (M <= n)%nat
            -> forall th, Rabs (sample_mean (f th) n w - pop_mean (f th)) ≤ eps})).
```

Departures, stated next to the statements: `ℙₙ` averages the `n + 1`
observations `Y 0, …, Y n`; F2 has an upper bound `G` in place of
`sup g`; (d) holds at every radius `1/(n+1)`; the conclusions are
`merely` because the finite subcover is given merely, as in
`WaldConsistency.wald_separation`.

**Already in Quince.** `Statistics/WaldSample` (`PairwiseIndependentObs`,
`sample_average_cv`, `ae_eventually_list`), `Statistics/WaldLocal`
(`IsLocalSup`, `local_sup_cv`, the model for L5), `Statistics/WaldConsistency`
(`WaldBall`, `wald_cover`, `wald_separation`: L9's proof for `llr`),
`Probability/Etemadi.etemadi`, `Topology/Compact.IsCompact`,
`Topology/Metric.open_metric`, `Measure/DominatedConvergence.dominated_convergence`
(L7, L12). A session may restate `WaldConsistency`'s separation step
through L9 and record it in the file header; it should not reprove it.

**Faults in the source.** Two misprints, checked on the rendered pages:
p. 2 reads "conditions on f and P under which (2) holds", where the
display is labelled (0.2); and Theorem 2 (b) reads "upper 1 in θ" in
both the text and the rendered glyphs, where Theorem 3 (b) (p. 5) and
the proof (p. 2, "by (b)") need upper semicontinuity. The second is
already noted in "Maximum likelihood (a)".

**Split.**

- (a4 x1) L1–L10, F2 and F3. One file, `Statistics/LeCamUpper`.
  Locators: Wellner Theorem 2 (p. 2) and its proof (pp. 2–3), Lemma 1
  (p. 4).
- (a4 x2) L11–L13, F1. One file, `Statistics/LeCamUniform`. Locators:
  Wellner Theorem 1 (p. 2) and its proof (pp. 3–4).

**Checked against.** Wellner, pp. 1–5 (page text), pp. 2, 4 (rendered
pages). The Quince declarations named were found by `git grep` at
`ff165b0d`; the statements typecheck at `2c4ebfcd`, with their proofs
`Admitted` unless a proof is shown, in a scratch file outside the
repository.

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

## The normal family (c3)

This section and the next six, to (d4e), are seven absent rows of the
normal family. They continue the section "The normal family" of
`docs/hints/22-statistics.md`, whose "Landed" paragraphs hold the
routes of (a1)–(d4c); they build on the files those paragraphs name
and do not repeat them.

Works read for the seven:

- Gentle, *Theory of Statistics*, the author's PDF (© 2000–2025, 925 PDF
  pages). Printed page = PDF page − 18 throughout the pages used here
  (p. 57 is PDF 75, p. 186 is PDF 204, p. 431 is PDF 449, p. 841 is
  PDF 859, p. 865 is PDF 883).
- Durrett, *Probability: Theory and Examples*, 5th edition, version of
  January 11, 2019. Printed page = PDF page − 8 (p. 47 is PDF 55,
  p. 51 is PDF 59).

Every formula below that is attributed to a source was read on the
rendered page. The densities of Tables 1.1, A.1, A.3 and A.5 that these
rows use were checked by numerical integration (mpmath, 25 digits), and
the Kronecker identities of (d2b4) in floating point.

Order of work, by prerequisites: (d3b3), (d3d2c),
(d4a3a) and (d2b1b) need only present declarations; (c3)'s discrete
part likewise; (c3)'s continuous part needs Durrett's Theorem 2.1.16,
which is also section 6's absent row Independence (e); (d2b4) needs new
linear algebra; (d4e) is partly blocked and partly a far target.

**Statements.** Gentle, Table 1.1, p. 59: for independent `Xᵢ`,
`i = 1, …, k`, the sum `Σ Xᵢ` has the law in the right column:

- F1. `Poisson(θᵢ)` → `Poisson(Σ θᵢ)`.
- F2. `Bernoulli(π)` → `binomial(k, π)`; `binomial(nᵢ, π)` → `binomial(Σ nᵢ, π)`.
- F3. `geometric(π)` → `negative binomial(k, π)`; `negative binomial(nᵢ, π)`
  → `negative binomial(Σ nᵢ, π)`.
- F4. `exponential(β)` → `gamma(k, β)`; `gamma(αᵢ, β)` → `gamma(Σ αᵢ, β)`.
- F5. The text below the table, p. 59: independent `χ²_{ν₁}, …, χ²_{ν_k}`
  sum to `χ²_{Σ νᵢ}`.
- F6. p. 59: independent `Xᵢ ~ inverse Gaussian(μ₀αᵢ, λ₀αᵢ²)` sum to
  `inverse Gaussian(μ₀ Σ αᵢ, λ₀ (Σ αᵢ)²)`.

The masses and densities, read on the rendered pages: Table A.1, p. 838:
geometric `π(1 − π)ʸ`, `y = 0, 1, 2, …`; negative binomial
`C(y + n − 1, n − 1) πⁿ (1 − π)ʸ`, `n = 1, 2, …`; binomial
`C(n, y) πʸ (1 − π)ⁿ⁻ʸ`. Table A.1, p. 839: Poisson `θʸ e^{−θ}/y!`.
Table A.6, p. 844: gamma `y^{α−1} e^{−y/β} / (Γ(α) β^α)` on `y > 0`,
exponential `θ⁻¹ e^{−y/θ}`; Gentle's `β` and `θ` are scales. Table A.5,
p. 842: inverse Gaussian `√(λ/(2πy³)) e^{−λ(y−μ)²/(2μ²y)}` on `y > 0`.
Gentle's Example 1.14, p. 58, proves F1 for two variables by the
convolution of mass functions; his (1.127), p. 58, is the convolution
of densities. Durrett, Theorem 2.1.16, p. 50: for independent `X` with
density `f` and `Y` with distribution function `G`, `X + Y` has the
density `h(x) = ∫ f(x − y) dG(y)`; when `Y` has density `g`, this is
`h(x) = ∫ f(x − y) g(y) dy`, the case used here. Durrett, Theorem 2.1.18 with Example
2.1.17, p. 51: for independent `gamma(α, λ)` and `gamma(β, λ)` in rate
`λ`, the sum is `gamma(α + β, λ)`, and a sum of `n` independent
`exponential(λ)` is `gamma(n, λ)`.

Departures. Quince's `gamma_dens a b` has rate `b`; Table 1.1 keeps the
scale `β` fixed across summands, so its gamma rows read the same in rate
`b = 1/β`. The negative binomial mass is written `C(y + n − 1, y)`, equal
to Gentle's `C(y + n − 1, n − 1)` for `n ≥ 1` and the point mass at `0`
for `n = 0`. A discrete variable is a map `N : Ω → nat` whose events
`{N = j}` are measurable; "`N` has mass `p`" is `P{N = j} = p j`.

**Route.**

1. Discrete convolution: `(p ⋆ q)(u) = Σ_{v ≤ u} p(u − v) q(v)`, its
   symmetry and associativity (L1–L2b).
2. The mass identities: Poisson by the binomial theorem (L3); binomial
   by `binp`'s own recursion, which is convolution with one trial (L4),
   then induction on `n` (L5); negative binomial with one geometric by
   the hockey-stick sum `Σ_{v≤u} C(v+n−1, v) = C(u+n, u)` (L7–L8), then
   induction (L9).
3. Two variables: `{N₁ + N₂ = u}` is the disjoint union over `v ≤ u` of
   `{N₁ = u − v} ∩ {N₂ = v}`; finite additivity and independence give
   `P{N₁ + N₂ = u} = (p₁ ⋆ p₂)(u)` (L10).
4. `n` variables: `N₀ + ⋯ + N_{n−1}` is a function of the first `n`
   coordinates, so it is independent of `N_n`
   (`IndependentGroup.independent_group_map`, the grouping (d3d2)
   built); step 3 and induction on `n` give F1–F3 (L11–L15).
5. Densities: Durrett's Theorem 2.1.16 (L16–L17), by the route of
   `QuotientDensity.quotient_law` with a translation in place of the
   dilation: the pair `(Y, X)` has the product law (`Freezing.law_prod`,
   through `quot_pair_law`'s pattern), the `X`-measure of the section
   `{x : x + v ∈ B}` is `∫ f_X(u − v) 1_B(u) du`
   (`IntegralTranslate.lintegral_translate`), and Tonelli integrates
   over `v` first. As in `swap_quotient`, `(v, u) ↦ f_X(u − v)`
   measurable on `R × R` is a hypothesis of its own.
6. Gamma (L18–L20b): Durrett's proof of Theorem 2.1.18 is complete and
   a session can follow it: on `0 < y < u` the convolution integrand is
   `b^{a₁+a₂} e^{−bu} (u−y)^{a₁−1} y^{a₂−1} / (Γ(a₁)Γ(a₂))`, the
   substitution `y = ut` (his (2.1.1), `IntegralDilate`) leaves
   `u^{a₁+a₂−1} B(a₁, a₂)`, and `BetaGamma.beta_gamma` gives
   `B = Γ(a₁)Γ(a₂)/Γ(a₁+a₂)`. χ² is `Γ(k/2, 1/2)` by definition
   (`ChiSquared.chi2_dens`), so L20 is L19 with `INR (k₁+k₂)/2 =
   INR k₁/2 + INR k₂/2`. The exponential (L21) is `Γ(1, b)` off the point
   `0`. `n` variables by step 4's grouping (L20b).
7. The inverse Gaussian (F6, L22) is a far target: the convolution has
   no elementary evaluation along this route; the usual proof is by the
   Laplace transform `E e^{−sX} = e^{(λ/μ)(1 − √(1 + 2μ²s/λ))}` (from
   memory), and Quince has no uniqueness theorem for Laplace transforms.

**Lemmas in build order.**

L1–L9. The convolution of mass functions on `nat`:

```coq
Definition mass_conv (p q : nat -> R) (u : nat) : R
  := sum_f_R0 (fun v => p (u - v)%nat * q v) u.
Example mass_conv_one (p q : nat -> R)
  : mass_conv p q 1 = 0 + p 1%nat * q 0%nat + p 0%nat * q 1%nat := idpath.
Lemma mass_conv_comm (p q : nat -> R) (u : nat) : mass_conv p q u = mass_conv q p u.
Lemma mass_conv_assoc (p q r : nat -> R) (u : nat)
  : mass_conv (mass_conv p q) r u = mass_conv p (mass_conv q r) u.
Lemma mass_conv_ext (p p' q q' : nat -> R) (ep : forall j, p j = p' j) (eq : forall j, q j = q' j)
  (u : nat) : mass_conv p q u = mass_conv p' q' u.
```

L3, F1 for two masses: `Poisson(a) ⋆ Poisson(b) = Poisson(a + b)`.

```coq
Theorem poisson_mass_conv (a b : R) (u : nat)
  : mass_conv (poisson_mass a) (poisson_mass b) u = poisson_mass (a + b) u.
```

L4–L5, F2 for masses: one more trial, then any two binomials.

```coq
Theorem binp_conv_one (p : R) (n u : nat)
  : mass_conv (binp p n) (binp p 1) u = binp p (S n) u.
Theorem binp_conv (p : R) (m n u : nat)
  : mass_conv (binp p m) (binp p n) u = binp p (m + n) u.
Example binp_conv_test (p : R) : mass_conv (binp p 1) (binp p 1) 1 = binp p 2 1.
Proof. cbn. ring_paths. Qed.
```

L6–L9, F3 for masses. Geometric and negative binomial masses (proposed),
the hockey-stick sum, and the two convolutions.

```coq
Definition geom_mass (p : R) (y : nat) : R := p * pow (1 - p) y.
Definition negbin_mass (p : R) (n y : nat) : R
  := INR (nat_choose (y + n - 1) y) * pow p n * pow (1 - p) y.
Example negbin_mass_zero_one (p : R) : negbin_mass p 0 1 = INR 0 * 1 * ((1 - p) * 1) := idpath.
Example negbin_mass_two_one (p : R) : negbin_mass p 2 1 = INR 2 * (p * (p * 1)) * ((1 - p) * 1)
  := idpath.
Lemma negbin_mass_one (p : R) (y : nat) : negbin_mass p 1 y = geom_mass p y.
Lemma nat_choose_hockey (n u : nat)
  : sum_f_R0 (fun v => INR (nat_choose (v + n - 1) v)) u = INR (nat_choose (u + n) u).
Example nat_choose_hockey_test
  : (nat_choose (0 + 2 - 1) 0 + nat_choose (1 + 2 - 1) 1 + nat_choose (2 + 2 - 1) 2
     = nat_choose (2 + 2) 2)%nat
  := idpath.
Theorem negbin_conv_geom (p : R) (n u : nat)
  : mass_conv (negbin_mass p n) (geom_mass p) u = negbin_mass p (S n) u.
Theorem negbin_conv (p : R) (m n u : nat)
  : mass_conv (negbin_mass p m) (negbin_mass p n) u = negbin_mass p (m + n) u.
```

L10–L15, the variables (`Section MassAdd`, over `` `{Univalence}
`{ExcludedMiddle} ``, a probability space `P`, and from L11 on
`` `{HasTrChoice 0 nat} `` and `N : nat -> Ω -> nat` with
`hm : forall k, IsMeasurableMap (fun w => INR (N k w))` and
`hi : IndependentRVSeq P (fun k w => INR (N k w))`).

```coq
Definition nat_event {Ω : Type} (N : Ω -> nat) (j : nat) : Ω -> HProp
  := fun w => Build_HProp (N w = j).
Theorem mass_add (N1 N2 : Ω -> nat)
  (m1 : forall j, is_measurable (nat_event N1 j)) (m2 : forall j, is_measurable (nat_event N2 j))
  (hi : forall i j, P (nat_event N1 i ⊓ nat_event N2 j) = P (nat_event N1 i) * P (nat_event N2 j))
  (u : nat)
  : P (nat_event (fun w => (N1 w + N2 w)%nat) u)
    = mass_conv (fun j => P (nat_event N1 j)) (fun j => P (nat_event N2 j)) u.
Lemma measurable_nat_event (k j : nat) : is_measurable (nat_event (N k) j).
Theorem mass_sum_succ (n u : nat)
  : P (nat_event (fun w => sample_total (S n) (fun k => N k w)) u)
    = mass_conv (fun j => P (nat_event (fun w => sample_total n (fun k => N k w)) j))
        (fun j => P (nat_event (N n) j)) u.
Theorem poisson_sum (th : nat -> R) (hN : forall k j, P (nat_event (N k) j) = poisson_mass (th k) j)
  (n u : nat)
  : P (nat_event (fun w => sample_total n (fun k => N k w)) u)
    = poisson_mass (sum_range th n) u.
Theorem binomial_sum (p : R) (r : nat -> nat) (hN : forall k j, P (nat_event (N k) j) = binp p (r k) j)
  (n u : nat)
  : P (nat_event (fun w => sample_total n (fun k => N k w)) u)
    = binp p (sample_total n r) u.
Theorem negbin_sum (p : R) (r : nat -> nat)
  (hN : forall k j, P (nat_event (N k) j) = negbin_mass p (r k) j) (n u : nat)
  : P (nat_event (fun w => sample_total n (fun k => N k w)) u)
    = negbin_mass p (sample_total n r) u.
```

Bernoulli is `r k = 1` in `binomial_sum`, geometric is `r k = 1` in
`negbin_sum` (L6). At `n = 0` the three sums are the point mass at `0`,
which each right side is (`pow 0 0 = 1`, `binp p 0`, `negbin_mass p 0`).

L16–L17, Durrett's Theorem 2.1.16, in a section
over `` `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} ``, a
probability space `P`, measurable `X Y` with `hi : IndependentRV P X Y`,
measurable `fX fY` with `mXp : IsMeasurableMap (fun p : R * R => fX
(snd p - fst p))`, `hfX`, `hfY` non-negative and `lX`, `lY` the laws
`with_density lebesgue fX`, `fY`:

```coq
Definition rv_plus_dens_e (u : R) : ennreal
  := lintegral lebesgue (fun v => of_real (fX (u - v) * fY v)).
Theorem rv_plus_law (B : R -> HProp) (mB : is_measurable B)
  : pmeasure P (preimage (fun x => X x + Y x) B)
    = lintegral lebesgue (fun u => of_real (rind B u) * rv_plus_dens_e u).
Corollary rv_plus_density (q : R -> R) (hq : forall u, rv_plus_dens_e u = of_real (q u))
  (B : R -> HProp) (mB : is_measurable B)
  : pmeasure P (preimage (fun x => X x + Y x) B) = with_density lebesgue q B.
```

L18–L21, F4 and F5 (over `` `{Univalence} `{ExcludedMiddle}
`{HasTrChoice 0 nat} `` and a probability space `P`). L18 is the
convolution; L19 two variables; L20 χ²; L20b `n + 1` variables; L21 the
exponential as `Γ(1, b)`.

```coq
Theorem gamma_dens_conv (a1 a2 b : R) (h1 : 0 < a1) (h2 : 0 < a2) (h12 : 0 < a1 + a2)
  (hb : 0 < b) (u : R)
  : rv_plus_dens_e (gamma_dens a1 b h1) (gamma_dens a2 b h2) u
    = of_real (gamma_dens (a1 + a2) b h12 u).
Theorem gamma_plus_law (a1 a2 b : R) (h1 : 0 < a1) (h2 : 0 < a2) (h12 : 0 < a1 + a2)
  (hb : 0 < b) (X Y : Ω -> R) `{!IsMeasurableMap X} `{!IsMeasurableMap Y}
  (hi : IndependentRV P X Y)
  (lX : forall E, is_measurable E
        -> pmeasure P (preimage X E) = with_density lebesgue (gamma_dens a1 b h1) E)
  (lY : forall E, is_measurable E
        -> pmeasure P (preimage Y E) = with_density lebesgue (gamma_dens a2 b h2) E)
  (B : R -> HProp) (mB : is_measurable B)
  : pmeasure P (preimage (fun x => X x + Y x) B)
    = with_density lebesgue (gamma_dens (a1 + a2) b h12) B.
Theorem chi2_plus_law (k1 k2 : nat) (h1 : 0 < INR k1 / 2) (h2 : 0 < INR k2 / 2)
  (h12 : 0 < INR (nat_add k1 k2) / 2) (X Y : Ω -> R) `{!IsMeasurableMap X} `{!IsMeasurableMap Y}
  (hi : IndependentRV P X Y)
  (lX : forall E, is_measurable E
        -> pmeasure P (preimage X E) = with_density lebesgue (chi2_dens k1 h1) E)
  (lY : forall E, is_measurable E
        -> pmeasure P (preimage Y E) = with_density lebesgue (chi2_dens k2 h2) E)
  (B : R -> HProp) (mB : is_measurable B)
  : pmeasure P (preimage (fun x => X x + Y x) B)
    = with_density lebesgue (chi2_dens (nat_add k1 k2) h12) B.
Theorem gamma_sum (a : nat -> R) (ha : forall k, 0 < a k) (b : R) (hb : 0 < b)
  (X : nat -> Ω -> R) (hm : forall k, IsMeasurableMap (X k)) (hi : IndependentRVSeq P X)
  (lX : forall k E, is_measurable E
        -> pmeasure P (preimage (X k) E) = with_density lebesgue (gamma_dens (a k) b (ha k)) E)
  (n : nat) (hn : 0 < sum_range a (S n)) (B : R -> HProp) (mB : is_measurable B)
  : pmeasure P (preimage (fun x => sum_range (fun k => X k x) (S n)) B)
    = with_density lebesgue (gamma_dens (sum_range a (S n)) b hn) B.
Lemma expo_gamma_law (b : R) (hb : 0 < b) (E : R -> HProp) (mE : is_measurable E)
  : with_density lebesgue (expo b) E = with_density lebesgue (gamma_dens 1 b Rlt_0_1) E.
```

L22, F6 (far target), not to be built now:

```coq
Definition ig_dens `{ExcludedMiddle} (mu lam y : R) : R
  := if Rle_lt_dec y 0 then 0
     else sqrt (lam / (2 * pi * (y * y * y))) * exp (- (lam * ((y - mu) * (y - mu))) / (2 * (mu * mu) * y)).
Theorem ig_dens_conv `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}
  (mu0 lam0 a1 a2 : R) (hm : 0 < mu0) (hl : 0 < lam0) (h1 : 0 < a1) (h2 : 0 < a2) (u : R)
  : rv_plus_dens_e (ig_dens (mu0 * a1) (lam0 * (a1 * a1))) (ig_dens (mu0 * a2) (lam0 * (a2 * a2))) u
    = of_real (ig_dens (mu0 * (a1 + a2)) (lam0 * ((a1 + a2) * (a1 + a2))) u).
```

Tests. `binp_conv_test` and `nat_choose_hockey_test` above have real
proofs. Numerically (`logs/numcheck.out`): Poisson `1.5 ⋆ 0.7` at `3`,
negative binomial `2 ⋆ 3` at `4` with `π = 1/3`, geometric = negative
binomial with `n = 1`, the gamma convolution `Γ(3/2) ⋆ Γ(5/4)` (scale 2)
at `3`, and the inverse Gaussian sum (`μ₀ = 1`, `λ₀ = 2`, `α = 1, 3/2`)
at `u = 1, 5/2, 4`: each side agrees to 25 digits; the inverse Gaussian
density has mass 1 and mean `μ`.

**Already in Quince.** `Statistics/GammaPoisson` (`poisson_mass`,
`sample_total`); `Probability/BinomialMoments` (`binp`, the mass by its
recursion in the number of trials); `Combinatorics/BinomialCoefficient`
(`nat_choose`); `Hierarchy/RangeSum` (`sum_range`); `Statistics/GammaLaw`
(`gamma_dens`, rate `b`; `gamma_dens_formula`, `gamma_dens_nonpos`,
`integral_gamma_dens`); `Statistics/ChiSquared` (`chi2_dens k hk =
gamma_dens (INR k / 2) (/ 2) hk`); `Probability/ExponentialDensity`
(`expo`, rate `lam`, value `lam` at `0`); `Analysis/BetaGamma`
(`beta_gamma`); `Analysis/BetaReal` (`beta`); `Probability/Independence`
(`IndependentRV`, `IndependentRVSeq`); `Probability/IndependentGroup`
(`independent_group_map`); `Probability/QuotientDensity` (`quot_pair_law`,
`quotient_law`, the model for L16); `Probability/Freezing` (`law_prod`);
`Measure/IntegralTranslate` (`lintegral_translate`);
`Measure/IntegralDilate` (`lintegral_undilate`). Quince lacks the
geometric and negative binomial masses, any convolution, and Durrett's
Theorem 2.1.16. The row's "over (c)" names the normal row of the same
table, proved by characteristic functions; the route here does not use
it, and needs the convolution instead.

**Obstacles.**

- L16 is Durrett's Theorem 2.1.16, the second half of section 6's absent
  row Independence (e) ("the density of `X + Y` the convolution of
  theirs", Durrett pp. 49–50). Build it once, in `Probability/`, under
  whichever row is taken first, and have the other row cite it
  ("One name, one statement", `docs/standards/naming.md`).
- `(v, u) ↦ f_X(u − v)` on `R × R` must be a hypothesis of its own, for
  the universe reason `QuotientDensity`'s header gives for `mXp`
  (`pitfalls.md`, Universes: measures and σ-algebras, "Integrals and
  choice on `R`" and "Measurable maps on `R`").
- `+` on `nat` under `hierarchy_scope` finds no `Plus nat` instance:
  write `nat_add k1 k2` or `(k1 + k2)%nat`, as L20 does
  (`pitfalls.md`, Notations).
- Excluded middle enters only through the measure theory
  (`with_density`, `IndependentRV`); the mass identities L1–L9 need no
  axiom.
- Real `ν` in F5 needs (a1b), the χ² law for real `ν`; with
  `chi2_dens k` the degrees of freedom are natural.

**Split.**

- (c3a) L1–L9, the mass convolutions, one file (`Statistics/MassConvolution`);
  Gentle Table 1.1, p. 59, Table A.1, pp. 838–839, Example 1.14, p. 58.
- (c3b) L10–L15, the variables, after (c3a); one file; same locators.
- (c3c) L16–L17, Durrett Theorem 2.1.16, p. 50, in `Probability/`;
  shared with Independence (e).
- (c3d) L18–L21 with L20b, after (c3c); Durrett Theorem 2.1.18, p. 51,
  whose proof a session can follow; Gentle Table 1.1 and the
  text below it, p. 59.
- (c3e) L22, far target; Gentle p. 59 and Table A.5, p. 842; needs a
  uniqueness theorem for Laplace transforms or a direct evaluation of the
  convolution.

**Faults in the source.** Gentle, Example 1.14, p. 58, prints `e^{θ₁}`
and `e^{θ₂}` in the Poisson masses and `e^{θ₁+θ₂}` in their
convolution; Table A.1, p. 839, has `e^{−θ}`, and the printed masses
do not sum to 1 (at `θ = 1` they sum to `e² ≈ 7.389`, numerical check).
The corrected forms carry `e^{−θ}`.

**Checked against.** Gentle, pp. 58–59, 838–839, 842, 844 (rendered pages);
Durrett, pp. 50–51 (rendered pages), pp. 49–50 (page text). The Quince
declarations named were found by `git grep` at `ff165b0d`; the statements
typecheck at `2c4ebfcd`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## The normal family (d2b1b)

**Statements.** Gentle, (1.125), p. 57: if `X` has density `p_X` and
`Y = h(X)` for a full-rank transformation `h` with inverse `h⁻¹`, then
`p_Y(y) = p_X(h⁻¹(y)) |J_{h⁻¹}(y)|`, where `J_{h⁻¹}` is the Jacobian of
the inverse transformation (F1). The paragraph after it, same page: for
an `n`-vector `X` with PDF `f_X` and a constant full-rank `n × n` matrix
`A`, the PDF of `Y = AX` is `f_X|det(A⁻¹)|`, printed without the
argument, which is `A⁻¹y` (F2). (d2b1)'s
`gaussian_vector_density` is F2 at `f_X = φ_d`, with a shift.

Departures. F1 is stated for a C¹ diffeomorphism `g : U → V` between
open sets of `Rⁿ` with inverse `h`, the hypotheses of Quince's
`IsC1DiffeoOn` (Sjamaar, Theorem B.9, as `Differential/DiffeoIntegral`
cites it); Gentle states no differentiability. Gentle's `h`, `h⁻¹` and
`J_{h⁻¹}` are `g`, `h` and `Dh` here, and `|·|` is the absolute value of
the determinant (see Faults). F2 adds the shift `μ`, as (d2b1) does.

**Route.**

1. F2 (L3): the proof of `GaussianVector.gaussian_vector_density`
   with `joint_density` replaced by the hypothesis that `W` has density
   `f`; nothing else in that proof uses normality. A session can copy it
   with `std_normal_vec d` replaced by `f` (the template is in
   Quince, not in the source).
2. L4, a check: `gaussian_vector_density` follows from L3 and
   `joint_density` in a few lines (proved when typechecked).
3. F1 (L1): `lintegral_diffeo` with the roles of `U` and `V` swapped
   (through `isc1diffeoon_inverse`), applied to `x ↦ p(x) 1_E(g x)`;
   on `V`, `p(h y) 1_E(g (h y)) = p(h y) 1_E(y)`.
4. F1 for a random vector (L2): the law of `W` is `with_density (1_U p)`,
   so the law of `g(W)` at `E` is that measure at the preimage of `E`
   under `g` extended by `0` off `U` (`diffeo_ext`), and L1 rewrites it.
   Proved from L1 when typechecked.

**Lemmas in build order.**

L1–L2, in `Differential/`, a section over
`` `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} ``,
`U V : fvec n -> HProp`, `g h`, `Dg Dh` with
`` `{!IsC1DiffeoOn U V g h Dg Dh} ``, and measurable `p` with
`hp : forall x, 0 ≤ p x`. The density of `g(W)` is
`1_V(y) p(h y) |det Dh(y)|`:

```coq
Definition diffeo_density (y : fvec (R := R) n) : R
  := rind V y * (p (h y) * Rabs (det (Dh y))).
Lemma diffeo_density_nonneg (y : fvec (R := R) n) : 0 ≤ diffeo_density y.
Theorem diffeo_image_density (E : fvec (R := R) n -> HProp) (mE : is_measurable E)
  : with_density (lebesgue_vec n) (fun x => rind U x * p x) (preimage (diffeo_ext U g) E)
    = with_density (lebesgue_vec n) diffeo_density E.
Corollary diffeo_law_density {Ω : Type} (m : (Ω -> HProp) -> ennreal) (W : Ω -> fvec (R := R) n)
  (lW : forall E, is_measurable E
        -> m (preimage W E) = with_density (lebesgue_vec n) (fun x => rind U x * p x) E)
  (E : fvec (R := R) n -> HProp) (mE : is_measurable E)
  : m (preimage (fun w => diffeo_ext U g (W w)) E)
    = with_density (lebesgue_vec n) diffeo_density E.
Proof.
  refine (lW (preimage (diffeo_ext U g) E) _ @ diffeo_image_density E mE).
  exact (measurable_diffeo_ext V U h g Dh Dg (IsC1DiffeoOn0 := isc1diffeoon_inverse U V g h Dg Dh)
           E mE).
Qed.
```

L3–L4, in `Statistics/`, over
`` `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} ``. With
`B = A⁻¹`, `A W + μ` has the density `|det B| f(B(y − μ))`:

```coq
Definition affine_image_density `{Funext} {d : nat} (f : (Fin d -> R) -> R)
  (B : matrix (R := R) d d) (mu : Fin d -> R) (y : Fin d -> R) : R
  := Rabs (det B) * f (matrix_apply B (vec_shift mu y)).
Example affine_density_image `{Funext} {d : nat} (B : matrix (R := R) d d) (mu y : Fin d -> R)
  : affine_density B mu y = affine_image_density (std_normal_vec d) B mu y
  := idpath.
Theorem affine_image_law {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R)
  `{!IsProbabilityMeasure P} (d : nat) (W : X -> Fin d -> R)
  (f : (Fin d -> R) -> R) (mf : IsMeasurableMap f)
  (lW : forall E : (Fin d -> R) -> HProp, is_measurable E
        -> pmeasure P (preimage W E) = with_density (lebesgue_vec d) f E)
  (A B : matrix (R := R) d d) (inv : matrix_inverse A B) (mu : Fin d -> R)
  (E : (Fin d -> R) -> HProp) (mE : is_measurable E)
  : pmeasure P (preimage (fun x => vec_affine A mu (W x)) E)
    = with_density (lebesgue_vec d) (affine_image_density f B mu) E.
Example gaussian_vector_density_again {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R)
  `{!IsProbabilityMeasure P} (Z : nat -> X -> R) (hm : forall k, IsMeasurableMap (Z k))
  (hi : IndependentRVSeq P Z) (hZ : forall k, law P (Z k) = dprob (normal_density 0 1 Rlt_0_1))
  (d : nat) (A B : matrix (R := R) d d) (inv : matrix_inverse A B) (mu : Fin d -> R)
  (E : (Fin d -> R) -> HProp) (mE : is_measurable E)
  : pmeasure P (preimage (gauss_affine A mu Z) E)
    = with_density (lebesgue_vec d) (affine_density B mu) E.
Proof.
  pose (dd := fun _ : nat => normal_density 0 1 Rlt_0_1).
  assert (hd : forall k, IsMeasurableMap (dens (dd k)))
    by (intros k; exact (measurable_normal_density 0 1 Rlt_0_1)).
  exact (affine_image_law P d (rv_vec Z d) (std_normal_vec d)
           (measurable_vec_density (fun _ => normal 0 1)
              (fun _ => measurable_normal_density 0 1 Rlt_0_1) d)
           (fun E mE => joint_density P Z hm hi dd hd hZ d E mE) A B inv mu E mE).
Qed.
```

L4 is a test of L3's shape: it builds with L3 admitted, with no
universe clash between `joint_density` and L3.

**Already in Quince.** `Differential/DiffeoIntegral` (`lintegral_diffeo`:
`∫_V f = ∫_U f(g x) |det Dg x| dx` for measurable `f` into `[0, ∞]`;
`integral_diffeo`, the real form; `pushforward_det_measure`);
`Differential/C1Diffeo` (`IsC1DiffeoOn`); `Differential/DiffeoOpenEq`
(`isc1diffeoon_inverse`); `Differential/DiffeoMeasurable` (`diffeo_ext`,
`measurable_diffeo_ext`); `Measure/LinearIntegral` (`lintegral_linear`);
`Measure/LebesgueVecInvariant` (`lintegral_lebesgue_vec_translate`,
`vec_shift`); `Statistics/GaussianVector` (`vec_affine`, `gauss_affine`,
`affine_density`, `std_normal_vec`, `measurable_vec_affine`,
`gaussian_vector_density`, the template for L3);
`Statistics/JointDensity` (`joint_density`, `rv_vec`);
`Statistics/ProductDensity` (`measurable_vec_density`). The row is ready:
the Jacobian change of variables is present, and so is the linear one.

**Obstacles.**

- Layers (`docs/standards/imports-and-layers.md`): `Statistics/` may not
  import `Differential/`, and `Differential/` may not import
  `Probability/`. L1–L2 are therefore stated for any set function
  `m : (Ω → HProp) → ennreal`, which `Differential/` can state; a
  probability law is the case `m = pmeasure P`. A `Statistics/` file
  that wants to apply L2 needs a change to the layer table, a
  decision outside this row; this row does not need it.
- Every map on `fvec n` and every agreement of measures through
  `lintegral_diffeo` meets the two-level σ-algebra on `fvec n`
  (`pitfalls.md`, Universes: measures and σ-algebras, "Vectors and
  `lebesgue_vec`"): pass measurabilities through `measurable_vec_change`.
- F1 needs `U`, `V` open and `g` a C¹ diffeomorphism; Gentle's
  decomposition of `𝒳` into pieces on which `h` is one-to-one (p. 57)
  is not covered and is not part of the row.

**Split.** (d2b1b1) L3–L4, one file in `Statistics/`, Gentle (1.125)'s
second paragraph, p. 57; (d2b1b2) L1–L2, one file in `Differential/`,
Gentle (1.125), p. 57. Independent of each other.

**Faults in the source.** Gentle, p. 57, after (1.125): "| · | is the
determinant". The formula needs the absolute value of the determinant:
for `X` uniform on `(0, 1)` and `h(x) = −x`, `J_{h⁻¹} = −1`, and the
determinant itself would give the density `−1` on `(−1, 0)`. Gentle's
own linear case on the same page writes `|det(A⁻¹)|`. The hypothesis of
differentiability is also missing; the hint takes Sjamaar's.

**Checked against.** Gentle, p. 57 (rendered pages). Not read: Sjamaar,
*Manifolds and Differential Forms*, Theorem B.9. The Quince declarations
named were found by `git grep` at `ff165b0d`; the statements typecheck at
`2c4ebfcd`, with their proofs `Admitted` unless a proof is shown, in a
scratch file outside the repository.

## The normal family (d2b4)

**Statements.** Gentle, section 2.9.1, p. 186. F1: an `n × m` random
matrix `X` has the matrix normal distribution `MN_{n×m}(M, Ψ, Σ)`, for
`M ∈ R^{n×m}`, `Ψ ≻ 0 ∈ R^{m×m}` and `Σ ≻ 0 ∈ R^{n×n}`, when its PDF is

`(2π)^{−nm/2} |Ψ|^{−n/2} |Σ|^{−m/2} e^{−tr(Ψ⁻¹(X−M)ᵀΣ⁻¹(X−M))/2}`.

F2: `V(X) = V(vec(X)) = Ψ ⊗ Σ`; the variance-covariance matrix of each
row of `X` is `Ψ` and of each column `Σ`. F3: `vec(X)` has the
`nm`-variate normal PDF with mean `vec(M)` and variance `Ψ ⊗ Σ` (Gentle
prints its constant with `|Ψ ⊗ Σ|^{nm/2}`; see Faults).

Departures. Quince's `N_d(μ, Σ)` is the law of `A Z + μ` with
`Σ = A Aᵀ` (`gaussian_vector_mvn`); "every `Σ ≻ 0` is `A Aᵀ`" is (d2b3),
absent. So F1 is stated for `X = M + A Z Bᵀ`, `Σ = A Aᵀ`, `Ψ = B Bᵀ`, `A`,
`B` invertible, and `Z` an `n × m` array of independent standard
normals; Gentle's form for every `Ψ, Σ ≻ 0` follows once (d2b3) lands.
The density is that of `vec X` against `λ^{nm}` on `Fin (m n) → R`;
Quince has no Lebesgue measure on matrices. `vec` stacks the columns,
as Gentle's does: entry `(i, j)` sits at index `j n + i`
(`vec_index_order`, below, computes this).

**Route.**

1. `vec` and `⊗` (proposed): `mat_vec`, `vec_mat` through
   `Combinatorics/FinArith.equiv_fin_mul`, and `kron A B` with entry
   `A a c · B b d` at `((a, b), (c, d))`.
2. Kronecker algebra: the mixed product `(A ⊗ B)(C ⊗ D) = AC ⊗ BD`
   (L1), transpose (L2), identity (L3), inverse (L4), and
   `gauss_cov (B ⊗ A) = BBᵀ ⊗ AAᵀ` (L5). Each is a `sum_fin` over
   `Fin (q s)` moved to a double sum over `Fin q × Fin s` along
   `equiv_fin_mul`; one lemma `sum_fin_mul` (proposed: `Σ_{k : Fin (q s)}
   F k = Σ_c Σ_d F(equiv_fin_mul (c, d))`) carries all of them.
3. `vec(A Z Bᵀ) = (B ⊗ A) vec Z` (L6).
4. Determinants (L7–L8). `I_m ⊗ A` is block diagonal; expand along the
   rows of the last block (`Adjugate.det_cofactor_row`) or prove
   `det(diag(A, C)) = det A det C` once and induct on `m`. For `B ⊗ I_n`,
   conjugate by the permutation matrix `Π` of `(j, i) ↦ (i, j)`:
   `B ⊗ I_n = Πᵀ (I_n ⊗ B) Π`, `ΠᵀΠ = I`, and `DetMult.det_mult` gives
   `det(B ⊗ I_n) = (det B)ⁿ`. Then L1 splits `B ⊗ A = (B ⊗ I_n)(I_m ⊗ A)`.
5. The trace form (L9): `vec(Y)ᵀ (Π ⊗ S) vec(Y) = tr(Π Yᵀ S Y)` for
   symmetric `Π`. Symmetry is needed: for a general `Π` the right side
   has `Πᵀ` (floating-point check, `logs/kroncheck.out`).
6. F1, F3 (L10–L11): put `vec Z = (Z₀, …, Z_{mn−1})`, so
   `vec X = gauss_affine (B ⊗ A) (vec M) Z`; `gaussian_vector_mvn` gives
   the density `mvn_density (Ψ ⊗ Σ) S' (vec M)` with `S'` any inverse;
   L4 gives `S' = Ψ⁻¹ ⊗ Σ⁻¹`, L8 gives
   `det(Ψ ⊗ Σ) = (det Ψ)ⁿ (det Σ)ᵐ`, and L9 the trace.
7. F2 (L12–L13): the covariance of `A Z + μ` is `A Aᵀ`, by
   `E Zₖ Zₗ = δₖₗ` (`NoncentralMean.normal_expectation_sq`;
   `IndependentProduct.independent_product` with
   `normal_expectation_id` for `k ≠ l`) and linearity
   (`NoncentralMean.expectation_sum_fin`); at `B ⊗ A`, L5 gives
   `Σᵢₖ Ψⱼₗ`.

**Lemmas in build order**.

The proposed `vec` and `⊗`, with tests that compute (`equiv_fin_mul`
uses no axiom):

```coq
Definition mat_vec {n m : nat} (X : matrix (R := R) n m) : Fin (m * n)%nat -> R
  := fun k => X (snd ((equiv_fin_mul m n)^-1 k)) (fst ((equiv_fin_mul m n)^-1 k)).
Definition vec_mat {n m : nat} (x : Fin (m * n)%nat -> R) : matrix (R := R) n m
  := fun i j => x (equiv_fin_mul m n (j, i)).
Example vec_index_order
  : fin_to_nat (equiv_fin_mul 2 3 (inr tt, inl (inl (inr tt)))) = 3%nat := idpath.
Example mat_vec_at (X : matrix (R := R) 3 2)
  : mat_vec X (equiv_fin_mul 2 3 (inr tt, inl (inr tt))) = X (inl (inr tt)) (inr tt)
  := idpath.
Definition kron {p q r s : nat} (A : matrix (R := R) p q) (B : matrix (R := R) r s)
  : matrix (R := R) (p * r)%nat (q * s)%nat
  := fun k l => A (fst ((equiv_fin_mul p r)^-1 k)) (fst ((equiv_fin_mul q s)^-1 l))
                * B (snd ((equiv_fin_mul p r)^-1 k)) (snd ((equiv_fin_mul q s)^-1 l)).
```

L1–L9, over `` `{Funext} ``: the Kronecker algebra, `vec(A Z Bᵀ)`, the
determinants and the trace form.

```coq
Lemma kron_mult {p q r s t u : nat} (A : matrix (R := R) p q) (B : matrix (R := R) r s)
  (C : matrix (R := R) q t) (D : matrix (R := R) s u)
  : matrix_mult (kron A B) (kron C D) = kron (matrix_mult A C) (matrix_mult B D).
Lemma kron_transpose {p q r s : nat} (A : matrix (R := R) p q) (B : matrix (R := R) r s)
  : matrix_transpose (kron A B) = kron (matrix_transpose A) (matrix_transpose B).
Lemma kron_identity (m n : nat)
  : kron (identity_matrix (R := R) m) (identity_matrix (R := R) n)
    = identity_matrix (R := R) (m * n)%nat.
Lemma kron_inverse {m n : nat} (B B' : matrix (R := R) m m) (A A' : matrix (R := R) n n)
  (iB : matrix_inverse B B') (iA : matrix_inverse A A')
  : matrix_inverse (kron B A) (kron B' A').
Lemma gauss_cov_kron {m n : nat} (B : matrix (R := R) m m) (A : matrix (R := R) n n)
  : gauss_cov (kron B A) = kron (gauss_cov B) (gauss_cov A).
Lemma mat_vec_mult {m n : nat} (A : matrix (R := R) n n) (Z : matrix (R := R) n m)
  (B : matrix (R := R) m m)
  : mat_vec (matrix_mult (matrix_mult A Z) (matrix_transpose B))
    = matrix_apply (kron B A) (mat_vec Z).
Lemma det_kron_identity_l (m : nat) {n : nat} (A : matrix (R := R) n n)
  : det (kron (identity_matrix (R := R) m) A) = pow (det A) m.
Lemma det_kron {m n : nat} (B : matrix (R := R) m m) (A : matrix (R := R) n n)
  : det (kron B A) = pow (det B) n * pow (det A) m.
Lemma quad_form_kron {m n : nat} (Pi : matrix (R := R) m m) (S : matrix (R := R) n n)
  (hP : matrix_symmetric Pi) (Y : matrix (R := R) n m)
  : quad_form (kron Pi S) (mat_vec Y)
    = matrix_trace (matrix_mult (matrix_mult Pi (matrix_transpose Y)) (matrix_mult S Y)).
```

L10, F3 ⇔ F1 pointwise: Gentle's trace form (proposed `mn_density`, with
`Pi`, `S` standing for `Ψ⁻¹`, `Σ⁻¹`) is `mvn_density` at `Ψ ⊗ Σ`.

```coq
Definition mn_density `{Funext} {n m : nat} (Psi Pi : matrix (R := R) m m)
  (Sigma S : matrix (R := R) n n) (M : matrix (R := R) n m) (x : Fin (m * n)%nat -> R) : R
  := / sqrt (pow (2 * pi) (m * n)%nat * (pow (det Psi) n * pow (det Sigma) m))
     * exp (- matrix_trace (matrix_mult (matrix_mult Pi (matrix_transpose (fun i j => vec_mat x i j - M i j)))
                                        (matrix_mult S (fun i j => vec_mat x i j - M i j))) / 2).
Lemma mn_density_mvn {n m : nat} (Psi Pi : matrix (R := R) m m) (Sigma S : matrix (R := R) n n)
  (hP : matrix_symmetric Pi) (M : matrix (R := R) n m) (x : Fin (m * n)%nat -> R)
  : mn_density Psi Pi Sigma S M x = mvn_density (kron Psi Sigma) (kron Pi S) (mat_vec M) x.
```

L11–L13, over `` `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} ``
and the hypotheses of `gaussian_vector_mvn` (`Z`, `hm`, `hi`, `hZ`). F1:
`vec X = (B ⊗ A) vec Z + vec M` has Gentle's density. F2: the
covariance. L13: the covariance of `A Z + μ`.

```coq
Theorem matrix_normal_density {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R)
  `{!IsProbabilityMeasure P} (Z : nat -> X -> R) (hm : forall k, IsMeasurableMap (Z k))
  (hi : IndependentRVSeq P Z) (hZ : forall k, law P (Z k) = dprob (normal_density 0 1 Rlt_0_1))
  {n m : nat} (A A' S : matrix (R := R) n n) (B B' Pi : matrix (R := R) m m)
  (iA : matrix_inverse A A') (iB : matrix_inverse B B')
  (iS : matrix_inverse (gauss_cov A) S) (iP : matrix_inverse (gauss_cov B) Pi)
  (M : matrix (R := R) n m) (E : (Fin (m * n)%nat -> R) -> HProp) (mE : is_measurable E)
  : pmeasure P (preimage (gauss_affine (kron B A) (mat_vec M) Z) E)
    = with_density (lebesgue_vec (m * n)%nat) (mn_density (gauss_cov B) Pi (gauss_cov A) S M) E.
Theorem matrix_normal_cov {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R)
  `{!IsProbabilityMeasure P} (Z : nat -> X -> R) (hm : forall k, IsMeasurableMap (Z k))
  (hi : IndependentRVSeq P Z) (hZ : forall k, law P (Z k) = dprob (normal_density 0 1 Rlt_0_1))
  {n m : nat} (A : matrix (R := R) n n) (B : matrix (R := R) m m) (M : matrix (R := R) n m)
  (i k : Fin n) (j l : Fin m)
  : expectation P (fun x => (vec_mat (gauss_affine (kron B A) (mat_vec M) Z x) i j - M i j)
                            * (vec_mat (gauss_affine (kron B A) (mat_vec M) Z x) k l - M k l))
    = gauss_cov A i k * gauss_cov B j l.
Theorem gauss_affine_cov {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R)
  `{!IsProbabilityMeasure P} (Z : nat -> X -> R) (hm : forall k, IsMeasurableMap (Z k))
  (hi : IndependentRVSeq P Z) (hZ : forall k, law P (Z k) = dprob (normal_density 0 1 Rlt_0_1))
  {d : nat} (A : matrix (R := R) d d) (mu : Fin d -> R) (p q : Fin d)
  : expectation P (fun x => (gauss_affine A mu Z x p - mu p) * (gauss_affine A mu Z x q - mu q))
    = gauss_cov A p q.
```

Tests. `vec_index_order` and `mat_vec_at` compute (the index of
`(j, i) = (1, 0)` in `Fin 2 × Fin 3` is `3 = 1 · 3 + 0`). In floating
point with `n = 3`, `m = 2` and integer `A`, `B`
(`logs/kroncheck.out`): L6, L5 and L8 hold, and L9 holds for symmetric
`Π, S` and fails for a non-symmetric `Π`. A Monte Carlo estimate of
`Cov(X₀₁, X₂₀)` for `X = A Z Bᵀ` gave `−66.5` against
`Σ₀₂ Ψ₁₀ = −65.0`, which confirms the orientation in L12.

**Already in Quince.** `Statistics/MultivariateNormal` (`gauss_cov`,
`mvn_density`, `gaussian_vector_mvn`, `affine_density_mvn`,
`det_gauss_cov`, `matrix_inverse_unique`); `Statistics/GaussianVector`
(`gauss_affine`); `Combinatorics/FinArith` (`equiv_fin_mul`, which
computes); `Algebra/MatrixTranspose` (`matrix_transpose`,
`matrix_trace`); `LinearAlgebra/Semidefinite` (`quad_form`);
`LinearAlgebra/LinearMap` (`matrix_inverse`); `LinearAlgebra/DetMult`
(`det_mult`); `LinearAlgebra/Determinant` (`det_transpose`,
`det_identity`); `LinearAlgebra/Adjugate` (`det_cofactor_row`);
`LinearAlgebra/Symmetric` (`matrix_symmetric`);
`Statistics/NoncentralMean` (`normal_expectation_id`,
`normal_expectation_sq`, `expectation_sum_fin`);
`Probability/IndependentProduct` (`independent_product`). Quince lacks
`vec`, the Kronecker product of matrices, the determinant of a block
diagonal matrix, and the covariance of a random vector.

**Obstacles.**

- `*` on `nat` under `hierarchy_scope` is not `nat` multiplication:
  write `(m * n)%nat` in every `Fin (m * n)` (`pitfalls.md`, Notations).
- `lebesgue_vec (m * n)` and the measurability of `mat_vec`: the
  pitfalls of `pitfalls.md`, Universes: measures and σ-algebras,
  "Vectors and `lebesgue_vec`", apply.
- Gentle's F1 for all `Ψ, Σ ≻ 0` waits on (d2b3) (Cholesky or the
  spectral theorem); the form above does not.
- `expectation` of a product needs integrability of `Zₖ Zₗ`; for
  `k ≠ l` it comes with `independent_product`, for `k = l` from
  `normal_expectation_sq`'s integrability.

**Split.**

- (d2b4a) Route steps 1–3, L1–L6, `LinearAlgebra/Kronecker` (proposed);
  Gentle p. 186.
- (d2b4b) Step 4, L7–L8, block diagonal and Kronecker determinants, in
  `LinearAlgebra/`; after (d2b4a).
- (d2b4c) Steps 5–6, L9–L11, `Statistics/MatrixNormal`; Gentle p. 186;
  after (d2b4b).
- (d2b4d) Step 7, L12–L13; Gentle p. 186; after (d2b4a), independent of
  (d2b4b).

**Faults in the source.** Gentle, p. 186, the PDF of `vec(X)`: the
constant is printed `(2π)^{nm/2} |Ψ ⊗ Σ|^{nm/2}`; it should be
`(2π)^{nm/2} |Ψ ⊗ Σ|^{1/2}`, which equals `(2π)^{nm/2} |Ψ|^{n/2} |Σ|^{m/2}`,
the constant of the trace form on the same page, since
`|Ψ ⊗ Σ| = |Ψ|ⁿ |Σ|ᵐ`. Checked in floating point with `n = 3`, `m = 2`:
`|Ψ ⊗ Σ|^{1/2} = |Ψ|^{n/2}|Σ|^{m/2} ≈ 4.53 · 10⁷`, while
`|Ψ ⊗ Σ|^{nm/2} ≈ 8.7 · 10⁴⁵`.

**Checked against.** Gentle, p. 186 (rendered pages). The Quince
declarations named were found by `git grep` at `ff165b0d`; the statements
typecheck at `2c4ebfcd`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## The normal family (d3b3)

The row is not built. `LinearAlgebra/RankSum.v`, from (d3b), proves `rank_sum_le`
(`rank(Σ Mᵢ) ≤ Σ rank Mᵢ`) and `idempotent_of_rank`, and cites only
"the remark after Theorem 5.12". Theorem 5.12 needs the reverse
inequality, which no file at `2c4ebfcd` proves.

**Statements.** Gentle, Theorem 5.11 (Cochran's theorem II), p. 431:
for `n × n` symmetric `A₁, …, A_k` and `A = A₁ + ⋯ + A_k`, any two of
(a) `A` idempotent, (b) each `Aᵢ` idempotent, (c) `AᵢAⱼ = 0` for all
`i ≠ j`, imply the third. Theorem 5.12 (Cochran's theorem IIa), p. 432:
any two of (a)–(c) also imply (d) `rank(A) = rank(A₁) + ⋯ + rank(A_k)`.
F1: (b), (c) ⇒ (d); F2: (a), (b) ⇒ (d); F3: (a), (c) ⇒ (d).

**Route.**

1. Gentle reduces to (a), (b) by Theorem 5.11 and uses
   `rank = trace` for idempotent matrices, which Quince lacks. This route
   avoids traces and symmetry: from (b) and (c), over any decidable
   field, `B Mᵢ = Mᵢ` (L1), so each image lies in the image of `B`.
2. Vectors `vᵢ = Mᵢxᵢ` with `Σ vᵢ = 0` all vanish: apply `Mⱼ` (L2). So
   bases of the images, put end to end (`RankSum.fam_concat`), are
   independent (L3), and Steinitz (`Dimension.lin_indep_le_span`) gives
   `Σ rank Mᵢ ≤ rank B` (L4).
3. With `rank_sum_le`, equality (L5).
4. F1 is L5 (L6). F2 and F3 take the missing property from
   `Cochran.cochran_orthogonal` and `cochran_idempotent_terms` (L7, L8);
   L6b gives the symmetry of `A` that `cochran_orthogonal` asks for.

**Lemmas in build order**.

L1–L5, for `LinearAlgebra/RankSum`, over `` `{Funext} `` and a decidable
field `F` with `DecidablePaths F`, with `Plus nat`/`Zero nat` local
instances as in `RankSum`; no symmetry:

```coq
Lemma sum_mult_term {n k : nat} (B : matrix (R := F) n n) (M : Fin k -> matrix n n)
  (h : forall u v, sum_fin k (fun i => M i u v) = B u v)
  (hi : forall i, matrix_mult (M i) (M i) = M i)
  (hc : forall i j, i <> j -> forall u v, matrix_mult (M i) (M j) u v = 0)
  (i : Fin k)
  : matrix_mult B (M i) = M i.
Lemma orthogonal_images_zero {n k : nat} (M : Fin k -> matrix (R := F) n n)
  (hi : forall i, matrix_mult (M i) (M i) = M i)
  (hc : forall i j, i <> j -> forall u v, matrix_mult (M i) (M j) u v = 0)
  (x : Fin k -> fvec (R := F) n)
  (e : sum_fin k (fun i => matrix_apply (M i) (x i)) = 0) (j : Fin k)
  : matrix_apply (M j) (x j) = 0.
Lemma lin_indep_concat {n k : nat} (r : Fin k -> nat)
  (bs : forall i, Fin (r i) -> fvec (R := F) n)
  (hb : forall i, lin_indep (R := F) (bs i))
  (hz : forall v : Fin k -> fvec (R := F) n, (forall i, span (R := F) (bs i) (v i))
        -> sum_fin k v = 0 -> forall i, v i = 0)
  : lin_indep (R := F) (fam_concat k r bs).
Theorem rank_sum_ge {n k : nat} (B : matrix (R := F) n n) (M : Fin k -> matrix n n)
  (h : forall u v, sum_fin k (fun i => M i u v) = B u v)
  (hi : forall i, matrix_mult (M i) (M i) = M i)
  (hc : forall i j, i <> j -> forall u v, matrix_mult (M i) (M j) u v = 0)
  : (sum_fin k (fun i => matrix_rank (M i)) <= matrix_rank B)%nat.
Theorem rank_sum_orthogonal {n k : nat} (B : matrix (R := F) n n) (M : Fin k -> matrix n n)
  (h : forall u v, sum_fin k (fun i => M i u v) = B u v)
  (hi : forall i, matrix_mult (M i) (M i) = M i)
  (hc : forall i j, i <> j -> forall u v, matrix_mult (M i) (M j) u v = 0)
  : matrix_rank B = sum_fin k (fun i => matrix_rank (M i)).
Proof. exact (leq_antisym (rank_sum_le B M h) (rank_sum_ge B M h hi hc)). Qed.
```

L6–L8, F1–F3, for `Statistics/CochranRank`, over `` `{Funext} `` with
`R_decpaths` a local instance, `A : Fin k -> matrix n n`, `M` with
`hsum : forall u v, sum_fin k (fun i => A i u v) = M u v` and
`hs : forall i, matrix_symmetric (A i)`:

```coq
Theorem cochran_rank_sum (hi : forall i, idempotent (A i))
  (hc : forall i j, i <> j -> forall u v, matrix_mult (A i) (A j) u v = 0)
  : matrix_rank M = sum_fin k (fun i => matrix_rank (A i)).
Proof. exact (rank_sum_orthogonal M A hsum hi hc). Qed.
Lemma symmetric_sum_fin : matrix_symmetric M.
Theorem cochran_rank_sum_idempotent (hMi : idempotent M) (hi : forall i, idempotent (A i))
  : matrix_rank M = sum_fin k (fun i => matrix_rank (A i)).
Proof. exact (cochran_rank_sum hi (cochran_orthogonal A M hsum hs hi symmetric_sum_fin hMi)). Qed.
Theorem cochran_rank_sum_orthogonal (hMi : idempotent M)
  (hc : forall i j, i <> j -> forall u v, matrix_mult (A i) (A j) u v = 0)
  : matrix_rank M = sum_fin k (fun i => matrix_rank (A i)).
Proof. exact (cochran_rank_sum (cochran_idempotent_terms A M hsum hs hMi hc) hc). Qed.
```

Tests. One typechecked test is `rank_sum_orthogonal_empty` (the empty
family, `rank 0 = 0`), a weak test. `matrix_rank` over `R` does not
compute (`R_decpaths` uses excluded middle), so the real test was by
hand: `I₂ = E₁₁ + E₂₂`, with `E₁₁`, `E₂₂` idempotent and `E₁₁E₂₂ = 0`,
gives `rank I₂ = 2 = 1 + 1`; and `(b)` alone does not suffice:
`E₁₁ + E₁₁` has rank 1, not 2.

**Already in Quince.** `LinearAlgebra/RankSum` (`rank_sum_le`,
`fam_concat`, `matrix_apply_sum`, `idempotent_of_rank`);
`LinearAlgebra/RankNullity` (`matrix_rank`); `LinearAlgebra/Dimension`
(`lin_indep_le_span`); `LinearAlgebra/VectorSpace` (`lin_indep`, `span`);
`Statistics/Cochran` (`cochran_orthogonal`, `cochran_idempotent_sum`,
`cochran_idempotent_terms`); `Statistics/CochranRank` (`cochran_rank`);
`LinearAlgebra/SymmetricIdempotent` (`idempotent`). Nothing is
blocked.

**Obstacles.** None classical: the argument is linear algebra over a
decidable field. Rank sums are `nat` `sum_fin`s under local `Plus nat`
and `Zero nat` instances (as in `RankSum`; `pitfalls.md`, Notations).

**Split.** One session: L1–L5 added to `LinearAlgebra/RankSum`, L6–L8 to
`Statistics/CochranRank`. Gentle, Theorems 5.11–5.12, pp. 431–432.

**Checked against.** Gentle, pp. 431–432 (rendered pages). The Quince
declarations named were found by `git grep` at `ff165b0d`; the statements
typecheck at `2c4ebfcd`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## The normal family (d3d2c)

A short hint: Durrett's proof of Theorem 2.1.8 (p. 47) is complete and
three lines long, and its two ingredients are present or one lemma
away: Theorem 2.1.7 is `IndependentGenerated.mutual_generated`, and
Exercise 1.3.1 (p. 17) is L3 below, proved when typechecked.

**Statements.** Durrett, Theorem 2.1.8, p. 47: `X₁, …, X_n` are
independent if `P(X₁ ≤ x₁, …, X_n ≤ x_n) = Π P(Xᵢ ≤ xᵢ)` for all
`x₁, …, x_n ∈ (−∞, ∞]`. Quince's independence is of sequences, over
every finite selection (`MutuallyIndependent`); Durrett's `xᵢ = ∞` is an
index left out of the selection. F1 (L4): the factorisation over every
selection and real levels gives `IndependentRVSeq`. F2 (L6): for the
first `n` variables, the full products at real levels suffice, a
stronger form than Durrett's, by letting `xᵢ → ∞`
(`MeasureContinuity.measure_continuous_below`). L7 is F2 for every `n`.

**Lemmas in build order** (section over
`` `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} ``, a probability
space `P`, `f : nat -> X -> R` with `hm`).

```coq
Definition ray_event {X : Type} (f : X -> R) (U : X -> HProp) : Type
  := (U = ⊤) + {t : R & U = preimage f (ray_le t)}.
Global Instance ispisystem_ray_event (k : nat) : IsPiSystem (ray_event (f k)).
Lemma measurable_ray_event (k : nat) (U : X -> HProp) (c : ray_event (f k) U) : is_measurable U.
Lemma generated_ray_preimage (k : nat) (A : R -> HProp) (mA : is_measurable A)
  : measurable_generated (ray_event (f k)) (preimage (f k) A).
Proof.
  pose proof (@measurable_real_of_le _ _ X (measurable_generated (ray_event (f k)))
                (issigmaalgebra_generated _) (f k)
                (fun t => generated_base _ _ (inr (t; idpath)))) as m.
  exact (m A mA).
Qed.
Theorem independent_of_rays
  (h : forall t : nat -> R, MutuallyIndependent P (fun k => preimage (f k) (ray_le (t k))))
  : IndependentRVSeq P f.
Lemma rays_selection_of_prefix (n : nat)
  (h : forall t : nat -> R,
      P (sel_inter (fun k => preimage (f k) (ray_le (t k))) (fun _ => true) n)
      = sel_prod (fun k => P (preimage (f k) (ray_le (t k)))) (fun _ => true) n)
  (t : nat -> R) (s : nat -> Bool)
  : P (sel_inter (fun k => preimage (f k) (ray_le (t k))) s n)
    = sel_prod (fun k => P (preimage (f k) (ray_le (t k)))) s n.
Theorem independent_prefix_of_cdf (n : nat)
  (h : forall t : nat -> R,
      P (sel_inter (fun k => preimage (f k) (ray_le (t k))) (fun _ => true) n)
      = sel_prod (fun k => P (preimage (f k) (ray_le (t k)))) (fun _ => true) n)
  (A : nat -> R -> HProp) (mA : forall k, is_measurable (A k)) (s : nat -> Bool)
  : P (sel_inter (fun k => preimage (f k) (A k)) s n)
    = sel_prod (fun k => P (preimage (f k) (A k))) s n.
Theorem independent_of_cdf
  (h : forall (t : nat -> R) (n : nat),
      P (sel_inter (fun k => preimage (f k) (ray_le (t k))) (fun _ => true) n)
      = sel_prod (fun k => P (preimage (f k) (ray_le (t k)))) (fun _ => true) n)
  : IndependentRVSeq P f.
Proof. intros A mA s n. exact (independent_prefix_of_cdf n (fun t => h t n) A mA s). Qed.
```

L1 is `{f ≤ s} ∩ {f ≤ t} = {f ≤ min s t}` and `⊤ ∩ U = U`; L2 is
`borel_ray_le` through `hm`; L4 applies `mutual_generated` with
`C k = ray_event (f k)` and, for a family drawn from the `C k`, moves
each `⊤` out of the selection; L5 takes `t k → ∞` at the unselected
`k < n` one at a time, by continuity from below; L6 applies
`mutual_generated` to `C k = ray_event (f k)` for `k < n` and to
`(= ⊤)` beyond. The converse, a test that builds:

```coq
Example rays_of_independent `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}
  (P : (X -> HProp) -> R) (f : nat -> X -> R) (h : IndependentRVSeq P f) (t : nat -> R)
  : MutuallyIndependent P (fun k => preimage (f k) (ray_le (t k)))
  := h (fun k => ray_le (t k)) (fun k => borel_ray_le (t k)).
```

**Already in Quince.** `Probability/IndependentGenerated`
(`mutual_generated`: π-systems holding `⊤`, Durrett's Theorem 2.1.7);
`Probability/Independence` (`MutuallyIndependent`, `IndependentRVSeq`);
`Probability/FiniteSelection` (`sel_inter`, `sel_prod`); `Measure/Borel`
(`ray_le`, `borel_ray_le`); `Measure/MeasurableReal`
(`measurable_real_of_le`); `Measure/MeasureContinuity`
(`measure_continuous_below`).

**Relation to section 6's Independence (d).** That row states Durrett's
Theorems 2.1.8 and 2.1.11; its first half is this row's statement. Build
Theorem 2.1.8 once, in `Probability/` (for example
`Probability/IndependentRays`), and have the other row cite it. This row
should go first: its prerequisite is present, its statements typecheck
here, and it is one session; Independence (d)'s other half, Theorem
2.1.11 (the joint law is `μ₁ × ⋯ × μ_n` on `Rⁿ`), uses Durrett's π-λ
argument directly (p. 48) and does not need Theorem 2.1.8. Once this
row lands, Independence (d) shrinks to Theorem 2.1.11.

**Obstacles.** `ExcludedMiddle` and `HasTrChoice 0 nat` are those of
`mutual_generated`. The generated σ-algebra of L3 is at the universe of
`mutual_generated`'s `measurable_generated`; the entry "Generated
σ-algebras" of `pitfalls.md`, Universes: measures and σ-algebras,
applies if L3 is stated inside a proof instead of as its own lemma.

**Split.** One session, `Probability/IndependentRays`; Durrett, Theorem
2.1.8, p. 47, Exercise 1.3.1, p. 17, and Theorem 2.1.7, p. 46.

**Checked against.** Durrett, p. 47 (rendered pages), pp. 17, 46, 48 (page
text). The Quince declarations named were found by `git grep` at `ff165b0d`;
the statements typecheck at `2c4ebfcd`, with their proofs `Admitted` unless
a proof is shown, in a scratch file outside the repository.

## The normal family (d4a3)

**Statements.** Gentle, (1.129), p. 59: for independent `X`, `Y` with
PDFs `f_X`, `f_Y`, the product `U = XY` has the PDF
`f_U(u) = ∫_{−∞}^{∞} f_X(u/v) f_Y(v) v⁻¹ dv`. F1: for `f_Y = 0` on
`(−∞, 0]`, as printed. F2: for `Y` of either sign, with `|v|⁻¹` in place
of `v⁻¹` (see Faults).

**Route.**

1. F1 (L1–L2): `XY = X / (1/Y)` everywhere, since `/0 = 0` makes
   `/ / y = y` for every `y` (L0). So F1 is
   `QuotientMap.quotient_map_law` at `g v = 1/v`, which is positive on
   `(0, ∞)`, and its density `∫ f_X(u · (1/v)) f_Y(v) (1/v) dv` is
   Gentle's, by `idpath` (`rv_mult_dens_e_quot`). L1 was proved from
   L0 in four lines. A session can follow it (the template
   is Quince's, not Gentle's).
2. F2 (L3): the route of (d4a2), (1.130) for `Y` of either sign: the
   section `{x : x v ∈ B}` dilates by `v ≠ 0` with factor `|v|`
   (`IntegralDilate.lintegral_undilate`), and `{Y = 0}` has measure 0.
   Prove F2 with (d4a2), in the same file: one signed lemma for
   `X / g(Y)` gives both at `g v = v` and `g v = 1/v`.

**Lemmas in build order**.

L0: `/ / y = y` for every real `y`.

```coq
Lemma Rinv_involutive `{ExcludedMiddle} (y : R) : / / y = y.
```

L1–L2, F1, in a section over `` `{Univalence} `{ExcludedMiddle}
`{HasTrChoice 0 nat} ``, a probability space `P`, measurable `X Y` with
`hi : IndependentRV P X Y`, measurable `fX fY`,
`mip : IsMeasurableMap (fun p : R * R => / fst p)`,
`mXp : IsMeasurableMap (fun p : R * R => fX (/ fst p * snd p))`, `hfX`,
`hfY` non-negative, `hY0 : forall v, v ≤ 0 -> fY v = 0`, and the laws
`lX`, `lY`:

```coq
Definition rv_mult_dens_e (u : R) : ennreal
  := lintegral lebesgue (fun v => of_real (fX (u / v) * fY v * / v)).
Example rv_mult_dens_e_quot (u : R) : rv_mult_dens_e u = quot_map_dens_e Rinv fX fY u
  := idpath.
Theorem rv_mult_law (B : R -> HProp) (mB : is_measurable B)
  : pmeasure P (preimage (fun x => X x * Y x) B)
    = lintegral lebesgue (fun u => of_real (rind B u) * rv_mult_dens_e u).
Proof.
  assert (mi : IsMeasurableMap Rinv) by exact (measurable_real_inv (fun v : R => v)).
  refine (_ @ quotient_map_law P X Y hi Rinv (fun v hv => Rinv_pos v hv) mip fX fY mXp hfX hfY hY0
                lX lY B mB).
  apply (ap (pmeasure P)). apply path_forall; intros x. unfold preimage. apply (ap B).
  exact (ap (fun t => X x * t) (Rinv_involutive (Y x))^).
Qed.
Corollary rv_mult_density (q : R -> R) (hq : forall u, rv_mult_dens_e u = of_real (q u))
  (B : R -> HProp) (mB : is_measurable B)
  : pmeasure P (preimage (fun x => X x * Y x) B) = with_density lebesgue q B.
```

L3, F2, the same section without `hY0` and `mip`:

```coq
Definition rv_mult_dens_abs_e (u : R) : ennreal
  := lintegral lebesgue (fun v => of_real (fX (u / v) * fY v * / Rabs v)).
Theorem rv_mult_law_abs (B : R -> HProp) (mB : is_measurable B)
  : pmeasure P (preimage (fun x => X x * Y x) B)
    = lintegral lebesgue (fun u => of_real (rind B u) * rv_mult_dens_abs_e u).
```

Tests. `rv_mult_dens_e_quot` is `idpath`. Numerically
(`logs/numcheck.out`): for independent `Exp(1)` variables,
`∫_0^1 f_U = P(XY ≤ 1) = 0.72026823…` both by F1's density and by
`∫ (1 − e^{−1/y}) e^{−y} dy`.

**Already in Quince.** `Probability/QuotientMap` (`quotient_map_law`,
`quotient_map_density`, `quot_map_dens_e`); `Probability/QuotientDensity`
(`quotient_law`, `section_quotient`); `Measure/MeasurableInverse`
(`measurable_real_inv`); `Reals/Axioms` (`Rinv_0`); `Reals/Archimedean`
(`Rinv_involutive_pos`, the positive case of L0);
`Measure/IntegralDilate` (`lintegral_undilate`).

**Obstacles.** L0 needs the case split `y = 0` or not, so
`ExcludedMiddle` (or `R_decpaths`). `mXp` is a hypothesis of its own, as
in `QuotientMap` (`pitfalls.md`, Universes: measures and σ-algebras,
"Integrals and choice on `R`"). F2 is blocked on, or built with, (d4a2).

**Split.** (d4a3a) L0–L2, one small file in `Probability/`; Gentle
(1.129), p. 59. (d4a3b) L3, with (d4a2); Gentle (1.129), p. 59, and
(1.130), p. 60.

**Faults in the source.** Gentle's (1.129), p. 59, has `v⁻¹`, which is
negative for `v < 0`; for `Y` of either sign the factor is `|v|⁻¹`.
Numerical check: `X` uniform on `(0, 1)`, `Y` uniform on `(−1, 0)`,
`u = −1/2`: the printed integral is `−ln 2`, the one with `|v|⁻¹` is
`ln 2`, the true density `−ln|u|`. The same holds for (1.130) with `v`,
which `QuotientDensity`'s header already records.

**Checked against.** Gentle, pp. 59–60 (rendered pages). The Quince
declarations named were found by `git grep` at `ff165b0d`; the statements
typecheck at `2c4ebfcd`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## The normal family (d4e)

**Statements.** Gentle, Table A.3, p. 841, read on the rendered page:

- F1, noncentral t, `ν ∈ R₊`, `λ ∈ R`: PDF
  `ν^{ν/2} e^{−λ²/2} / (Γ(ν/2) π^{1/2}) (ν + y²)^{−(ν+1)/2}
  Σ_{k≥0} Γ((ν+k+1)/2) ((λy)ᵏ/k!) (2/(ν + y²))^{k/2}`; mean
  `λ (ν/2)^{1/2} Γ((ν−1)/2)/Γ(ν/2)` for `ν > 1`; variance
  `ν/(ν−2) (1 + λ²) − (ν/2) λ² (Γ((ν−1)/2)/Γ(ν/2))²` for `ν > 2`.
- F2, noncentral F, `ν₁, ν₂, λ ∈ R₊`: PDF
  `(ν₁/ν₂)^{ν₁/2} e^{−λ/2} y^{ν₁/2−1} (ν₂/(ν₂ + ν₁y))^{ν₁/2+ν₂/2}
  Σ_{k≥0} ((λ/2)ᵏ Γ(ν₂ + ν₁ + k) / (Γ(ν₂) Γ(ν₁ + k) k!)) (ν₁/ν₂)ᵏ yᵏ
  (ν₂/(ν₂ + ν₁y))ᵏ` on `y > 0`, as printed (see Faults); mean
  `ν₂(ν₁ + λ)/(ν₁(ν₂ − 2))` for `ν₂ > 2`; variance
  `2 (ν₂/ν₁)² ((ν₁ + λ)² + (ν₁ + 2λ)(ν₂ − 2)) / ((ν₂ − 2)² (ν₂ − 4))` for
  `ν₂ > 4`.
- F3, Wishart, `d = 1, 2, …`, `ν > d − 1`, `Σ ≻ 0`: PDF
  `|W|^{(ν−d−1)/2} / (2^{νd/2} |Σ|^{ν/2} Γ_d(ν/2)) exp(−trace(Σ⁻¹W))` on
  `W ≻ 0`, as printed (see Faults); mean `νΣ`; covariance
  `Cov(W_{ij}, W_{kl}) = ν(σ_{ik}σ_{jl} + σ_{il}σ_{jk})`.

Table A.3 defines none of the three as a law of normal variables. The
hint uses the usual constructions (from memory): the noncentral t is the
law of `(Z + λ)/√(V/ν)`, the noncentral F that of `(Y₁/ν₁)/(Y₂/ν₂)` for
independent `Y₁ ~ χ²_{ν₁}(λ)` and `Y₂ ~ χ²_{ν₂}`, the Wishart that of
`Σ_{i<ν} XᵢXᵢᵀ` for independent `Xᵢ ~ N_d(0, Σ)` and natural `ν`. The
numerical checks below confirm the first against the printed density.
Gentle names `Γ_d` the multivariate gamma function on p. 865 ("where α is
a d-vector") and gives no formula; Table A.3 uses it at the scalar
`ν/2`. The usual formula is `Γ_d(a) = π^{d(d−1)/4} Π_{j=1}^{d} Γ(a + (1−j)/2)`
(from memory). The row's "t and F moments are (d4d), the noncentral χ²
variance (d3a2)" is right; the noncentral moments above are this row's.

**Route.**

1. Noncentral t (F1). `Z + λ` has the density `φ(x − λ)`
   (`NormalAffine.normal_affine_at`, or `lintegral_translate`). Then
   `QuotientMap.quotient_map_density` at `g v = √(v/ν)` gives the density
   `w ↦ ∫ φ(w√(v/ν) − λ) f_{χ²_ν}(v) √(v/ν) dv` (L5), exactly as
   `TDensity.t_law` does at `λ = 0`.
2. The series (L2–L3): `φ(ws − λ) = φ(ws) e^{−λ²/2} e^{λws}`; expand
   `e^{λws}`; the `k`-th term integrates against
   `v^{(ν+1)/2−1} e^{−v(1+w²/ν)/2}` to a Gamma integral
   (`GammaLaw.integral_gamma_dens` at shape `(ν+k+1)/2` and
   `TDensity.t_rate`), which gives `Γ((ν+k+1)/2) (2/(1 + w²/ν))^{(ν+k+1)/2}`
   and Gentle's form after collecting powers of `ν`. The terms change
   sign when `λw < 0`, so the exchange of sum and integral needs
   `Σ |terms|` integrable: bound it by the same computation at `|λw|`
   (monotone convergence for the non-negative series,
   `WithDensity.lintegral_sum_range` and a supremum), then dominated
   convergence.
3. Moments of F1 (L7, not typechecked): `E T = λ √ν E V^{−1/2}`,
   `E T² = ν (1 + λ²) E V⁻¹`, with `E V^{−1/2}`, `E V⁻¹` Gamma integrals.
4. Noncentral F (F2): blocked. It needs the density of `χ²_ν(λ)`, which
   is (d3a2), absent; Quince's `nc_chi2` is a measure with no density.
   After (d3a2): `FDensity.gamma_ratio_law` term by term, as the
   noncentral χ² density is a Poisson mixture of χ² densities.
5. Wishart (F3): far target. It needs a density on the cone of positive
   definite matrices (`d(d+1)/2` coordinates), the Jacobian of
   `T ↦ T Tᵀ` on lower triangular `T` (the Bartlett decomposition, from
   memory), or `Γ_d`; none is in Quince. Its mean and covariance need
   only (d2b4)'s L13 and fourth moments of normals.

**Lemmas in build order**.

L1–L4, in a section over `` `{Univalence} `{ExcludedMiddle} ``,
`nu : nat`, `hnu : 0 < INR nu / 2`. The series' term and prefactor
(proposed), QuotientMap's density at `X = Z + λ`, summability, and the
series:

```coq
Lemma nct_shape_pos (k : nat) : 0 < (INR nu + INR k + 1) / 2.
Definition nct_term (lam y : R) (k : nat) : R
  := gamma ((INR nu + INR k + 1) / 2) (nct_shape_pos k) * pow (lam * y) k / Rfact k
     * Rpower (2 / (INR nu + y * y)) (INR k / 2).
Definition nct_pre (lam y : R) : R
  := Rpower (INR nu) (INR nu / 2) * exp (- (lam * lam) / 2) / (gamma (INR nu / 2) hnu * sqrt pi)
     * Rpower (INR nu + y * y) (- ((INR nu + 1) / 2)).
Definition nct_dens_e (lam w : R) : ennreal
  := quot_map_dens_e (fun v => sqrt (v / INR nu)) (fun x => std_normal (x - lam))
       (chi2_dens nu hnu) w.
Example nct_dens_e_zero (w : R)
  : nct_dens_e 0 w
    = lintegral lebesgue (fun v => of_real (std_normal (w * sqrt (v / INR nu) - 0)
                                            * chi2_dens nu hnu v * sqrt (v / INR nu)))
  := idpath.
Lemma nct_term_summable (lam y : R) : {s : R & infinite_sum (nct_term lam y) s}.
Theorem nct_dens_series (lam w s : R) (hs : infinite_sum (nct_term lam w) s)
  : nct_dens_e lam w = of_real (nct_pre lam w * s).
Lemma nct_pre_zero (w : R) : nct_pre 0 w * nct_term 0 w 0 = t_dens nu hnu w.
```

L4 checks the prefactor against `TDensity.t_dens` at `λ = 0`, where only
the term `k = 0` is left. L1 with `Admitted` makes the section's `hnu` an
argument of `nct_term`; proved with `Qed` it does not, and later
statements lose that argument.

L5–L6, F1 (outside a section, as `t_law` is): the law as an integral,
then with the series.

```coq
Theorem nct_law `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {Ω : Type} `{IsSigmaAlgebra Ω}
  (P : (Ω -> HProp) -> R) `{!IsProbabilityMeasure P} (nu : nat) (hnu : 0 < INR nu / 2)
  (Z V : Ω -> R) `{!IsMeasurableMap Z} `{!IsMeasurableMap V} (hi : IndependentRV P Z V)
  (lZ : forall E, is_measurable E -> pmeasure P (preimage Z E) = with_density lebesgue std_normal E)
  (lV : forall E, is_measurable E -> pmeasure P (preimage V E) = with_density lebesgue (chi2_dens nu hnu) E)
  (lam : R) (B : R -> HProp) (mB : is_measurable B)
  : pmeasure P (preimage (fun x => (Z x + lam) / sqrt (V x / INR nu)) B)
    = lintegral lebesgue (fun w => of_real (rind B w) * nct_dens_e nu hnu lam w).
Corollary nct_law_density `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {Ω : Type}
  `{IsSigmaAlgebra Ω} (P : (Ω -> HProp) -> R) `{!IsProbabilityMeasure P} (nu : nat)
  (hnu : 0 < INR nu / 2) (Z V : Ω -> R) `{!IsMeasurableMap Z} `{!IsMeasurableMap V}
  (hi : IndependentRV P Z V)
  (lZ : forall E, is_measurable E -> pmeasure P (preimage Z E) = with_density lebesgue std_normal E)
  (lV : forall E, is_measurable E -> pmeasure P (preimage V E) = with_density lebesgue (chi2_dens nu hnu) E)
  (lam : R) (q : R -> R) (hq : forall w, infinite_sum (nct_term nu hnu lam w) (q w))
  (B : R -> HProp) (mB : is_measurable B)
  : pmeasure P (preimage (fun x => (Z x + lam) / sqrt (V x / INR nu)) B)
    = with_density lebesgue (fun w => nct_pre nu hnu lam w * q w) B.
```

L7, F1's moments, not typechecked (no proposed statement shape for an
expectation of `T` was written; the mean is `expectation P T` with `T`
integrable for `ν > 1`): `E T = λ (ν/2)^{1/2} Γ((ν−1)/2)/Γ(ν/2)` and
`Var T = ν/(ν−2)(1 + λ²) − (ν/2)λ²(Γ((ν−1)/2)/Γ(ν/2))²`.

F2 and F3: mathematical statements only, above; not typechecked,
blocked as the route says.

Tests (`logs/numcheck.out`). The printed noncentral t density, at
`(ν, λ) = (5, 1)` and `(7/2, −3/2)`: mass 1, mean and variance equal to
the table's to 25 digits, and `P(T ≤ 1/2)` by the density equals
`∫ Φ(√(v/ν)/2 − λ) f_{χ²_ν}(v) dv`, the law of `(Z + λ)/√(V/ν)`. The
corrected noncentral F density (Faults) at `(ν₁, ν₂, λ) = (3, 6, 2)`
and `(4, 5, 0)`: mass 1 and the table's mean; at `(3, 7, 2)` the
table's variance. The corrected Wishart density at `d = 1`,
`(ν, σ²) = (3, 2)` and `(5/2, 1)`: mass 1.

**Already in Quince.** `Probability/QuotientMap` (`quotient_map_density`,
`quot_map_dens_e`); `Statistics/TDensity` (`t_dens`, `t_law`,
`t_integrand`, `t_rate`); `Statistics/ChiSquared` (`chi2_dens`);
`Statistics/GammaLaw` (`gamma_dens`, `integral_gamma_dens`);
`Probability/NormalDensity` (`std_normal`); `Probability/NormalAffine`
(`normal_affine_at`); `Analysis/Series` (`infinite_sum`);
`Analysis/TaylorPoly` (`Rfact`); `Measure/WithDensity`
(`lintegral_sum_range`); `Statistics/FDensity` (`gamma_ratio_law`,
`gamma_law_div`, `f_dens`); `Statistics/NoncentralChiSquared`
(`nc_chi2`, a measure without a density). Lacking: a dominated
convergence step for series of integrals in this shape, the noncentral
χ² density (d3a2), densities on matrices, and `Γ_d`.

**Obstacles.**

- Real `ν` in F1 needs (a1b) (χ² for real `ν`); with `chi2_dens` the
  hint states natural `ν`, as `t_law` does.
- F2's ratio: rescale only the numerator, as `FDensity` does; feeding
  `gamma_law_div`'s output into the `Y` slot of `gamma_ratio_law` is a
  universe inconsistency (`pitfalls.md`, Universes: measures and
  σ-algebras, "Integrals and choice on `R`").
- The term-by-term integration in step 2 is the one analytic step with
  no template in Quince; it is classical only through the measure
  theory's `ExcludedMiddle`.

**Split.**

- (d4e1) L1–L6, the noncentral t density; Gentle Table A.3, p. 841; over
  `TDensity` and `QuotientMap`; one or two sessions (the series exchange
  may need its own file).
- (d4e2) L7, the noncentral t moments; Table A.3, p. 841; after (d4e1).
- (d4e3) F2, the noncentral F density and moments; blocked on (d3a2);
  Table A.3, p. 841.
- (d4e4) F3, the Wishart; far target; Table A.3, p. 841, and p. 186 (the
  matrix normal, (d2b4)); needs densities on positive definite matrices
  and `Γ_d`, which Gentle names on p. 865 without a formula.

**Faults in the source.** All in Table A.3, p. 841, checked by numerical
integration (`logs/numcheck.out`):

- Wishart: `exp(−trace(Σ⁻¹W))` should be `exp(−trace(Σ⁻¹W)/2)`. At
  `d = 1` the printed density has mass `2^{−ν/2}` (`0.35355…` at
  `ν = 3`, `σ² = 2`); with `/2` the mass is 1.
- Noncentral F: the coefficient `Γ(ν₂ + ν₁ + k)/(Γ(ν₂) Γ(ν₁ + k))` should
  be `Γ(ν₂/2 + ν₁/2 + k)/(Γ(ν₂/2) Γ(ν₁/2 + k))`. As printed the mass is
  `27.12…` at `(3, 6, 2)` and `32` at `(4, 5, 0)`; corrected it is 1, with
  the table's mean and variance. This is the same misprint as the central
  F row's `Γ(ν₁ + ν₂)` (printed mass 840 at `(3, 5)`), which `FDensity`
  already records.
- The noncentral t row is right as printed.

Elsewhere, not in these rows: Gentle p. 865 prints
`Γ(j + 1/2) = 1 · 2 ⋯ (2j − 1) √π / 2ʲ`; the product is of the odd
numbers, `1 · 3 ⋯ (2j − 1)` (at `j = 2`, `Γ(5/2) = 3√π/4`, while the
printed form gives `6√π/4`).

**Checked against.** Gentle, pp. 841, 865 (rendered pages). The Quince
declarations named were found by `git grep` at `ff165b0d`; the statements
typecheck at `2c4ebfcd`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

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

## Large deviations (a2)

The work read for this hint and the next two: Poisat, *Introduction to
Large Deviations* (lecture notes, Université Paris-Dauphine PSL, dated
December 19, 2025, 21 pages); printed page = PDF page.

Continues "Large deviations". The row is not blocked: (a) is present
(`Statistics/CramerUpper`).

**Statements.** Poisat, *Introduction to Large Deviations* (notes dated
December 19, 2025), with `M(λ) = E e^{λX₁}` and the condition (1.3)
`M(λ) < ∞` for every `λ ∈ R` (p. 3), and `I(a) = sup_λ (aλ - log M(λ))`
(1.5) (p. 3):

- F1. Exercise 2 (p. 3): (1.3) implies `E|X₁|ᵏ < ∞` for every `k ∈ ℕ`.
- F2. Exercise 6 (1) (p. 4): `M` and `log M` are smooth (infinitely
  differentiable).
- F3. Exercise 6 (2) (p. 4): `log M` is convex. Poisat also asks when it
  is strictly convex; the row does not include that.
- F4. Exercise 6 (3) (p. 4) asks whether `I` is always finite, and
  whether it is smooth and convex where finite. The row takes the
  convexity: for `t ∈ [0, 1]` and `I(a₁)`, `I(a₂)` finite,
  `I(t a₁ + (1 - t) a₂) ≤ t I(a₁) + (1 - t) I(a₂)`. That `I` can be
  infinite is (b3)'s F4.

**Route.**

1. F1: `|t|ᵏ ≤ k! (eᵗ + e⁻ᵗ)` (A1; one term of the exponential series
   of `e^{|t|}`), so `E|X|ᵏ ≤ k! (M(1) + M(-1))`. `Analysis/ExpPolyDecay.exp_ge_pow`
   gives the same with the constant `kᵏ` in place of `k!`, which is
   enough.
2. The `k`-th derivative: `M⁽ᵏ⁾(λ) = E[Xᵏ e^{λX}]` (A5, A9), by
   `derivable_integral` with `δ = 1`: for `|μ - λ| < 1`,
   `|x|^{k+1} e^{μx} ≤ (k+1)! (eˣ + e⁻ˣ)(e^{(λ+1)x} + e^{(λ-1)x})`,
   a sum of four exponentials integrable by (1.3).
3. Smoothness (F2): a function with a tower of derivatives `D k`,
   `D(k)' = D(k+1)`, is `Cᵏ` for every `k` (A3); `log M` is smooth
   because `M > 0` (A4: smooth functions are closed under products and
   `1/f` for `f > 0`, by induction on `k`, the Leibniz rule).
4. F3 by Hölder (A11): with exponents `1/t` and `1/(1 - t)`,
   `M(tλ + (1-t)μ) ≤ M(λ)ᵗ M(μ)^{1-t}`; take logarithms (A12); the
   end points `t = 0, 1` are equalities. A second route is
   `convex_of_second_nonneg` with (b2b)'s B1–B3.
5. F4: each point `aλ - log M(λ)` of the rate set is affine in `a`, so
   a point of `rate_set (t a₁ + (1 - t) a₂)` is at most
   `t I(a₁) + (1 - t) I(a₂)` (A13); the least upper bound follows.

**Lemmas in build order.**

```coq
(* A1 *)
Lemma abs_pow_le_exp (k : nat) (t : R) : pow (Rabs t) k ≤ Rfact k * (exp t + exp (- t)).
(* A2, proposed: Cᵏ and smooth functions on the line, as a tower of derivatives *)
Fixpoint IsCkLine (k : nat) (f : R -> R) : Type
  := match k with
     | O => forall x, continuity_pt f x
     | S k' => merely {f' : R -> R & prod (forall x, derivable_pt_lim f x (f' x)) (IsCkLine k' f')}
     end.
Definition IsSmoothLine (f : R -> R) : Type := forall k, IsCkLine k f.
(* test, with its proof *)
Example isckline_one (f : R -> R)
  : IsCkLine 1 f = merely {f' : R -> R & prod (forall x, derivable_pt_lim f x (f' x))
                                              (forall x, continuity_pt f' x)}
  := idpath.
(* A3 *)
Lemma smooth_line_tower (D : nat -> R -> R)
  (hD : forall k x, derivable_pt_lim (D k) x (D (S k) x))
  : IsSmoothLine (D 0%nat).
(* A4 *)
Lemma smooth_line_ln (f : R -> R) (hpos : forall x, 0 < f x) (hf : IsSmoothLine f)
  : IsSmoothLine (fun x => ln (f x)).
(* A5, proposed: the k-th derivative of the moment generating function *)
Definition mgf_deriv `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X}
  (P : (X -> HProp) -> R) (g : X -> R) (k : nat) (lam : R) : R
  := expectation P (fun x => pow (g x) k * exp (lam * g x)).

(* over `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}
   (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P} (g : X -> R) `{!IsMeasurableMap g}
   (hexp : forall lam, IsIntegrable (pmeasure P) (fun x => exp (lam * g x))) *)
(* test, with its proof *)
Example mgf_deriv_zeroth (lam : R)
  : mgf_deriv P g 0 lam = expectation P (fun x => 1 * exp (lam * g x))
  := idpath.
(* A6: F1 *)
Theorem integrable_abs_pow (k : nat) : IsIntegrable (pmeasure P) (fun x => pow (Rabs (g x)) k).
(* A7 *)
Lemma integrable_pow_exp (k : nat) (lam : R)
  : IsIntegrable (pmeasure P) (fun x => pow (g x) k * exp (lam * g x)).
(* A8 *)
Lemma mgf_deriv_zeroth_mgf (lam : R) : mgf_deriv P g 0 lam = mgf P g lam.
(* A9 *)
Theorem mgf_deriv_derivable `{HasTrChoice 0 nat} (k : nat) (lam : R)
  : derivable_pt_lim (mgf_deriv P g k) lam (mgf_deriv P g (S k) lam).
(* A10: F2 *)
Theorem mgf_smooth `{HasTrChoice 0 nat} : IsSmoothLine (mgf P g).
Theorem ln_mgf_smooth `{HasTrChoice 0 nat} : IsSmoothLine (fun lam => ln (mgf P g lam)).
(* A11 *)
Lemma mgf_holder (lam mu t : R) (h0 : 0 ≤ t) (h1 : t ≤ 1)
  : mgf P g (t * lam + (1 - t) * mu) ≤ exp (t * ln (mgf P g lam) + (1 - t) * ln (mgf P g mu)).
(* A12: F3 *)
Theorem ln_mgf_convex : IsConvexOn ⊤ (fun lam => ln (mgf P g lam)).
(* A13: F4 *)
Lemma rate_set_convex_bound (a1 a2 t I1 I2 : R) (h0 : 0 ≤ t) (h1 : t ≤ 1)
  (b1 : forall s, rate_set P g a1 s -> s ≤ I1) (b2 : forall s, rate_set P g a2 s -> s ≤ I2)
  : forall s, rate_set P g (t * a1 + (1 - t) * a2) s -> s ≤ t * I1 + (1 - t) * I2.
Theorem rate_convex (a1 a2 t I1 I2 I : R) (h0 : 0 ≤ t) (h1 : t ≤ 1)
  (hI1 : is_lub (rate_set P g a1) I1) (hI2 : is_lub (rate_set P g a2) I2)
  (hI : is_lub (rate_set P g (t * a1 + (1 - t) * a2)) I)
  : I ≤ t * I1 + (1 - t) * I2.
```

A1 was tested at `k = 0` (`1 ≤ 2`) by hand. The finite case of F4 is
the hypothesis `hI` (a least upper bound exists); A13 shows it exists
whenever `I1` and `I2` do, by completeness.

**Already in Quince.** `Statistics/CramerUpper` (`mgf`, `rate_set`,
`mgf_zero`, `mgf_pos`, `integrable_of_exp`);
`Statistics/TiltedMean.integrable_mul_exp` (A7 at `k = 1`);
`Analysis/Exp.abs_le_exp_plus_exp_neg` (A1 at `k = 1`),
`Analysis/ExpBounds.square_le_exp` (`t² ≤ 4(eᵗ + e⁻ᵗ)`),
`Analysis/ExpPolyDecay.exp_ge_pow`;
`Measure/DerivableIntegral.derivable_integral` (derivative under the
integral, with a dominating integrable `g` on `|s - θ| < δ`);
`Measure/Holder.holder` (in `lp_norm` form, `power` exponents);
`Analysis/LnDerivative.derivable_pt_lim_ln_comp`;
`Optimization/SecondDerivative.convex_of_second_nonneg`;
`Analysis/ConvexFunction.IsConvexOn`; `Reals/Completeness.is_lub`.
Quince has no notion of a `Cᵏ` or smooth function on the line (no
match for a `Cᵏ` predicate at `2c4ebfcd`), so A2–A4 are new.

**Obstacles.**

- `derivable_integral` takes `HasTrChoice 0 nat`; A9 and A10 inherit
  it.
- A2's `merely`: derivatives are unique, so the truncation could be
  dropped by unique choice; keep it if the session prefers not to
  prove uniqueness of `derivable_pt_lim` limits first.
- `ln` stays on positive arguments through `mgf_pos`.
- Hölder in Quince is stated with `lp_norm` and `power`; A11 states
  the bound with `exp (t ln M)`, equal to `power M t` for `M > 0`
  (`Analysis/RealPower`).

**Split.**

- (a2 x1) A1, A6, A7, A11–A13: F1, F3, F4. One or two files
  (`Statistics/MgfMoments`, `Statistics/RateConvex`). Locators: Poisat
  Exercise 2, p. 3; Exercise 6 (2), (3), p. 4; (1.3), (1.5), p. 3.
- (a2 x2) A2–A5, A8–A10: F2. Two files (`Analysis/SmoothLine` for
  A2–A4, `Statistics/MgfSmooth` for A5, A8–A10). Locator: Exercise 6
  (1), p. 4.

**Checked against.** Poisat, pp. 3–4 (rendered pages). The Quince
declarations named were found by `git grep` at `ff165b0d`; the statements
typecheck at `2c4ebfcd`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## Large deviations (b2b)

Continues "Large deviations". The row is not blocked: (b2) is present
(`Statistics/TiltedMean`, `CramerRate`). Its first part uses A9 of
"Large deviations (a2)" at `k = 0, 1`.

**Statements.** Poisat (notes dated December 19, 2025):

- F1. Proof of Theorem 1.1, lower bound, step (1) (p. 3): `M` and
  `log M` are twice differentiable on `R`, and for every `λ`,
  `E_λ(X₁) = (log M)'(λ)` and `V_λ(X₁) = (log M)''(λ)`, where `P_λ` is
  the tilted law (1.6) (p. 3), `P_λ(X₁ ∈ A) = E(e^{λX₁} 1_{X₁ ∈ A}) / M(λ)`.
  Quince has no tilted measure: `E_λ X₁` is `tilted_mean P g λ` and
  `V_λ(X₁)` is `tilted_spread P g λ (tilted_mean P g λ)`, both
  expectations under `P` divided by `M(λ)`.
- F2. Exercise 7 (1), (1.8) (p. 4): for non-increasing `f, g : R → R`
  and a real random variable `Z`, `E(f(Z)g(Z)) ≥ E(f(Z))E(g(Z))`,
  "provided that the three expectations are well-defined". This hint
  writes `u`, `v` for Poisat's `f`, `g` and reads "well-defined" as
  integrable.
- F3. Exercise 7 (2) (p. 4): for every `λ > 0` and `x ∈ R`,
  `P_λ(X₁ ≤ x) ≤ P(X₁ ≤ x)`. This hint states it multiplied by `M(λ)`,
  for `λ ≥ 0` (at `λ = 0` it is an equality).
- F4. Poisat's question "What if λ < 0?" (p. 4): the inequality
  reverses. This answer is this hint's.

**Route.**

1. B1: `(log M)' = M'/M` (`derivable_pt_lim_ln_comp`, `mgf_pos`), and
   `M'(λ) = E[X e^{λX}]` (A9 at `k = 0`), so `(log M)'` is
   `tilted_mean`.
2. B2: the quotient rule with A9 at `k = 1` gives
   `(M'/M)' = M''/M - (M'/M)²`, and expanding the square,
   `E[e^{λX}(X - m)²] = M'' - 2m M' + m² M` with `m = M'/M`, equals
   `M(λ)` times `tilted_spread λ m`.
3. B3: `tilted_spread ≥ 0` (non-negative integrand, `M > 0`). Steps
   1–3 give F1.
4. F2 by Poisat's replica hint: on `P ⊗ P` (`prod_measure`), with
   `Z₁`, `Z₂` the two coordinates, `0 ≤ (u(Z₁) - u(Z₂))(v(Z₁) - v(Z₂))`
   pointwise (B5); integrating gives `2E[uv] - 2E[u]E[v] ≥ 0`, where the
   cross term `E[u(Z₁)v(Z₂)] = E[u]E[v]` is Fubini (`fubini_l`).
5. F3 without F2: with `p = P(X ≤ t)` and `λ ≥ 0`,
   `E[e^{λX}1{X ≤ t}] ≤ e^{λt} p` and `E[e^{λX}1{X > t}] ≥ e^{λt}(1 - p)`;
   so `(1 - p) E[e^{λX}1{X ≤ t}] ≤ p E[e^{λX}1{X > t}]`, and adding
   `p E[e^{λX}1{X ≤ t}]` to both sides gives B6. The same with the
   inequalities reversed gives B7 for `λ ≤ 0`. (Or F2 with
   `u = 1_{(-∞, t]}` and `v = -e^{λ·}`.)

**Lemmas in build order.**

```coq
(* over the (a2) context, with g the observation *)
(* B1 *)
Theorem ln_mgf_derivable `{HasTrChoice 0 nat} (lam : R)
  : derivable_pt_lim (fun l => ln (mgf P g l)) lam (tilted_mean P g lam).
(* B2 *)
Theorem tilted_mean_derivable `{HasTrChoice 0 nat} (lam : R)
  : derivable_pt_lim (tilted_mean P g) lam (tilted_spread P g lam (tilted_mean P g lam)).
(* B3 *)
Lemma tilted_spread_nonneg (lam b : R) : 0 ≤ tilted_spread P g lam b.
(* B6: F3, multiplied by M(λ) *)
Theorem tilted_cdf_le (lam t : R) (hl : 0 ≤ lam)
  : expectation P (fun x => exp (lam * g x) * rind (ray_le t) (g x))
    ≤ mgf P g lam * distribution_function (law P g) t.
(* B7: F4 *)
Theorem tilted_cdf_ge (lam t : R) (hl : lam ≤ 0)
  : mgf P g lam * distribution_function (law P g) t
    ≤ expectation P (fun x => exp (lam * g x) * rind (ray_le t) (g x)).

(* B5: the pointwise step *)
Lemma antitone_cross (u v : R -> R)
  (hu : forall a b, a ≤ b -> u b ≤ u a) (hv : forall a b, a ≤ b -> v b ≤ v a) (y z : R)
  : 0 ≤ (u y - u z) * (v y - v z).
(* B4: F2, Poisat's (1.8) *)
Theorem antitone_correlation `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}
  (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P} (Z : X -> R) (u v : R -> R)
  (hu : forall a b, a ≤ b -> u b ≤ u a) (hv : forall a b, a ≤ b -> v b ≤ v a)
  `{!IsIntegrable (pmeasure P) (fun x => u (Z x))} `{!IsIntegrable (pmeasure P) (fun x => v (Z x))}
  `{!IsIntegrable (pmeasure P) (fun x => u (Z x) * v (Z x))}
  : expectation P (fun x => u (Z x)) * expectation P (fun x => v (Z x))
    ≤ expectation P (fun x => u (Z x) * v (Z x)).
```

B6 was tested by hand on a Bernoulli(`q`) variable at `t = 0`:
`(1 - q) ≤ ((1 - q) + q e^λ)(1 - q)` for `λ ≥ 0`.

**Already in Quince.** `Statistics/TiltedMean` (`tilted_mean`,
`integrable_mul_exp`, `mgf_continuous`, `tilted_mean_continuous`);
`Statistics/CramerTilt` (`tilted_spread`, `integrable_exp_square`);
`Statistics/CramerUpper` (`mgf`, `mgf_pos`);
`Analysis/LnDerivative.derivable_pt_lim_ln_comp`;
`Measure/ProductMeasure.prod_measure`; `Measure/Fubini.fubini_l`;
`Probability/DistributionFunction.distribution_function`;
`Measure/Borel.ray_le`. Quince lacks the derivative of `M` (A9) and
the correlation inequality.

**Obstacles.**

- B4's product step needs `u(Z₁) v(Z₂)` integrable on `P ⊗ P`; it is a
  product of integrable functions of separate coordinates, so Tonelli
  (`lintegral` form of Fubini) gives it. Check `fubini_l`'s hypotheses
  before relying on it; the route of step 5 avoids the product measure
  for F3 and F4.
- The tilted law is not a measure in Quince; B6 and B7 are stated as
  expectations under `P`, as `CramerTilt` does.
- B1 and B2 need A9 (derivative under the integral), so they take
  `HasTrChoice 0 nat`.

**Split.**

- (b2b x1) B1–B3: F1. One file, `Statistics/TiltedDerivative`, after
  (a2) (x2)'s A5 and A9, or with A9 for `k ≤ 1` proved here. Locator:
  Poisat p. 3, lower bound step (1), and (1.6).
- (b2b x2) B4–B7: F2–F4. One file, `Probability/MonotoneCorrelation`
  for B4–B5 and B6–B7 in `Statistics/TiltedDominance`. Locators:
  Exercise 7 (1), (1.8), and (2), p. 4.

**Faults in the source.** None in these statements.

**Checked against.** Poisat, pp. 3–4 (rendered pages). The Quince
declarations named were found by `git grep` at `ff165b0d`; the statements
typecheck at `2c4ebfcd`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## Large deviations (b3)

Continues "Large deviations". The row is not blocked: (a) and (b2) are
present (`cramer_upper_rate`, `cramer_lower_rate`).

**Statements.** Poisat, Theorem 1.1 (p. 3): under (1.3), for all
`a > E(X₁)`, (1.4) `lim_n (1/n) log P(Σ_{1≤i≤n} Xᵢ ≥ an) = -I(a)`,
with (1.5) `I(a) = sup_{λ ∈ R} {aλ - log M(λ)} ∈ [0, ∞]`. Step (3) of
the proof (p. 4) notes that the lower bound may need `a` strictly
below the top of the support of `X₁`'s law. Quince has the two bounds
without logarithms. The row asks for the rest. This hint's forms, with
`p = P(X₁ ≥ a)` and "top" meaning `P(X₁ ≥ c) = 0` for every `c > a`:

- F1. `I(a) ≥ 0` (C0).
- F2. Below the top (some `c > a` with `P(X₁ ≥ c) > 0`) and `E X₁ ≤ a`:
  `(1/n) log P(Sₙ ≥ na) → -I(a)` (C2). `E X₁ ≤ a` is
  `cramer_lower_rate`'s hypothesis, weaker than Poisat's `a > E X₁`.
- F3. At the top with `p > 0`: `P(Sₙ ≥ na) = pⁿ` (C3),
  `I(a) = -log p` (C5), and `(1/n) log P(Sₙ ≥ na) = log p` for every
  `n ≥ 1` (C7).
- F4. At the top with `p = 0`: `I(a) = ∞`, stated as the rate set
  having no upper bound (C6), and `P(Sₙ ≥ na) = 0` for `n ≥ 1` (C3 with
  `p = 0`); Poisat's (1.4) then reads `-∞ = -∞`.

By `ExcludedMiddle` every `a` falls in F2, F3 or F4 (given
`E X₁ ≤ a`); F3 and F4 need no hypothesis on `E X₁`.

**Route.**

1. C0: `λ = 0` gives the point `-ln M(0) = 0` (`mgf_zero`).
2. C1: `P(Sₙ ≥ na) ≥ P(Xₖ ≥ c for all k < n) = P(X₁ ≥ c)ⁿ > 0`, by
   independence (`expectation_block_prod` with indicators).
3. C2: the upper bound `cramer_upper_rate` and C1 give
   `(1/n) ln P ≤ -I`; `cramer_lower_rate` gives `≥ -I - ε` eventually.
4. C3: at the top `X₁ ≤ a` almost surely, so `Sₙ ≥ na` holds exactly
   when every `Xₖ = a`, that is every `Xₖ ≥ a`, up to a null event;
   independence gives `pⁿ`.
5. C4: `e^{-na} M(n) = E e^{n(X₁ - a)}` decreases to `P(X₁ = a) = p`
   (dominated convergence, bounded by `1` almost surely).
6. C5: for every `λ`, `M(λ) ≥ E[e^{λX₁} 1{X₁ ≥ a}] = p e^{λa}`, so
   `aλ - ln M(λ) ≤ -ln p`; and C4 makes the points at `λ = n` tend to
   `-ln p`.
7. C6: if `p = 0`, `X₁ < a` almost surely, `E e^{λ(X₁ - a)} → 0` as
   `λ → ∞`, so `aλ - ln M(λ)` is unbounded.
8. C7 from C3 and `ln(p^{n+1}) = (n+1) ln p`.

**Lemmas in build order.**

```coq
(* over `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}
   (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
   (f : nat -> X -> R) (hm : forall k, IsMeasurableMap (f k))
   (hi : IndependentRVSeq P f) (hlaw : forall k, law P (f k) = law P (f 0%nat))
   (hexp : forall lam, IsIntegrable (pmeasure P) (fun x => exp (lam * f 0%nat x))),
   Local Notation S_ n := (fun x => sum_range (fun k => f k x) n) *)
(* C0: F1 *)
Lemma cramer_rate_nonneg (a I : R) (hI : is_lub (rate_set P (f 0%nat) a) I) : 0 ≤ I.
(* C1 *)
Lemma cramer_prob_pos (a c : R) (hac : a ≤ c) (hp : 0 < P (ge_event (f 0%nat) c)) (n : nat)
  : 0 < P (ge_event (S_ n) (INR n * a)).
(* C2: F2 *)
Theorem cramer_limit (a I : R) (hI : is_lub (rate_set P (f 0%nat) a) I)
  (ha : expectation P (f 0%nat) ≤ a) (c : R) (hac : a < c)
  (hp : 0 < P (ge_event (f 0%nat) c))
  : Un_cv (fun n => ln (P (ge_event (S_ (S n)) (INR (S n) * a))) / INR (S n)) (- I).
(* C3 *)
Theorem cramer_top_prob (a : R) (htop : forall c, a < c -> P (ge_event (f 0%nat) c) = 0)
  (n : nat)
  : P (ge_event (S_ n) (INR n * a)) = pow (P (ge_event (f 0%nat) a)) n.
(* C4 *)
Lemma mgf_top_cv (a : R) (htop : forall c, a < c -> P (ge_event (f 0%nat) c) = 0)
  : Un_cv (fun n => exp (- (INR n * a)) * mgf P (f 0%nat) (INR n)) (P (ge_event (f 0%nat) a)).
(* C5: F3 *)
Theorem cramer_top_rate (a : R) (htop : forall c, a < c -> P (ge_event (f 0%nat) c) = 0)
  (hp : 0 < P (ge_event (f 0%nat) a))
  : is_lub (rate_set P (f 0%nat) a) (- ln (P (ge_event (f 0%nat) a))).
(* C6: F4 *)
Theorem cramer_top_unbounded (a : R) (htop : forall c, a < c -> P (ge_event (f 0%nat) c) = 0)
  (hp : P (ge_event (f 0%nat) a) = 0) (K : R)
  : merely {lam : R & K < a * lam - ln (mgf P (f 0%nat) lam)}.
(* C7: F3, the limit *)
Corollary cramer_top_limit (a : R) (htop : forall c, a < c -> P (ge_event (f 0%nat) c) = 0)
  (hp : 0 < P (ge_event (f 0%nat) a)) (n : nat)
  : ln (P (ge_event (S_ (S n)) (INR (S n) * a))) / INR (S n)
    = ln (P (ge_event (f 0%nat) a)).
```

C5 was tested by hand on Bernoulli(`q`) at `a = 1`: `M(λ) = 1 - q + q e^λ`,
`λ - ln M(λ) = -ln((1 - q)e^{-λ} + q)` increases to `-ln q`.

**Already in Quince.** `Statistics/CramerUpper` (`mgf`, `rate_set`,
`mgf_zero`, `mgf_pos`, `mgf_sum`, `cramer_upper`, `cramer_upper_rate`);
`Statistics/CramerRate.cramer_lower_rate` (`E X ≤ a`, `c` explicit,
eventually `e^{-n(I+ε)} ≤ P(Sₙ ≥ na)`, under `merely`);
`Probability/MarkovIntegral.ge_event`;
`Probability/IndependentBlock.expectation_block_prod`;
`Measure/DominatedConvergence.dominated_convergence`;
`Probability/Independence.IndependentRVSeq`.

**Obstacles.**

- Quince's reals have no `∞`. F4 is the unboundedness of the rate set
  and the vanishing of the probability; `ln 0` is not meaningful and
  is not used. A session could instead define `I` in `ennreal` as a
  supremum; the statements above avoid it.
- `ExcludedMiddle` splits the three cases; each theorem takes its case
  as a hypothesis.
- C2's limit uses `merely {N & …}` from `cramer_lower_rate`; `Un_cv`
  is itself stated with `merely`, so it composes.

**Split.**

- (b3 x1) C0–C2: F1, F2. One file, `Statistics/CramerLimit`. Locator:
  Poisat Theorem 1.1, (1.4), (1.5), p. 3.
- (b3 x2) C3–C7: F3, F4. One file, `Statistics/CramerTop`. Locators:
  Theorem 1.1, p. 3; proof step (3), p. 4.

**Faults in the source.** Poisat p. 3, upper bound step (1), and p. 4,
(1.7): "l.h.s. (1.4)" is used for the probability
`P(Σ Xᵢ ≥ an)`, whereas the left side of (1.4) is the limit of
`(1/n) log` of it; the bounds `e^{-λan}M(λ)ⁿ` and (1.7) are bounds on
the probability. Checked on the rendered p. 3 and the text of p. 4.

**Checked against.** Poisat, pp. 3–4 (rendered pages), p. 4 (page text). The
Quince declarations named were found by `git grep` at `ff165b0d`; the
statements typecheck at `2c4ebfcd`, with their proofs `Admitted` unless a
proof is shown, in a scratch file outside the repository.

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

## The Glivenko–Cantelli theorem (b)

The works read for this hint and the next: Gentle, *Theory of
Statistics* (the author's PDF, © 2000–2025): printed page `p` is PDF
page `p + 18`; cited by printed page. Durrett, *Probability: Theory and
Examples*, 5th edition, version of January 11, 2019, was searched for
the Dvoretzky–Kiefer–Wolfowitz inequality; it does not have it. Massart
(1990) was not available; what is said of it is from memory and marked
so.

A far target. It continues "The Glivenko–Cantelli theorem", whose row
is present (`Statistics/GlivenkoCantelli`), but the stored works do not
prove its statement.

**Statements.**

- F1. Gentle, (1.290) (p. 136): for i.i.d. observations with CDF `F`
  and ECDF `Fₙ` (defined at (1.34), p. 26), and "for any positive z",
  `Pr(sup_x (√n |Fₙ(x, ω) - F(x)|) > z) ≤ 2e^{-2z²}`. Gentle calls it
  the Dvoretzky/Kiefer/Wolfowitz/Massart inequality, attributes a form
  of it to Dvoretzky et al. (1956), and gives no proof: "For a proof of
  the inequality itself, see Massart (1990)."

This hint's typechecked form (D1) uses Quince's `ecdf f n`, the ECDF of
the `n + 1` observations `f 0, …, f n`, so `√n` becomes `√(n + 1)`;
the event `sup_t … > z` is written `∃ t, z < …`, which is the same
event.

**Missing prerequisites.**

- Massart, P. (1990), "The tight constant in the Dvoretzky–Kiefer–
  Wolfowitz inequality", *Annals of Probability* 18 (from memory), is
  not stored. From memory, it proves the bound for continuous `F`, and
  for `e^{-2z²} ≤ 1/2`; when `e^{-2z²} > 1/2` the right side exceeds
  `1` and the bound is trivial. The reduction of a general `F` to the
  uniform case by the quantile transform is standard (from memory).
  Neither point was checked.
- Dvoretzky, Kiefer and Wolfowitz (1956), which gives the bound with
  an unspecified constant, is not stored either; Durrett's 5th edition
  has neither inequality (searched).
- The event in F1 must be measurable. Both `Fₙ` and `F` are
  right-continuous, so the supremum is attained along rationals and
  left limits; a session proves this before F1.

**Reachable now (optional).** A weaker bound follows from
`grid_sandwich` and Hoeffding: at the `m` quantile levels `j/(m+1)`,
`|Fₙ - F| ≤ 1/(m+1) + D` with `D` the largest of the `2m` grid errors
(left and right limits); each error is two-sided Hoeffding for `n + 1`
indicators, so `P(δ + 1/(m+1) < sup |Fₙ - F|) ≤ 4m e^{-2(n+1)δ²}` (D2).
This is not the row; it does not give the constant.

```coq
(* over `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X}
   (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
   (f : nat -> X -> R) (hm : forall k, IsMeasurableMap (f k))
   (hlaw : forall k, law P (f k) = law P (f 0%nat)),
   Local Notation F := (distribution_function (law P (f 0%nat))) *)
(* D1: F1 *)
Theorem dkw_massart (hi : IndependentRVSeq P f) (n : nat) (z : R) (hz : 0 < z)
  : P (fun x => merely {t : R & z < sqrt (INR (S n)) * Rabs (ecdf f n t x - F t)})
    ≤ 2 * exp (- (2 * (z * z))).
(* D2: this hint's weaker bound *)
Theorem dkw_grid (hi : IndependentRVSeq P f) (n m : nat) (delta : R) (hd : 0 ≤ delta)
  : P (fun x => merely {t : R & delta + / INR (S m) < Rabs (ecdf f n t x - F t)})
    ≤ 4 * INR m * exp (- (2 * INR (S n) * (delta * delta))).
```

D2 was tested at `m = 0`: the event `δ + 1 < |Fₙ - F|` is empty, and
the bound is `0`.

**Already in Quince.** `Statistics/EmpiricalCDF.ecdf`;
`Statistics/GlivenkoCantelli.grid_sandwich`;
`Probability/DistributionQuantile.quantile_total`;
`Probability/Hoeffding.hoeffding` (one-sided,
`exp(-2t²/hoeffding_width n)`). `Learning/GrowthUniform` has a uniform
bound for VC classes, but `Statistics/` does not import `Learning/`.

**Split.**

- (b x1) D2, optional: one file, `Statistics/DkwGrid`. Locator: none in
  the source; this hint's bound.
- (b x2) D1, after Massart (1990) is stored and read: the measurability
  of the event, the quantile reduction to uniform observations, then
  Massart's argument. Locator: Gentle (1.290), p. 136; the proof's
  locators are to be taken from Massart.

**Checked against.** Gentle, p. 136 (rendered pages), p. 26 (page text);
Durrett, searched. Not read: Massart (1990), DKW inequality with constant 2.
The Quince declarations named were found by `git grep` at `ff165b0d`; the
statements typecheck at `2c4ebfcd`, with their proofs `Admitted` unless a
proof is shown, in a scratch file outside the repository.

## The Glivenko–Cantelli theorem (c)

Continues "The Glivenko–Cantelli theorem". The row is not blocked:
`glivenko_cantelli` is present.

**Statements.**

- F1. Gentle, Theorem 1.72 (p. 138): for i.i.d. `X₁, …, Xₙ` with CDF
  `F ∈ L¹` and ECDF `Fₙ` ((1.34), p. 26), `‖Fₙ(x, ω) - F(x)‖_p → 0`
  with probability one. The norm is Definition 0.1.46, (0.1.78)
  (p. 744), for `p ≥ 1`.
- The proof on p. 138 is a placeholder (checked on the rendered page):
  two lines of asterisks with the notes "use relationship between Lp
  norms" and "add stuff Donsker’s theorem".

This hint's forms (see "Faults in the source" for the hypothesis):

- F2. If `E|X₁| < ∞`, then almost surely `∫ |Fₙ - F| dt → 0`.
- F3. If `E|X₁| < ∞` and `p ≥ 1`, then almost surely
  `‖Fₙ - F‖_p → 0` (Lebesgue measure on `R`).

At `p = 1` the hypothesis is needed: if `E X₁⁺ = ∞`, then
`∫ |Fₙ - F| ≥ ∫_{t ≥ max Xᵢ} (1 - F(t)) dt = ∞` for every `n` (this
hint's reasoning, not Gentle's).

**Route.** What a proof needs: the uniform convergence of
`glivenko_cantelli` on a bounded interval, and control of the tails by
the first moment.

1. `Fₙ(·, x)` and `F` are nondecreasing, so Borel (E1, E2).
2. Tails: `∫_{t ≥ M} (1 - F) ≤ E(X - M + 1)⁺` and
   `∫_{t < -M} F ≤ E(-M - X + 1)⁺`, and the same for `Fₙ` with sample
   averages (E3–E5), by a discrete layer cake: on `[M + j, M + j + 1)`,
   `1 - F(t) ≤ P(X > M + j)`, and `Σ_j 1{X > M + j} ≤ (X - M + 1)⁺`.
   This needs no product measure.
3. On `[-M, M)`, `|Fₙ - F| ≤ sup |Fₙ - F|`; on the tails,
   `|Fₙ - F| ≤ (1 - Fₙ) + (1 - F)` and `≤ Fₙ + F`. So
   `∫ |Fₙ - F| ≤ 2M sup |Fₙ - F| + four tail terms` (E6), and
   `Fₙ - F` is integrable (E6b).
4. The population tail terms tend to `0` as `M → ∞` through `ℕ` (E7,
   dominated convergence).
5. Off one null event: `glivenko_cantelli`, and the strong law
   (`etemadi`) for each of the countably many functions
   `(f k - M + 1)⁺` and `(-M - f k + 1)⁺`, `M ∈ ℕ`. Given `ε`, fix `M`
   with population tails below `ε`, then `n` large (E8).
6. F3: `|Fₙ - F| ≤ 1`, so `|Fₙ - F|^p ≤ |Fₙ - F|` for `p ≥ 1` (E9), and
   `‖·‖_p = (∫ |·|^p)^{1/p} → 0` (E10).

**Lemmas in build order.**

```coq
(* over the (b) context, with (hind : forall i j, i <> j -> IndependentRV P (f i) (f j))
   where stated *)
(* E1 *)
Lemma measurable_of_monotone (h : R -> R) (hh : forall a b, a ≤ b -> h a ≤ h b)
  : IsMeasurableMap h.
(* E2 *)
Lemma measurable_ecdf_level (n : nat) (x : X) : IsMeasurableMap (fun t => ecdf f n t x).
(* E3: the upper tail of F, by a discrete layer cake *)
Lemma upper_tail_le (g : X -> R) `{!IsMeasurableMap g} `{!IsIntegrable (pmeasure P) g} (M : R)
  : lintegral lebesgue (fun t => of_real (rind (fun s => Build_HProp (M ≤ s)) t
                                          * (1 - distribution_function (law P g) t)))
    ≤ of_real (expectation P (fun x => Rmax 0 (g x - M + 1))).
(* E4: and the lower tail *)
Lemma lower_tail_le (g : X -> R) `{!IsMeasurableMap g} `{!IsIntegrable (pmeasure P) g} (M : R)
  : lintegral lebesgue (fun t => of_real (rind (ray_lt (- M)) t
                                          * distribution_function (law P g) t))
    ≤ of_real (expectation P (fun x => Rmax 0 (- M - g x + 1))).
(* E5: the same for the sample, at each outcome *)
Lemma ecdf_upper_tail_le (n : nat) (x : X) (M : R)
  : lintegral lebesgue (fun t => of_real (rind (fun s => Build_HProp (M ≤ s)) t
                                          * (1 - ecdf f n t x)))
    ≤ of_real (sum_range (fun k => Rmax 0 (f k x - M + 1)) (S n) * / INR (S n)).
Lemma ecdf_lower_tail_le (n : nat) (x : X) (M : R)
  : lintegral lebesgue (fun t => of_real (rind (ray_lt (- M)) t * ecdf f n t x))
    ≤ of_real (sum_range (fun k => Rmax 0 (- M - f k x + 1)) (S n) * / INR (S n)).
(* E6: the three-part bound *)
Lemma ecdf_l1_bound `{!IsIntegrable (pmeasure P) (f 0%nat)} (n : nat) (x : X) (M D : R)
  (hM : 0 ≤ M) (hD : forall t, Rabs (ecdf f n t x - F t) ≤ D)
  : lintegral lebesgue (fun t => of_real (Rabs (ecdf f n t x - F t)))
    ≤ of_real (2 * M * D
        + sum_range (fun k => Rmax 0 (f k x - M + 1)) (S n) * / INR (S n)
        + expectation P (fun y => Rmax 0 (f 0%nat y - M + 1))
        + sum_range (fun k => Rmax 0 (- M - f k x + 1)) (S n) * / INR (S n)
        + expectation P (fun y => Rmax 0 (- M - f 0%nat y + 1))).
(* E6b *)
Lemma integrable_ecdf_minus `{!IsIntegrable (pmeasure P) (f 0%nat)} (n : nat) (x : X)
  : IsIntegrable lebesgue (fun t => ecdf f n t x - F t).
(* E7 *)
Lemma tail_mean_cv (g : X -> R) `{!IsMeasurableMap g} `{!IsIntegrable (pmeasure P) g}
  : Un_cv (fun M : nat => expectation P (fun x => Rmax 0 (g x - INR M))) 0.
(* E8: F2, Gentle's Theorem 1.72 at p = 1 *)
Theorem ecdf_l1_cv (hind : forall i j, i <> j -> IndependentRV P (f i) (f j))
  `{!IsIntegrable (pmeasure P) (f 0%nat)}
  : ae (pmeasure P)
      (fun x => Un_cv (fun n => integral lebesgue (fun t => Rabs (ecdf f n t x - F t))) 0).
(* E9 *)
Lemma lp_norm_le_of_bounded (h : R -> R) `{!IsMeasurableMap h} (hb : forall t, Rabs (h t) ≤ 1)
  `{!IsIntegrable lebesgue h} (p : R) (hp : 1 ≤ p)
  : lp_integral lebesgue p h ≤ integral lebesgue (fun t => Rabs (h t)).
(* E10: F3, Gentle's Theorem 1.72 *)
Theorem ecdf_lp_cv (hind : forall i j, i <> j -> IndependentRV P (f i) (f j))
  `{!IsIntegrable (pmeasure P) (f 0%nat)} (p : R) (hp : 1 ≤ p)
  : ae (pmeasure P)
      (fun x => Un_cv (fun n => lp_norm lebesgue p (fun t => ecdf f n t x - F t)) 0).
```

Departures, next to the statements: the observations are pairwise
independent and identically distributed (as `glivenko_cantelli`), not
i.i.d.; `ecdf f n` averages `n + 1` observations; E3–E6 are in
`lintegral` (`ennreal`) form so that no `integral` of a function not
yet known integrable appears; E8 uses `integral` only after E6b. The
`+ 1` in the tails is the cost of the discrete layer cake (step 2);
the exact tails are `E(X - M)⁺` and `E(-M - X)⁺`.

**Already in Quince.** `Statistics/EmpiricalCDF` (`ecdf`, `ecdf_left`,
`sample_freq_cv`); `Statistics/GlivenkoCantelli.glivenko_cantelli`
(pairwise independent, `ae (pmeasure P)`, `merely {M & …}` form);
`Probability/Etemadi.etemadi`; `Probability/ExpSquareTail` (a discrete
layer cake, the model for E3); `Measure/LpIntegrable` (`lp_integral
p f = ∫ power |f| p`, `lp_norm p f = power (lp_integral p f) (/ p)`);
`Measure/DominatedConvergence.dominated_convergence`;
`Probability/DistributionFunction.distribution_function`;
`Probability/DistributionQuantile.ray_lt`. Quince has no lemma that a
monotone function on `R` is Borel (E1).

**Obstacles.**

- E1 under `ExcludedMiddle`: the preimage of `(-∞, c]` under a
  nondecreasing `h` is a ray (open or closed); deciding which needs
  the supremum of `{t | h t ≤ c}` and a case split.
- Step 5 joins countably many null events; `etemadi` returns each as
  data, as in `glivenko_cantelli`, so no choice is needed beyond what
  that proof uses.
- `power b e` is `0` for `b ≤ 0` (`Analysis/RealPower`); at
  `lp_integral = 0` that is the right value, so E10 needs no case
  split, but check continuity of `power · (1/p)` at `0` from the right.

**Split.**

- (c x1) E1–E6b: the bound at each outcome. One file,
  `Statistics/EcdfL1Bound`, with E1 in `Measure/MonotoneMeasurable`.
  Locators: Gentle (1.34), p. 26; Theorem 1.72, p. 138.
- (c x2) E7–E10: F2, F3. One file, `Statistics/EcdfLp`. Locators:
  Theorem 1.72, p. 138; Definition 0.1.46, (0.1.78), p. 744.

**Faults in the source.** Gentle, Theorem 1.72 (p. 138), checked on the
rendered page:

1. The hypothesis `F ∈ L¹` cannot hold for a CDF read literally: `F(x) → 1` as
   `x → ∞`, so `F` is not Lebesgue integrable. The intended hypothesis
   is that `X₁` is integrable, `E|X₁| < ∞` (Gentle defines "integrable
   (or L1 integrable)" for random variables on p. 26).
2. `p` is not stated; Definition 0.1.46 (p. 744) defines the norm for
   `p ≥ 1`.
3. The proof is a placeholder (above).

**Checked against.** Gentle, pp. 138, 744 (rendered pages), p. 26 (page
text). The Quince declarations named were found by `git grep` at `ff165b0d`;
the statements typecheck at `2c4ebfcd`, with their proofs `Admitted` unless
a proof is shown, in a scratch file outside the repository.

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

## Bayesian inference (a2)

The work read: Gentle, *Theory of Statistics* (the author's PDF, ©
2000–2025): printed page `p` is PDF page `p + 18`; cited by printed
page.

Continues "Bayesian inference". The row is not blocked: (a) is present
(`Statistics/Posterior`, `BetaBinomial`, `GammaPoisson`).

**Statements.** Gentle, *Theory of Statistics*:

- F1. (4.22)–(4.23) (p. 337): for the exponential-class likelihood
  `f_{X|θ}(x) = exp((η(θ))ᵀT(x) - ξ(θ)) h(x)` (4.22), the prior
  `f_Θ(θ) = c(μ, Σ) exp(|Σ|(η(θ))ᵀμ - |Σ|ξ(θ))` (4.23) is conjugate.
  Exercise 4.2 (p. 382) asks for the proof. This hint writes the
  hyperparameters as `(a, b) = (|Σ|μ, |Σ|)`, so the prior kernel is
  `exp(η(θ)ᵀa - bξ(θ))`, and one observation `x` updates `(a, b)` to
  `(a + T(x), b + 1)`.
- Table 4.1 (p. 338), with Gentle's `t = Σ xᵢ` (p. 337) and the
  densities of Tables A.1–A.6 (pp. 838–844):
  - F2. Geometric(`π`) with a beta(`α`, `β`) prior; Gentle prints the
    posterior beta(`α + n`, `β - n + t`). With Table A.1's mass
    `π(1 - π)^y`, `y = 0, 1, 2, …` (p. 838), it is beta(`α + n`, `β + t`)
    (fault 1).
  - F3. Normal(`μ`, `σ₀²`) with a normal(`ν`, `τ²`) prior: posterior
    normal(`(νσ₀² + τ²t)/(σ₀² + nτ²)`, `τ²σ₀²/(σ₀² + nτ²)`), as printed.
  - F4. Normal(`μ₀`, `1/θ`) with an inverted gamma(`α`, `β`) prior;
    Gentle prints inverted gamma(`α + n/2`, `(1/β + ½Σ(xᵢ - μ₀)²)⁻¹`),
    which holds when `θ` is the variance, normal(`μ₀`, `θ`) (fault 2).
    The inverted gamma density is Table A.4 (p. 842):
    `(1/(Γ(α)β^α))(1/y)^{α+1} e^{-1/(βy)}`.
  - F5. Uniform(`θ₀`, `θ`) with a Pareto(`α`, `γ`) prior; Gentle prints
    Pareto(`α + n`, `max(γ, x₁, …, xₙ)`), which holds for `θ₀ = 0`
    (fault 3). Pareto density, Table A.6 (p. 843): `αγ^α/y^{α+1}` on
    `[γ, ∞[`.
  - F6. Exponential(`θ`) (density `θ⁻¹e^{-y/θ}`, p. 844) with an
    inverted gamma(`α`, `β`) prior: posterior inverted
    gamma(`α + n`, `(1/β + t)⁻¹`), as printed.

The Bernoulli–beta and Poisson–gamma rows of Table 4.1 are in Quince
(`BetaBinomial`, `GammaPoisson`).

**Route.**

1. Each case is `Posterior.posterior_of_kernel`: write
   `prior(θ) · lik(θ) = c · q(θ)` with `q` the target density, show
   `∫ q = 1` and `c ≠ 0`; `marginal_of_kernel` gives `c` as the
   marginal, so `c ≠ 0` follows from a positive marginal.
2. F1: the kernel identity H4 (`exp` of a sum, `sum_fin` linearity);
   `q` is the normalised kernel at `(a + T(x), b + 1)`, and
   `c = h(x) Z(a + T(x), b + 1)/Z(a, b)` with `Z` the kernel's integral.
   H5 needs `Z(a + T(x), b + 1) > 0`; H6 states conjugacy on the
   hyperparameters with integrable kernel and positive `Z`, assuming
   that set is closed under the update.
3. The normalising integrals: beta (`integral_beta_dens`); normal
   (`NormalDensity.normal_density`, a `Density` built from
   `normal_total`, and `DensityMeasure.dmeasure_top`, which makes its
   `lintegral` equal to `1`);
   inverted gamma by the substitution `u = 1/θ` into the gamma integral
   (`integral_gamma_dens`; `Analysis/SubstitutionOn`, with
   `Analysis/BetaHalfLine` as the model); Pareto by the primitive
   `-(γ/θ)^α`.
4. The likelihoods in closed form, by induction over `prod_range`
   (J2 and the like).
5. F3 by completing the square in `θ`:
   `Σ(xᵢ - θ)²/σ₀² + (θ - ν)²/τ² = (θ - m)²/s² + const`.

**Lemmas in build order.**

```coq
(* over `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {Obs : Type} {d : nat}
   (Theta : R -> HProp) (eta : Fin d -> R -> R) (xi : R -> R) (T : Obs -> Fin d -> R)
   (h : Obs -> R) *)
(* H1, proposed: (4.22) *)
Definition exp_class_lik (x : Obs) (th : R) : R
  := exp (sum_fin d (fun i => eta i th * T x i) - xi th) * h x.
(* H2, proposed: (4.23)'s kernel, with (a, b) = (|Σ|μ, |Σ|) *)
Definition exp_class_kernel (a : Fin d -> R) (b : R) (th : R) : R
  := rind Theta th * exp (sum_fin d (fun i => eta i th * a i) - b * xi th).
(* H3, proposed *)
Definition exp_class_prior (a : Fin d -> R) (b : R) (th : R) : R
  := exp_class_kernel a b th / integral lebesgue (exp_class_kernel a b).
(* H4 *)
Lemma exp_class_kernel_lik (a : Fin d -> R) (b : R) (x : Obs) (th : R)
  : exp_class_kernel a b th * exp_class_lik x th
    = h x * exp_class_kernel (fun i => a i + T x i) (b + 1) th.
(* H5 *)
Theorem posterior_exp_class (mT : is_measurable Theta) (me : forall i, IsMeasurableMap (eta i))
  (mx : IsMeasurableMap xi) (a : Fin d -> R) (b : R) (x : Obs)
  (hz : 0 < integral lebesgue (exp_class_kernel (fun i => a i + T x i) (b + 1)))
  (hm : 0 < marginal (exp_class_prior a b) (exp_class_lik x))
  : posterior (exp_class_prior a b) (exp_class_lik x)
    = exp_class_prior (fun i => a i + T x i) (b + 1).
(* H6a, proposed: hyperparameters whose kernel has a finite, positive integral *)
Definition exp_class_param_set (p : (Fin d -> R) * R) : Type
  := (IsIntegrable lebesgue (exp_class_kernel (fst p) (snd p))
      * (0 < integral lebesgue (exp_class_kernel (fst p) (snd p))))%type.
(* H6: F1 *)
Theorem exp_class_conjugate (mT : is_measurable Theta) (me : forall i, IsMeasurableMap (eta i))
  (mx : IsMeasurableMap xi)
  (hclosed : forall p x, exp_class_param_set p
               -> exp_class_param_set (fun i => fst p i + T x i, snd p + 1))
  : is_conjugate (fun p : {p : (Fin d -> R) * R & exp_class_param_set p}
                    => exp_class_prior (fst p.1) (snd p.1)) exp_class_lik.

(* test, with its proof: one observation, d = 1, T x = x, h = 1 *)
Example exp_class_lik_one `{Univalence} `{ExcludedMiddle} (eta xi : R -> R) (t th : R)
  : exp_class_lik (Obs := R) (d := 1) (fun _ => eta) xi (fun x _ => x) (fun _ => 1) t th
    = exp (0 + eta th * t - xi th) * 1
  := idpath.

(* J1, proposed: the geometric likelihood, mass π (1 - π)^y at y = 0, 1, 2, ... *)
Definition geometric_lik (n : nat) (x : nat -> nat) (th : R) : R
  := prod_range (fun i => th * pow (1 - th) (x i)) n.
Example geometric_lik_one (x : nat -> nat) (th : R)
  : geometric_lik 1 x th = 1 * (th * pow (1 - th) (x 0%nat)) := idpath.
(* J2 *)
Lemma geometric_lik_closed (n : nat) (x : nat -> nat) (th : R)
  : geometric_lik n x th = pow th n * pow (1 - th) (sample_total n x).
(* K1, K3, M1, N1, proposed: the other likelihoods (normal in the mean, normal in the
   variance, exponential with mean θ, uniform on [0, θ]) *)
Definition normal_mean_lik (s0 : R) (n : nat) (x : nat -> R) (th : R) : R
  := prod_range (fun i => normal th s0 (x i)) n.
Definition normal_var_lik (m0 : R) (n : nat) (x : nat -> R) (th : R) : R
  := prod_range (fun i => normal m0 (sqrt th) (x i)) n.
Definition exponential_lik (n : nat) (x : nat -> R) (th : R) : R
  := prod_range (fun i => / th * exp (- (x i / th))) n.
Definition uniform_lik `{ExcludedMiddle} (n : nat) (x : nat -> R) (th : R) : R
  := prod_range (fun i => rind (fun t => Build_HProp ((0 ≤ x i) * (x i ≤ t))) th * / th) n.

(* over `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} *)
(* L1, proposed: the inverted gamma density, shape a and b = 1/β *)
Definition inv_gamma_dens (a b : R) (ha : 0 < a) (th : R) : R
  := Rpower b a / gamma a ha
     * (rind (fun t => Build_HProp (0 < t)) th * (Rpower th (- (a + 1)) * exp (- (b / th)))).
(* L2 *)
Lemma measurable_inv_gamma_dens (a b : R) (ha : 0 < a) : IsMeasurableMap (inv_gamma_dens a b ha).
(* L3 *)
Theorem integral_inv_gamma_dens (a b : R) (ha : 0 < a) (hb : 0 < b)
  : integral lebesgue (inv_gamma_dens a b ha) = 1.
(* N2, proposed: the Pareto density *)
Definition pareto_dens (al ga th : R) : R
  := rind (fun t => Build_HProp (ga ≤ t)) th * (al * Rpower ga al * Rpower th (- (al + 1))).
(* N3 *)
Theorem integral_pareto_dens (al ga : R) (hal : 0 < al) (hga : 0 < ga)
  : integral lebesgue (pareto_dens al ga) = 1.
(* J3: F2, corrected *)
Theorem posterior_beta_geometric (a b : R) (ha : 0 < a) (hb : 0 < b) (n : nat) (x : nat -> nat)
  (ha' : 0 < a + INR n) (hb' : 0 < b + INR (sample_total n x))
  : posterior (beta_dens a b ha hb) (geometric_lik n x)
    = beta_dens (a + INR n) (b + INR (sample_total n x)) ha' hb'.
(* K2: F3, with standard deviations, as Quince's normal takes them *)
Theorem posterior_normal_normal (nu tau s0 : R) (ht : 0 < tau) (hs : 0 < s0) (n : nat)
  (x : nat -> R)
  : posterior (normal nu tau) (normal_mean_lik s0 n x)
    = normal ((nu * (s0 * s0) + tau * tau * sum_range x n) / (s0 * s0 + INR n * (tau * tau)))
             (tau * s0 / sqrt (s0 * s0 + INR n * (tau * tau))).
(* K4: F4, θ the variance *)
Theorem posterior_inv_gamma_normal (m0 a b : R) (ha : 0 < a) (hb : 0 < b) (n : nat)
  (x : nat -> R) (ha' : 0 < a + INR n / 2)
  : posterior (inv_gamma_dens a b ha) (normal_var_lik m0 n x)
    = inv_gamma_dens (a + INR n / 2)
        (b + sum_range (fun i => (x i - m0) * (x i - m0)) n / 2) ha'.
(* M2: F6 *)
Theorem posterior_inv_gamma_exponential (a b : R) (ha : 0 < a) (hb : 0 < b) (n : nat)
  (x : nat -> R) (hx : forall i, 0 ≤ x i) (ha' : 0 < a + INR n)
  : posterior (inv_gamma_dens a b ha) (exponential_lik n x)
    = inv_gamma_dens (a + INR n) (b + sum_range x n) ha'.
(* N4: F5 at θ₀ = 0 *)
Theorem posterior_pareto_uniform (al ga : R) (hal : 0 < al) (hga : 0 < ga) (n : nat)
  (x : nat -> R) (hx : forall i, 0 ≤ x i)
  : posterior (pareto_dens al ga) (uniform_lik n x)
    = pareto_dens (al + INR n) (fold_range Rmax ga x n).
(* test, with its proof *)
Example fold_range_max_two (ga : R) (x : nat -> R)
  : fold_range Rmax ga x 2 = Rmax (Rmax ga (x 0%nat)) (x 1%nat) := idpath.
```

Departures, next to the statements: the inverted gamma density is
written with `b = 1/β` (a rate), so Gentle's `(1/β + t)⁻¹` becomes
`b + t`; Quince's `normal μ σ` takes the standard deviation, so F3's
variance `τ²σ₀²/(σ₀² + nτ²)` becomes `τσ₀/√(σ₀² + nτ²)`; the
likelihoods take `n` observations `x 0, …, x (n-1)`. Tests by hand: K2
at `n = 1`, `ν = 0`, `τ = σ₀ = 1`, `x₀ = 2` gives mean `1` and standard
deviation `1/√2` (product of the two densities, completed square); M2
and K4 by multiplying the kernels; J3 likewise.

**Already in Quince.** `Statistics/Posterior` (`marginal`, `posterior`,
`marginal_of_kernel`, `posterior_of_kernel`, `is_conjugate`);
`Statistics/BetaLaw` (`beta_dens`, `integral_beta_dens`);
`Statistics/GammaLaw` (`gamma_dens` with shape and rate,
`integral_gamma_dens`); `Statistics/GammaPoisson` (`sample_total`,
`posterior_gamma_poisson`, the model for J3 and M2);
`Statistics/BetaBinomial.posterior_beta_binomial`;
`Probability/NormalDensity` (`normal`, `normal_total`, `normal_density`);
`Probability/DensityMeasure.dmeasure_top`; `Analysis/GammaReal.gamma`;
`Hierarchy/RangeSum` (`fold_range`, `prod_range`);
`Measure/IntegralLinear.integral_scal` (no integrability hypothesis,
which `marginal_of_kernel` uses). Quince lacks the inverted gamma and
Pareto laws and the geometric likelihood.

**Obstacles.**

- `exp_class_prior` divides by an `integral` that is meaningful only
  when the kernel is integrable; H5 and H6 therefore carry `hz` and
  `exp_class_param_set` explicitly instead of relying on the values
  Quince gives `integral` and `Rinv 0`.
- `Theta` must be measurable and `η`, `ξ` measurable for the kernel to
  be measurable (`posterior_of_kernel` needs `IsMeasurableMap q`).
- The substitution `u = 1/θ` is on `(0, ∞)`; follow `BetaHalfLine`,
  which does a substitution on a half line.

**Split.**

- (a2 x1) H1–H6: F1. One file, `Statistics/ExpClassConjugate`.
  Locators: Gentle (4.22)–(4.23), p. 337; Exercise 4.2, p. 382.
- (a2 x2) J1–J3, N1–N4 with N2–N3: F2, F5. One file each for the laws
  (`Statistics/ParetoLaw`) and the posteriors
  (`Statistics/BetaGeometric`, `ParetoUniform`). Locators: Table 4.1,
  p. 338; Table A.1, p. 838; Table A.6, p. 843.
- (a2 x3) L1–L3, K3, K4, M1, M2: F4, F6. `Statistics/InvGammaLaw` and
  `Statistics/InvGammaPosterior`. Locators: Table 4.1, p. 338; Table
  A.4, p. 842; exponential, p. 844.
- (a2 x4) K1, K2: F3. `Statistics/NormalNormal`. Locators: Table 4.1,
  p. 338; Table A.2, p. 840.

**Faults in the source.** Gentle, Table 4.1 (p. 338), each checked on
the rendered page and by multiplying the kernels by hand:

1. Geometric row: the posterior is beta(`α + n`, `β + t`) for Table
   A.1's mass `π(1 - π)^y`, `y ≥ 0`; the printed `β - n + t` fits the
   count of trials `y ≥ 1`, mass `π(1 - π)^{y-1}`.
2. Normal(`μ₀`, `1/θ`) row: with variance `1/θ` the posterior kernel is
   `θ^{n/2 - α - 1} e^{-1/(βθ) - θS/2}`, `S = Σ(xᵢ - μ₀)²`, not an
   inverted gamma. The printed posterior is right for normal(`μ₀`, `θ`).
3. Uniform(`θ₀`, `θ`) row: the posterior is Pareto only for `θ₀ = 0`;
   otherwise the factor `(θ - θ₀)⁻ⁿ` remains (at `n = 1`, `θ₀ = 1`, the
   ratio of the posterior to the Pareto kernel is `θ/(θ - 1)`, not
   constant).

**Checked against.** Gentle, pp. 337–338, 838, 842–844 (rendered pages), pp.
382, 840 (page text). The Quince declarations named were found by `git grep`
at `ff165b0d`; the statements typecheck at `2c4ebfcd`, with their proofs
`Admitted` unless a proof is shown, in a scratch file outside the
repository.
