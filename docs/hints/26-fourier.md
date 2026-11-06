# Hints: 26. Fourier and harmonic analysis

Hints for the absent original nodes of section 26 of the
[concept map](../concept-map/26-fourier.md); [README.md](README.md) says
what a hint holds. The statements below typecheck, with their proofs
`Admitted`, against `05b6a89`.

Two choices run through the section. Functions are real-valued, as
Quince's `Lᵖ` spaces are: the series use the real trigonometric system,
and a complex-valued function is a pair of real parts, packed in
`Analysis/Complex`'s `C` as section 22's characteristic functions are
(its hint, "Characteristic functions and Lévy's continuity theorem",
defines `char_fn` from the expectations of `cos (t x)` and `sin (t x)`).
Quince has no density of continuous functions in `Lᵖ`. Since 2026-10-22
it and translation invariance are rows of section 13, "Lebesgue measure
on `R` (c)" and "Density in `Lᵖ`"; (c) was split on 2026-10-24, and its
(c1), translation invariance and `∫ f(x − t) dx = ∫ f`, landed in
`Measure/LebesgueTranslate` and `IntegralTranslate`; (c2), dilations of
integrals and the reflection, landed in `Measure/IntegralDilate`
(`integral_dilate`, `integrable_dilate`, `integral_reflect`, for any
`c ≠ 0`, with `/ Rabs c`). The
lemmas proposed for them below are a start on those rows, and several
nodes here wait on them.

Axler, *Measure, Integration & Real Analysis* (GTM 282, 2020), is read
in the author's PDF dated 12 June 2026; Lebl, *Basic Analysis II*, in
version 6.3 (15 May 2026). Page numbers are the printed ones.

## Fourier series (a)

**Statements.**

- Axler, 11.1 and the paragraph after it (p. 340): the functions
  `1/√(2π)`, `sin (k t)/√π`, `cos (k t)/√π` form an orthonormal family
  in `L²((−π, π])`; Axler leaves the computation to the product
  formulas (his Exercise 1 in section 8C) and then works on the unit
  circle, where 11.6 (p. 341) is the complex form.
- Axler, 8.57 (Bessel's inequality, p. 241): for an orthonormal family
  `{e_k}` in an inner product space, `Σ |⟨f, e_k⟩|² ≤ ‖f‖²`. Lebl,
  Theorem 11.8.9 (p. 199), states it for Riemann integrable functions;
  Theorem 11.8.8 (p. 198) is the best-approximation property of the
  partial sums.
- Axler, 11.10 (Riemann–Lebesgue, p. 344): for `f ∈ L¹(∂D)`,
  `f̂(n) → 0` as `n → ±∞`. The proof approximates `f` in `L¹` by
  `g ∈ L²`, whose coefficients tend to `0` by Bessel, and uses
  `|f̂(n)| ≤ ‖f‖₁` (11.9(c)).

**Route.**

1. The trigonometric facts on `R`: period `2π` from the addition
   formulas with `sin π = 0`, `cos π = -1`; `sin (k π) = 0` by
   induction; the three product-to-sum formulas.
2. The integrals: `∫_{-π}^{π} cos (k x) = 0` for `k ≥ 1` and
   `∫ sin (k x) = 0`, by `FTC_Riemann` with the primitives
   `sin (k x)/k` and `-cos (k x)/k`. The products reduce to these by
   step 1.
3. The measure: `circle_measure` is Lebesgue measure restricted to
   `[−π, π)` by `SigmaFinite.restrict`; every set has finite measure.
   For continuous `f`, its integral is the Riemann integral over
   `[−π, π]` (`lebesgue_riemann_continuous`, with the endpoint a null
   set).
4. Orthonormality from steps 2 and 3. The system is indexed by `nat`
   (`0` the constant, `2k+1` the sines, `2k+2` the cosines, as the
   Isabelle entry indexes it), so that one sequence feeds Bessel.
5. Bessel, generically: in any real inner product space,
   `‖v − Σ_{k<n} ⟨v, e_k⟩ e_k‖² = ‖v‖² − Σ_{k<n} ⟨v, e_k⟩²`, which is
   non-negative. Apply it in `Lp circle_measure 2` with `l2_qinner`;
   on classes it computes to `l2_inner` by `idpath`
   (`L2Hilbert.l2_qinner_class`).
6. Riemann–Lebesgue in `L²` from Bessel: the squares are summable, so
   the terms tend to `0`. In `L¹`: `|fourier_coef f n| ≤ ‖f‖₁/√π`
   since `|trig n| ≤ 1/√π`, and the truncations of
   `Measure/IntegrableTruncation` are in `L²` and converge to `f` in
   `L¹`, which replaces Axler's appeal to 3.44.

**Lemmas in build order.**

```coq
(* LinearAlgebra/Orthonormal, landed; proposed here over a real inner product space *)
Section Orthonormal.
  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsInnerProduct V ip}.
  Definition orthonormal (e : nat -> V) : Type
    := forall m n : nat, ip (e m) (e n) = if dec (m = n) then 1 else 0.
  Definition ortho_partial (e : nat -> V) (v : V) (n : nat) : V
    := sum_range (fun k => scalar (ip v (e k)) (e k)) n.
  Theorem bessel (e : nat -> V) (he : orthonormal e) (v : V) (n : nat)
    : sum_range (fun k => ip v (e k) * ip v (e k)) n ≤ ip v v.
  Theorem ortho_partial_residual (e : nat -> V) (he : orthonormal e) (v : V) (n : nat)
    : ip (v - ortho_partial e v n) (v - ortho_partial e v n)
      = ip v v - sum_range (fun k => ip v (e k) * ip v (e k)) n.
  Theorem ortho_best_approx (e : nat -> V) (he : orthonormal e) (v : V) (n : nat) (a : nat -> R)
    : inner_norm ip (v - ortho_partial e v n)
      ≤ inner_norm ip (v - sum_range (fun k => scalar (a k) (e k)) n).
End Orthonormal.

(* Fourier/TrigIntegrals, under ExcludedMiddle *)
Lemma sin_cos_two_pi (x : R) : (sin (x + 2 * pi) = sin x) * (cos (x + 2 * pi) = cos x).
Lemma sin_INR_pi (k : nat) : sin (INR k * pi) = 0.
Lemma cos_cos_product (a b : R) : cos a * cos b = (cos (a - b) + cos (a + b)) / 2.
Lemma sin_sin_product (a b : R) : sin a * sin b = (cos (a - b) - cos (a + b)) / 2.
Lemma sin_cos_product (a b : R) : sin a * cos b = (sin (a + b) + sin (a - b)) / 2.
Lemma RiemannInt_cos_freq (k : nat)
  (pr : Riemann_integrable (fun x => cos (INR (S k) * x)) (- pi) pi)
  : RiemannInt _ (- pi) pi pr = 0.
Lemma RiemannInt_sin_freq (k : nat)
  (pr : Riemann_integrable (fun x => sin (INR k * x)) (- pi) pi)
  : RiemannInt _ (- pi) pi pr = 0.

(* Fourier/TrigSystem; the two definitions are proposed shapes *)
Fixpoint trig_half (n : nat) : nat * Bool
  := match n with
     | O => (O, false)
     | S m => if snd (trig_half m) then (S (fst (trig_half m)), false)
              else (fst (trig_half m), true)
     end.
Definition trig (n : nat) (x : R) : R
  := match n with
     | O => / sqrt (2 * pi)
     | S _ => if snd (trig_half n) then sin (INR (S (fst (trig_half n))) * x) / sqrt pi
              else cos (INR (fst (trig_half n)) * x) / sqrt pi
     end.

(* in a section over `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} *)
Definition circle_measure : (R -> HProp) -> ennreal := restrict lebesgue (ico (- pi) pi).
Global Instance ismeasure_circle : IsMeasure circle_measure
  := ismeasure_restrict lebesgue (ico (- pi) pi) (measurable_ico _ _).
Lemma circle_measure_finite (U : R -> HProp) : circle_measure U <> infty.
Lemma integral_circle_continuous (f : R -> R) (hf : forall x, continuity_pt f x)
  (pr : Riemann_integrable f (- pi) pi)
  : integral circle_measure f = RiemannInt f (- pi) pi pr.
Lemma measurable_trig (n : nat) : IsMeasurableMap (trig n).
Global Instance islp_trig (n : nat) : IsLp circle_measure 2 (trig n).
Lemma trig_bound (n : nat) (x : R) : Rabs (trig n x) ≤ / sqrt pi.
Theorem trig_orthonormal (m n : nat)
  : l2_inner circle_measure (trig m) (trig n) = if dec (m = n) then 1 else 0.
Definition trig_class (n : nat) : Lp circle_measure 2
  := lp_class circle_measure 2 (Build_LpFun circle_measure 2 (trig n) _).
Corollary trig_class_orthonormal : orthonormal (l2_qinner circle_measure) trig_class.
Definition fourier_coef (f : R -> R) (n : nat) : R := l2_inner circle_measure f (trig n).
Theorem bessel_trig (f : R -> R) `{!IsLp circle_measure 2 f} (n : nat)
  : sum_range (fun k => fourier_coef f k * fourier_coef f k) n ≤ l2_inner circle_measure f f.
Theorem fourier_coef_square_summable (f : R -> R) `{!IsLp circle_measure 2 f}
  : {s : R & prod (infinite_sum (fun k => fourier_coef f k * fourier_coef f k) s)
                  (s ≤ l2_inner circle_measure f f)}.
Theorem riemann_lebesgue_l2 (f : R -> R) `{!IsLp circle_measure 2 f}
  : Un_cv (fourier_coef f) 0.
Lemma fourier_coef_l1_bound (f : R -> R) `{!IsIntegrable circle_measure f} (n : nat)
  : Rabs (fourier_coef f n) ≤ / sqrt pi * integral circle_measure (fun x => Rabs (f x)).
Theorem riemann_lebesgue (f : R -> R) `{!IsIntegrable circle_measure f}
  : Un_cv (fourier_coef f) 0.
```

**Already in Quince.**

- `TrigIdentities.sin_cos_plus`, `sin_cos_neg`, `sin2_cos2`;
  `Tan.sin_pi`, `cos_pi`, `cos_pi_half`; `TrigDerivative`'s
  `derivable_pt_lim_sin`, `derivable_pt_lim_cos`, `continuity_pt_sin`,
  `continuity_pt_cos`; `Pi.pi_pos`; `Sqrt.sqrt_sqrt`, `sqrt_lt_pos`.
- `FTC.FTC_Riemann`, `IntegralContinuous.continuity_implies_RiemannInt`,
  `IntegralLinear`'s `RiemannInt_plus`, `RiemannInt_scal`.
- `SigmaFinite.restrict`, `ismeasure_restrict`, `restrict_finite`;
  `LebesgueIntervals.ico`, `measurable_ico`, `lebesgue_ico_finite`;
  `LebesgueContinuous.lebesgue_riemann_continuous`,
  `LebesgueRiemann.lebesgue_riemann_closed`, `LebesgueBorel.lebesgue_point`.
- `L2Inner.l2_inner` and its laws (`l2_inner_sym`, `l2_inner_plus_l`,
  `l2_inner_scal_l`, `l2_inner_self`); `L2Hilbert.l2_qinner`,
  `isinnerproduct_l2`, `l2_qinner_class`; `InnerNorm.inner_norm`,
  `inner_abs_le_norm`.
- `IntegrableTruncation.trunc`, `islp_trunc`, `trunc_cv` for step 6.
- No Bessel inequality, orthonormal family or Fourier coefficient
  exists (searched `orthonormal`, `bessel`, `fourier` under
  `theories/`).

**Obstacles.**

- `ExcludedMiddle` enters through the trigonometric derivatives and the
  Lebesgue integral; `HasTrChoice 0 nat` through `lebesgue`
  (`LebesgueBorel`'s section).
- The row says `L² (−π, π)`; `circle_measure` lives on `[−π, π)`, which
  differs by a null set.
- Measurability of `trig n` and of the integrands is built where it is
  used, by `borel_continuous_R` (`pitfalls.md`, Universes).
- `if dec (m = n)` needs `DecidablePaths nat`, which Coq-HoTT gives.
- Numerals: `2 * pi` parses; a frequency `k + 2` at `nat` does not
  (`pitfalls.md`, Notations), hence `INR (S k)` and `trig_half`.

**Split.** (a1), steps 1, 2 and 5, landed on 2026-11-06 in
`LinearAlgebra/Orthonormal` and `Fourier/TrigIntegrals`. The first holds over
any ordered field, not only `R`, so `orthonormal` takes `ip` explicitly,
`ortho_partial` is `ortho_combo` at the coefficients, the best approximation
is `ortho_best_approx_square` and `ortho_best_approx`, the latter at `ip_norm`.
The integrals of the products (step 2's last sentence) are left to (a2), which
holds `Fourier/TrigSystem`, steps 3, 4 and 6.

**Checked against.** Axler, pp. 340–344 (text; p. 344 rendered) and
8.57, p. 241 (text); Lebl, Theorems 11.8.8–11.8.9, pp. 198–199 (text);
Paulson's AFP entry `Fourier`, theory `Fourier` (`trigonometric_set`,
`orthonormal_system_trigonometric_set`, `Fourier_series_square_summable`,
`Riemann_lebesgue`), read in its source; the statements typechecked at
`05b6a89`.

## Fourier series (b)

**Statements.**

- Fejér: MIT OCW 18.102, *Introduction to Functional Analysis* (Spring
  2021), lecture 16 notes (dated 2021-04-15). Proposition 173 (p. 83):
  the Cesàro mean `σ_N f = (S_0 f + … + S_N f)/(N + 1)` is the
  convolution with the Fejér kernel
  `K_N(x) = sin²((N+1)x/2) / (2π (N+1) sin²(x/2))`, which is
  non-negative, even, `2π`-periodic, integrates to `1` over a period,
  and is at most `1/(2π (N+1) sin²(δ/2))` for `δ ≤ |x| ≤ π`.
  Theorem 174 (p. 85): for continuous `2π`-periodic `f`, `σ_N f → f`
  uniformly. Theorem 177 (p. 87): `σ_N f → f` in `L²`, so a function
  whose coefficients all vanish is zero.
- Completeness in Axler: 11.30 (p. 355), `{zⁿ}` is an orthonormal basis
  of `L²(∂D)`, proved by approximating in `L²` by twice continuously
  differentiable functions, whose Fourier series converge (11.27);
  Axler does not prove Fejér's theorem.
- Parseval: Lebl, Theorem 11.8.13 (p. 204): `‖f − s_N f‖₂ → 0`,
  `⟨f, g⟩ = Σ c_n d̄_n` and `‖f‖₂² = Σ |c_n|²`, proved through a
  continuous periodic approximant and Stone–Weierstrass (his Exercise
  11.7.8). Axler's 8.63 (p. 244) is Parseval in any Hilbert space with
  an orthonormal basis.

**Route.** The Fejér route, the one the row and the reading list's
proof idea name; it needs no compact circle.

1. Kernels: the real Dirichlet kernel
   `D_N(x) = (1 + 2 Σ_{k=1}^{N} cos (k x)) / (2π)` and its closed form
   `sin ((N + 1/2) x) / (2π sin (x/2))`, by multiplying by
   `2 sin (x/2)` and telescoping with `sin_cos_product`; the Fejér
   kernel as the mean of `D_0, …, D_N`, its closed form by the same
   telescoping with `sin_sin_product`, then the four properties.
2. Convolution: for continuous periodic `f`, the coefficients are
   Riemann integrals (`integral_circle_continuous`), the sum of
   `cos (k t) cos (k x) + sin (k t) sin (k x)` is `cos (k (x − t))`, so
   `S_N f (x) = ∫_{-π}^{π} D_N(t) f(x − t) dt` after the substitution
   `t ↦ x − t` and a shift of the period (`periodic_RiemannInt_shift`,
   from `RiemannInt_substitution` and additivity). Averaging gives the
   Fejér form.
3. Fejér: a continuous periodic `f` is bounded and uniformly continuous
   on `R` (Heine–Cantor on `[−2π, 2π]`, then periodicity). Split
   `∫ K_N(t) |f(x − t) − f(x)|` at `|t| = δ`; the inner part is small by
   uniform continuity and step 1's integral, the outer by the tail
   bound.
4. Density, a new measure lemma: continuous functions vanishing outside
   `(a, b)` are dense in `Lᵖ` of Lebesgue measure on `[a, b)`. Suggested
   route, not from the texts read: simple functions by
   `SimpleApproximation` and dominated convergence; a Borel set of
   finite measure by a finite union of intervals, from the cover
   definition of `lebesgue_outer`; an interval by a ramp. Such a `g`
   extends periodically and stays continuous.
5. Parseval without the circle: `σ_N g` is a combination of
   `trig 0, …, trig 2N` (`fejer_mean_trig`), so by `ortho_best_approx`
   `‖f − S_M f‖₂ ≤ ‖f − g‖₂ + √(2π) sup |g − σ_N g|` for every
   `M ≥ N`. Hence `S_M f → f` in `L²`, and `ortho_partial_residual`
   turns this into `Σ c_n² = ‖f‖²`. Polarisation gives the inner-product
   form, and completeness is the case of zero coefficients.

**Lemmas in build order.**

```coq
(* Measure/ContinuousDense, proposed; over `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} *)
Theorem continuous_dense_lp_ico (a b p : R) (hab : a < b) (hp : 1 ≤ p) (f : R -> R)
  `{!IsLp (restrict lebesgue (ico a b)) p f} (eps : R) (he : 0 < eps)
  : merely {g : R -> R & prod (forall x, continuity_pt g x)
      (prod (forall x, sum (x ≤ a) (b ≤ x) -> g x = 0)
            (lp_norm (restrict lebesgue (ico a b)) p (fun x => f x - g x) < eps))}.

(* Fourier/Fejer *)
Definition periodic (f : R -> R) : Type := forall x, f (x + 2 * pi) = f x.
Definition fourier_partial (f : R -> R) (N : nat) (x : R) : R
  := sum_range (fun n => fourier_coef f n * trig n x) (S (N + N))%nat.
Definition dirichlet (N : nat) (x : R) : R
  := / (2 * pi) * (1 + 2 * sum_range (fun k => cos (INR (S k) * x)) N).
Definition fejer_kernel (N : nat) (x : R) : R
  := / INR (S N) * sum_range (fun k => dirichlet k x) (S N).
Definition fejer_mean (f : R -> R) (N : nat) (x : R) : R
  := / INR (S N) * sum_range (fun k => fourier_partial f k x) (S N).
Lemma dirichlet_closed (N : nat) (x : R) (hx : sin (x / 2) <> 0)
  : dirichlet N x = sin ((INR N + / 2) * x) / (2 * pi * sin (x / 2)).
Lemma fejer_closed (N : nat) (x : R) (hx : sin (x / 2) <> 0)
  : fejer_kernel N x
    = sin (INR (S N) * x / 2) * sin (INR (S N) * x / 2)
      / (2 * pi * INR (S N) * (sin (x / 2) * sin (x / 2))).
Lemma fejer_nonneg (N : nat) (x : R) : 0 ≤ fejer_kernel N x.
Lemma fejer_integral (N : nat) (pr : Riemann_integrable (fejer_kernel N) (- pi) pi)
  : RiemannInt (fejer_kernel N) (- pi) pi pr = 1.
Lemma fejer_tail (N : nat) (d x : R) (hd : 0 < d) (h1 : d ≤ Rabs x) (h2 : Rabs x ≤ pi)
  : fejer_kernel N x ≤ / (2 * pi * INR (S N) * (sin (d / 2) * sin (d / 2))).
Lemma periodic_RiemannInt_shift (g : R -> R) (hg : forall x, continuity_pt g x)
  (hp : periodic g) (c : R) (pr1 : Riemann_integrable g (- pi) pi)
  (pr2 : Riemann_integrable g (c - pi) (c + pi))
  : RiemannInt g (c - pi) (c + pi) pr2 = RiemannInt g (- pi) pi pr1.

(* with (f : R -> R) (hf : forall x, continuity_pt f x) (hp : periodic f) *)
Lemma fourier_partial_dirichlet (N : nat) (x : R)
  (pr : Riemann_integrable (fun t => dirichlet N t * f (x - t)) (- pi) pi)
  : fourier_partial f N x = RiemannInt _ (- pi) pi pr.
Lemma fejer_mean_kernel (N : nat) (x : R)
  (pr : Riemann_integrable (fun t => fejer_kernel N t * f (x - t)) (- pi) pi)
  : fejer_mean f N x = RiemannInt _ (- pi) pi pr.
Theorem fejer : cvu (fejer_mean f) f (- pi) pi.
Lemma fejer_mean_trig (N : nat)
  : {a : nat -> R & forall x, fejer_mean f N x = sum_range (fun n => a n * trig n x) (S (N + N))%nat}.

(* Fourier/Parseval *)
Lemma lp_norm_circle_sup (h : R -> R) `{!IsMeasurableMap h} (M : R)
  (hM : forall x, - pi ≤ x -> x ≤ pi -> Rabs (h x) ≤ M)
  : lp_norm circle_measure 2 h ≤ sqrt (2 * pi) * M.
Theorem trig_poly_dense (f : R -> R) `{!IsLp circle_measure 2 f} (eps : R) (he : 0 < eps)
  : merely {N : nat & {a : nat -> R &
      lp_norm circle_measure 2 (fun x => f x - sum_range (fun n => a n * trig n x) N) < eps}}.
Theorem fourier_partial_l2 (f : R -> R) `{!IsLp circle_measure 2 f}
  : Un_cv (fun N => lp_norm circle_measure 2 (fun x => f x - fourier_partial f N x)) 0.
Theorem parseval (f : R -> R) `{!IsLp circle_measure 2 f}
  : infinite_sum (fun n => fourier_coef f n * fourier_coef f n) (l2_inner circle_measure f f).
Theorem parseval_inner (f g : R -> R) `{!IsLp circle_measure 2 f} `{!IsLp circle_measure 2 g}
  : infinite_sum (fun n => fourier_coef f n * fourier_coef g n) (l2_inner circle_measure f g).
Corollary trig_complete (f : R -> R) `{!IsLp circle_measure 2 f}
  (h0 : forall n, fourier_coef f n = 0)
  : ae_eq circle_measure f (fun _ => 0).
```

**Already in Quince.**

- `UniformContinuity.Heine_cor2` (Heine–Cantor on `[a, b]`),
  `ExtremeValue.continuity_ab_bound`, `UniformConvergence.cvu`.
- `IntegrationRules.RiemannInt_substitution`,
  `IntegralAdditive`, `IntegralLinear.RiemannInt_le`,
  `RiemannInt_bounds`, and (a)'s `integral_circle_continuous`.
- `Measure/SimpleApproximation`, `DominatedConvergence.dominated_convergence`,
  `LebesgueOuter` (the interval covers), `LebesgueIntervals.lebesgue_ico`
  for step 4.
- `L2Hilbert.l2_inner_dist` (the inner-product distance is `lp_dist`),
  `LpSpace.lp_qnorm_plus` (Minkowski on classes).
- Stone–Weierstrass (`Probability/StoneWeierstrass.stone_weierstrass`)
  is not used on this route; see Obstacles.

**Obstacles.**

- Lebl's and the Isabelle entry's route (`Weierstrass_trig_polynomial`,
  through `Stone_Weierstrass_basic` on the complex circle) needs the
  circle as a compact metric space. `stone_weierstrass` takes
  `IsCompact ⊤` on a whole type, Quince has no compactness of a subspace
  type, and a periodic `f` becomes a function on the circle only
  through a continuous angle. The Fejér route avoids all three, so the
  row's Stone–Weierstrass prerequisite is needed only on that route.
- Step 4 is a measure-theory lemma with no node. It is also what the
  Fourier transform needs (its line form is in that hint), so build it
  once in `Measure/`.
- `fourier_partial f N` is a function, `ortho_partial` a class: their
  agreement is the quotient operations computing on representatives;
  state it once (`lp_class` of a `sum_range` is the `sum_range` of the
  classes).
- The OCW notes' Proposition 176 (`‖σ_N f‖₂ ≤ ‖f‖₂`) is not needed:
  step 5 uses best approximation instead.
- `(S (N + N))%nat` is written outside `hierarchy_scope`, which has no
  `Plus nat` (`pitfalls.md`, Notations).

**Split.** (b1) `Measure/ContinuousDense`, step 4; (b2) `Fourier/Fejer`,
steps 1–3; (b3) `Fourier/Parseval`, step 5. Three batches; (b1) and
(b2) are independent.

**Checked against.** MIT OCW 18.102 (2021), lecture 16 notes,
pp. 83–88 (text; pp. 83 and 85 rendered); Axler, 11.27 and 11.30,
pp. 351, 355 (text), 8.63, p. 244 (text); Lebl, Theorem 11.8.13,
pp. 203–205 (text); the Isabelle entry's `Weierstrass_l2_trigonometric_set`
and `Fourier_Fejer_Cesaro_summable` (source); the statements typechecked
at `05b6a89`.

## Fourier series (c)

**Statements.** Lebl, section 11.8.5 (p. 202): Theorem 11.8.10, for
`2π`-periodic `f` Riemann integrable on `[−π, π]` with
`|f(x + t) − f(x)| ≤ M |t|` for `|t| < δ`, `s_N(f; x) → f(x)`;
Corollary 11.8.11, the same when `f` is continuous and piecewise
continuously differentiable on `[x − δ, x + δ]`. The proof (pp. 202–203)
writes `s_N(f; x) − f(x)` against the Dirichlet kernel, splits
`sin ((N + 1/2) t)`, and applies Bessel to two bounded functions.
Stein and Shakarchi, *Fourier Analysis*, chapter 2, which the row
cites, is closed and was not read.

**Route.**

1. `∫_{-π}^{π} D_N = 1`, from (a)'s integrals.
2. `S_N f(x) − f(x) = ∫ D_N(t) (f(x − t) − f(x)) dt`, by (b)'s
   `fourier_partial_dirichlet` and step 1.
3. Split: where `sin (t/2) ≠ 0`,
   `2π D_N(t) (f(x−t) − f(x)) = q(t) sin (N t) + (f(x−t) − f(x)) cos (N t)`
   with `q(t) = (f(x−t) − f(x)) cos (t/2) / sin (t/2)`; the point `t = 0`
   is null.
4. `q` is bounded on `[−π, π]`: near `0` by the Lipschitz bound and
   `sin u ≥ u − u³/6 ≥ u/2` for small `u ≥ 0` (`sin_ge_cubic`), elsewhere
   by continuity, since `sin (t/2)` vanishes on `[−π, π]` only at `0`.
5. Both integrals are multiples of Fourier coefficients of bounded
   measurable functions, which tend to `0` by (a)'s
   `riemann_lebesgue_l2`.
6. The corollary: a derivative bounded by `B` on each side of `x`, with
   continuity at `x`, gives the Lipschitz bound by the mean value
   theorem on each side.

**Lemmas in build order.**

```coq
(* Fourier/Dirichlet; over `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} *)
Lemma dirichlet_integral (N : nat) (pr : Riemann_integrable (dirichlet N) (- pi) pi)
  : RiemannInt (dirichlet N) (- pi) pi pr = 1.

(* with (f : R -> R) (hf : forall x, continuity_pt f x) (hp : periodic f) (x : R) *)
Definition dirichlet_quotient (t : R) : R := (f (x - t) - f x) * cos (t / 2) / sin (t / 2).
Lemma dirichlet_split (N : nat) (t : R) (ht : sin (t / 2) <> 0)
  : 2 * pi * (dirichlet N t * (f (x - t) - f x))
    = dirichlet_quotient t * sin (INR N * t) + (f (x - t) - f x) * cos (INR N * t).
Lemma dirichlet_quotient_bounded (d M : R) (hd : 0 < d)
  (hL : forall t, Rabs t < d -> Rabs (f (x + t) - f x) ≤ M * Rabs t)
  : merely {B : R & forall t, - pi ≤ t -> t ≤ pi -> Rabs (dirichlet_quotient t) ≤ B}.
Theorem fourier_pointwise_lipschitz (d M : R) (hd : 0 < d)
  (hL : forall t, Rabs t < d -> Rabs (f (x + t) - f x) ≤ M * Rabs t)
  : Un_cv (fun N => fourier_partial f N x) (f x).
Corollary fourier_pointwise_piecewise_C1 (d B : R) (hd : 0 < d)
  (hl : forall t, x - d < t -> t < x -> {l : R & prod (derivable_pt_lim f t l) (Rabs l ≤ B)})
  (hr : forall t, x < t -> t < x + d -> {l : R & prod (derivable_pt_lim f t l) (Rabs l ≤ B)})
  : Un_cv (fun N => fourier_partial f N x) (f x).
```

**Already in Quince.**

- (b)'s `dirichlet`, `fourier_partial_dirichlet`; (a)'s
  `riemann_lebesgue_l2`, `trig`, `integral_circle_continuous`.
- `MeanValue.MVT` for step 6; `CosZero.sin_ge_cubic` for the lower
  bound on `sin (t/2)`.
- `LebesgueBorel.lebesgue_point` for the null point;
  `MeasurableLimit` for `q`'s measurability (below).

**Obstacles.**

- Hypothesis strength: the statements take `f` continuous everywhere,
  stronger than Lebl's Riemann integrability, so that step 2 can use the
  Riemann substitution. For `f ∈ L¹` the substitution `t ↦ x − t` on the
  circle needs the translation invariance proposed in the transform's
  hint; that generalisation can follow it.
- Scope: Lebl's corollary is for continuous piecewise `C¹` functions.
  If the row means piecewise `C¹` with jumps, the limit is the mean of
  the one-sided limits, a further lemma that no text read here states
  for the partial sums; Stein and Shakarchi was not read. The Isabelle
  entry has the one-sided-derivative form at a point of continuity
  (`bi_differentiable_Fourier_convergence_periodic`) and, for Fejér
  means only, the mean of the one-sided limits at a jump
  (`Fourier_Fejer_Cesaro_summable`).
- `q` divides by `sin (t/2)`, and Quince has no Borel measurability of
  `/` (searched `Measure/MeasurableReal`). Suggested here: `q` is the
  pointwise limit of the continuous
  `(f(x−t) − f(x)) cos (t/2) sin (t/2) / (sin² (t/2) + 1/(n+1))`, so
  `MeasurableLimit` gives it; at `t = 0` both sides are `0` since
  `/ 0 = 0`.

**Split.** One batch, after (b2).

**Checked against.** Lebl, section 11.8.5, pp. 202–203 (text; p. 202
rendered); the Isabelle entry's `Lipschitz_Fourier_convergence_periodic`
(source); Stein and Shakarchi not read; the statements typechecked at
`05b6a89`.

## Fourier transform (a)

**Statements.** Axler, section 11C:

- 11.47 (p. 363): `f̂(t) = ∫ f(x) e^{−2πitx} dx` for `f ∈ L¹(R)`.
- 11.49 (Riemann–Lebesgue, p. 364): `f̂` is uniformly continuous,
  `‖f̂‖_∞ ≤ ‖f‖₁` and `f̂(t) → 0` as `t → ±∞`.
- 11.50 (p. 365): if `x f(x) ∈ L¹`, `f̂` is continuously differentiable
  with `(f̂)′(t) = −2πi ĝ(t)`, `g(x) = x f(x)`.
- 11.51 (pp. 365–366): `e^{−πx²}` is its own transform, by
  `(f̂)′ = −2πt f̂` and `∫ e^{−πx²} = 1`.
- 11.55 (p. 367): translation, modulation and dilation; 11.59 (p. 367):
  `∫ f̂ g = ∫ f ĝ` for `f, g ∈ L¹`, by Tonelli and Fubini.
- 11.76 (inversion, p. 374): if `f, f̂ ∈ L¹`, then
  `f(x) = ∫ f̂(t) e^{2πixt} dt` for almost every `x`. Axler damps with
  `e^{−2πy|t|}`, whose transform is the Poisson kernel (11.57, 11.62),
  uses `P_y f → f` in `L¹` (11.74, p. 373), and passes to an almost
  everywhere convergent subsequence (his 7.23).

The node names the Gaussian approximate identity instead. That is
Mathlib's route (`Mathlib/Analysis/Fourier/Inversion.lean`, by
S. Gouëzel, module docstring read for the shape): damp with a Gaussian,
use the Gaussian's transform, and obtain `𝓕⁻(𝓕 f) v = f v` at every
point `v` where `f` is continuous.

**Route.**

1. Measure foundations: translation, reflection and dilation
   invariance of `lebesgue` and of its integrals are present (section
   13's (c1) and (c2), in `Measure/IntegralTranslate` and
   `IntegralDilate`; the lemmas below are stated there in their own
   form); still absent are an `Exhaustion lebesgue`
   by `[−n, n)` for `Fubini`; the line form of (b)'s density lemma; and
   continuity of translation in `Lᵖ` from it.
2. Complex integrals as pairs: `IsCIntegrable` and `Cintegral`, with
   `|∫ g| ≤ ∫ |g|` (rotate `∫ g` to the real axis, or bound the parts
   and use `Cmod_le_parts` with a factor `2` where that suffices).
3. The transform. `fourier_char t x` is `Cexp (i · (−2πtx))`, which is
   `cos − i sin` by `ComplexExp.Cexp_Ci`. The bound is step 2. Uniform
   continuity follows by dominated convergence in `t`. The decay is
   suggested here, not taken from Axler (who uses step functions):
   shifting by `1/(2t)` flips the sign of the character, so
   `2 f̂(t) = ∫ (f(x) − f(x + 1/(2t))) e^{−2πitx} dx`, and step 1's
   continuity of translation in `L¹` makes this small.
4. Translation, modulation, dilation from step 1; the multiplication
   formula by `Fubini` on `lebesgue × lebesgue`, the integrand
   `f(x) g(t) e^{−2πitx}` measurable through `measurable_fst`,
   `measurable_snd` and `measurable_real_mult`.
5. The Gaussian. `∫ e^{−πx²} = 1` is `NormalDensity.normal_formula` at
   `μ = 0`, `σ = 1/√(2π)` with `DensityMeasure`'s monotone limit
   (`dmeasure_top`). The imaginary part of its transform is `0` by
   reflection. The real part satisfies `ψ′ = −2πt ψ` by 11.50, which
   needs differentiation under the Lebesgue integral, and an integration
   by parts on `[−M, M]` with `M → ∞`. Then `ψ e^{πt²}` has derivative
   `0`, so it is constant, and its value at `0` is `1`.
6. Inversion through the Gaussian. With `φ_e(x) = e⁻¹ e^{−πx²/e²}`,
   steps 4 and 5 give
   `∫ f̂(t) e^{−πe²t²} e^{2πixt} dt = (f ∗ φ_e)(x)`. As `e → 0` the
   left side tends to the inverse transform by dominated convergence.
   At a continuity point of `f` the right side tends to `f(x)` (split at
   `|s| = δ`; the tail of `φ_e` goes to `0` uniformly). That is
   Mathlib's pointwise form. For Axler's almost-everywhere form,
   `f ∗ φ_e → f` in `L¹` (as 11.74, by step 1's continuity of
   translation), and a subsequence converges almost everywhere.

**Lemmas in build order.**

```coq
(* Measure/ComplexIntegral, proposed; over a measure mu on X *)
Class IsCIntegrable (g : X -> C) := {
  cintegrable_re :: IsIntegrable mu (fun x => Re (g x)) ;
  cintegrable_im :: IsIntegrable mu (fun x => Im (g x)) }.
Definition Cintegral (g : X -> C) : C
  := Build_C (integral mu (fun x => Re (g x))) (integral mu (fun x => Im (g x))).
Lemma integrable_Cmod (g : X -> C) `{!IsCIntegrable g} : IsIntegrable mu (fun x => Cmod (g x)).
Theorem Cmod_Cintegral_le (g : X -> C) `{!IsCIntegrable g}
  : Cmod (Cintegral g) ≤ integral mu (fun x => Cmod (g x)).
Lemma Cintegral_plus (g h : X -> C) `{!IsCIntegrable g} `{!IsCIntegrable h}
  : Cintegral (fun x => g x + h x) = Cintegral g + Cintegral h.
Lemma Cintegral_scal (c : C) (g : X -> C) `{!IsCIntegrable g}
  : Cintegral (fun x => c * g x) = c * Cintegral g.

(* Measure/ContinuousDense (line form) and Measure/LebesgueInvariance, proposed;
   over `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} *)
Theorem continuous_dense_lp (p : R) (hp : 1 ≤ p) (f : R -> R) `{!IsLp lebesgue p f}
  (eps : R) (he : 0 < eps)
  : merely {g : R -> R & prod (forall x, continuity_pt g x)
      (prod (merely {M : R & forall x, M ≤ Rabs x -> g x = 0})
            (lp_norm lebesgue p (fun x => f x - g x) < eps))}.
Theorem lebesgue_translate (b : R) (U : R -> HProp)
  : lebesgue (fun x => U (x + b)) = lebesgue U.
Theorem lebesgue_reflect (U : R -> HProp) : lebesgue (fun x => U (- x)) = lebesgue U.
Theorem lebesgue_dilate (b : R) (hb : 0 < b) (U : R -> HProp)
  : lebesgue (fun x => U (b * x)) = of_real (/ b) * lebesgue U.
Corollary integral_translate (f : R -> R) `{!IsIntegrable lebesgue f} (b : R)
  : prod (IsIntegrable lebesgue (fun x => f (x + b)))
         (integral lebesgue (fun x => f (x + b)) = integral lebesgue f).
Corollary integral_reflect (f : R -> R) `{!IsIntegrable lebesgue f}
  : prod (IsIntegrable lebesgue (fun x => f (- x)))
         (integral lebesgue (fun x => f (- x)) = integral lebesgue f).
Corollary integral_dilate (f : R -> R) `{!IsIntegrable lebesgue f} (b : R) (hb : 0 < b)
  : prod (IsIntegrable lebesgue (fun x => f (b * x)))
         (integral lebesgue (fun x => f (b * x)) = / b * integral lebesgue f).
Definition exhaustion_lebesgue : Exhaustion lebesgue.
Theorem translate_continuous_lp (p : R) (hp : 1 ≤ p) (f : R -> R) `{!IsLp lebesgue p f}
  (eps : R) (he : 0 < eps)
  : merely {d : R & prod (0 < d) (forall s, Rabs s < d
      -> lp_norm lebesgue p (fun x => f (x + s) - f x) < eps)}.

(* Measure, exposing LpTelescope's subsequence; proposed *)
Theorem ae_subseq_of_l1_cv `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X}
  `{!IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu}
  (F : nat -> X -> R) `{forall n, IsIntegrable mu (F n)} (G : X -> R) `{!IsIntegrable mu G}
  (hc : Un_cv (fun n => integral mu (fun x => Rabs (F n x - G x))) 0)
  : {phi : nat -> nat & prod (forall k, (phi k < phi (S k))%nat)
      (ae mu (fun x => Un_cv (fun k => F (phi k) x) (G x)))}.

(* Fourier/Transform *)
Definition fourier_char (t x : R) : C := Cexp (Ci * C_of_R (- (2 * pi * (t * x)))).
Definition gaussian (x : R) : R := exp (- (pi * (x * x))).
Definition gauss_kernel (e x : R) : R := / e * gaussian (x / e).
(* over `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} *)
Definition fourier_transform (f : R -> C) (t : R) : C
  := Cintegral lebesgue (fun x => f x * fourier_char t x).
Lemma fourier_char_parts (t x : R)
  : fourier_char t x = Build_C (cos (2 * pi * (t * x))) (- sin (2 * pi * (t * x))).
Global Instance cintegrable_fourier (f : R -> C) `{!IsCIntegrable lebesgue f} (t : R)
  : IsCIntegrable lebesgue (fun x => f x * fourier_char t x).
Theorem fourier_transform_bound (f : R -> C) `{!IsCIntegrable lebesgue f} (t : R)
  : Cmod (fourier_transform f t) ≤ integral lebesgue (fun x => Cmod (f x)).
Theorem fourier_transform_uniform (f : R -> C) `{!IsCIntegrable lebesgue f} (eps : R) (he : 0 < eps)
  : merely {d : R & prod (0 < d) (forall s t, Rabs (s - t) < d
      -> Cmod (fourier_transform f s - fourier_transform f t) < eps)}.
Theorem riemann_lebesgue_line (f : R -> C) `{!IsCIntegrable lebesgue f} (eps : R) (he : 0 < eps)
  : merely {M : R & forall t, M ≤ Rabs t -> Cmod (fourier_transform f t) < eps}.
Lemma fourier_translate (f : R -> C) `{!IsCIntegrable lebesgue f} (b t : R)
  : fourier_transform (fun x => f (x - b)) t = fourier_char t b * fourier_transform f t.
Lemma fourier_modulate (f : R -> C) `{!IsCIntegrable lebesgue f} (b t : R)
  : fourier_transform (fun x => Cconj (fourier_char b x) * f x) t = fourier_transform f (t - b).
Lemma fourier_dilate (f : R -> C) `{!IsCIntegrable lebesgue f} (b t : R) (hb : 0 < b)
  : fourier_transform (fun x => f (b * x)) t = C_of_R (/ b) * fourier_transform f (t / b).
Theorem fourier_multiplication (f g : R -> C) `{!IsCIntegrable lebesgue f}
  `{!IsCIntegrable lebesgue g}
  : Cintegral lebesgue (fun t => fourier_transform f t * g t)
    = Cintegral lebesgue (fun t => f t * fourier_transform g t).
Theorem fourier_deriv (f : R -> C) `{!IsCIntegrable lebesgue f}
  `{!IsCIntegrable lebesgue (fun x => C_of_R x * f x)} (t : R)
  : prod (derivable_pt_lim (fun s => Re (fourier_transform f s)) t
            (Re (- (C_of_R (2 * pi) * Ci) * fourier_transform (fun x => C_of_R x * f x) t)))
         (derivable_pt_lim (fun s => Im (fourier_transform f s)) t
            (Im (- (C_of_R (2 * pi) * Ci) * fourier_transform (fun x => C_of_R x * f x) t))).
Lemma integrable_gaussian : IsIntegrable lebesgue gaussian.
Theorem integral_gaussian : integral lebesgue gaussian = 1.
Theorem fourier_gaussian (t : R)
  : fourier_transform (fun x => C_of_R (gaussian x)) t = C_of_R (gaussian t).
Definition gauss_smooth (f : R -> C) (e x : R) : C
  := Cintegral lebesgue (fun s => f s * C_of_R (gauss_kernel e (x - s))).
Lemma fourier_gauss_damped (f : R -> C) `{!IsCIntegrable lebesgue f} (e x : R) (he : 0 < e)
  : Cintegral lebesgue
      (fun t => fourier_transform f t * C_of_R (gaussian (e * t)) * Cconj (fourier_char t x))
    = gauss_smooth f e x.
Theorem gauss_approx_l1 (f : R -> C) `{!IsCIntegrable lebesgue f}
  : Un_cv (fun n => integral lebesgue
             (fun x => Cmod (gauss_smooth f (/ INR (S n)) x - f x))) 0.
Theorem fourier_inversion_at (f : R -> C) `{!IsCIntegrable lebesgue f}
  `{!IsCIntegrable lebesgue (fourier_transform f)} (x : R)
  (hc : prod (continuity_pt (fun y => Re (f y)) x) (continuity_pt (fun y => Im (f y)) x))
  : f x = Cintegral lebesgue (fun t => fourier_transform f t * Cconj (fourier_char t x)).
Theorem fourier_inversion (f : R -> C) `{!IsCIntegrable lebesgue f}
  `{!IsCIntegrable lebesgue (fourier_transform f)}
  : ae_eq lebesgue f
      (fun x => Cintegral lebesgue (fun t => fourier_transform f t * Cconj (fourier_char t x))).
Corollary fourier_injective (f : R -> C) `{!IsCIntegrable lebesgue f}
  (h0 : forall t, fourier_transform f t = 0)
  : ae_eq lebesgue f (fun _ => 0).
```

**Already in Quince.**

- `ComplexExp.Cexp`, `Cexp_Ci`; `ComplexModulus.Cconj`, `Cmod`,
  `Cmod_mult`, `Cmod_triangle`, `Cmod_le_parts`, `Rabs_Re_le`,
  `Rabs_Im_le`; `Complex.C_of_R`, `Ci`, `C_norm_sq`.
- `Fubini.fubini` (both orders under `HasTrChoice 0 nat`) with
  `ProductSigma.measurable_fst`, `measurable_snd`;
  `MeasurableReal.measurable_real_mult`;
  `DominatedConvergence.dominated_convergence`;
  `ChangeOfVariables.epushforward`, `integral_pushforward`;
  `SigmaFinite.Exhaustion`.
- `LpTelescope.lp_telescope_limit` and `LpComplete.lp_cauchy_limit`
  build the fast subsequence that `ae_subseq_of_l1_cv` exposes.
- `NormalDensity.normal_formula`, `normal_total`;
  `DensityMeasure.integral_piece_cv`, `dmeasure_top`;
  `Analysis/Gaussian.gaussian_integral`.
- `MeanValue.null_derivative_loc`;
  `IntegrationRules.RiemannInt_by_parts_continuous`.
- Section 22's hint "Fisher information and the Cramér–Rao bound"
  proposed `derivable_integral` (differentiation under the Lebesgue
  integral); it landed 2026-11-02 in `Measure/DerivableIntegral`, under
  `HasTrChoice 0 nat`, and 11.50 is an instance.

**Obstacles.**

- Step 1 is the bulk: none of its lemmas exists. The translation
  lemmas are where `HasTrChoice 0 nat` enters, through `lebesgue`.
- Section 22's "Characteristic functions and Lévy's continuity
  theorem" defines `char_fn Q t` with `E cos (t x)` and `E sin (t x)`;
  for a law with density `p`, it is `fourier_transform p (- t / (2 * pi))`
  read through `C_of_R`. Its `char_fn_normal` and `fourier_gaussian`
  are one computation up to a dilation: whichever lands first, derive
  the other by `fourier_dilate`, not by a second ODE argument. That
  hint's uniqueness step avoids this node, so neither waits on the
  other.
- `exp` in `gaussian` is the `Analysis/Exp` stub until known defect
  S5-8 lands; `Cexp` is the series. Nothing here mixes them, since the
  character is `cos` and `sin` by `Cexp_Ci`.
- Measurability of each integrand is built where it is used
  (`pitfalls.md`, Universes); on `R × R`, the product `t x` is
  `measurable_real_mult` of the projections, then `borel_continuous_R`
  for `cos`.
- Axler's own route through the Poisson kernel `P_y` avoids 11.50 and
  the Gaussian transform for inversion; its damping factor's transform
  is an elementary integral (11.48(b), 11.57). It is the fallback if
  step 5 stalls. The node names the Gaussian route, and the Gaussian
  transform is in the node anyway.
- The node's "inversion" is ambiguous between Mathlib's pointwise form
  (cheap: no continuity of translation, no subsequence) and Axler's
  almost-everywhere form; both are stated. Plancherel needs only the
  pointwise form, since `f ∗ φ_e` is continuous.

**Split.** (a1) `Measure/ComplexIntegral`, `Measure/LebesgueInvariance`,
the exhaustion and `ae_subseq_of_l1_cv`; (a2) the line form of
`ContinuousDense` and `translate_continuous_lp`, after section 26 (b1);
(a3) `Fourier/Transform`: definition, bound, continuity, decay,
translation and dilation, multiplication formula; (a4) the Gaussian,
after `derivable_integral`; (a5) inversion, both forms. Five batches.

**Checked against.** Axler, pp. 363–375 (text; pp. 365, 374 and 375
rendered); Mathlib's `Analysis/Fourier/Inversion.lean`, module docstring
and statement names (source, master branch, fetched 2026-10-21); the
statements typechecked at `05b6a89`.

## Fourier transform (b)

**Statements.** Axler, 11.82 (Plancherel, p. 375): for
`f ∈ L¹(R) ∩ L²(R)`, `‖f̂‖₂ = ‖f‖₂`. The proof first takes `f̂ ∈ L¹`
and computes `‖f‖² = ∫ (f̂)^(x) g(x) dx = ∫ f̂ ĝ` with
`g(x) = conj f(−x)`, by inversion and 11.59. It then smooths with
`P_y`: `f ∗ P_y` has transform `f̂ e^{−2πy|t|} ∈ L¹`, the left norms
converge by 11.74 and the right by monotone convergence. 11.86
(p. 376) extends `f ↦ f̂` from the dense `L¹ ∩ L²` to a bounded
operator on `L²(R)` (Axler's Exercise 14 in section 6C), an isometry.

**Route.**

1. The case `f̂ ∈ L¹`: Axler's computation, with (a)'s
   `fourier_inversion_at`, `fourier_multiplication`, reflection and
   conjugation; in parts, `C_norm_sq`.
2. Smoothing by the Gaussian in place of `P_y`:
   `(f ∗ φ_e)^ = f̂ · e^{−πe²t²}` (`fourier_gauss_smooth`, from
   `fourier_multiplication` at a translate of `φ_e`), which is in `L¹`
   because `f̂` is bounded. `f ∗ φ_e → f` in `L²` as 11.74 at `p = 2`:
   Cauchy–Schwarz against the probability `φ_e(t) dt`, then
   `translate_continuous_lp`. The right side increases to `‖f̂‖²` by
   monotone convergence, since `e^{−πe²t²}` increases as `e` falls.
3. Complex `L²` as pairs of real classes: `L2C` with
   `l2c_inner u v = ⟨Re u, Re v⟩ + ⟨Im u, Im v⟩`, the real part of the
   complex inner product.
4. Density: `f · 1_{[−n, n)}` is in `L¹ ∩ L²` (Hölder on a set of finite
   measure) and tends to `f` in `L²` by dominated convergence.
5. Extension: an isometry on a dense subset of a complete space extends
   uniquely. The general lemma is absent from `Topology/`; `L²`'s
   completeness is `ishilbert_l2`.

**Lemmas in build order.**

```coq
(* Fourier/Plancherel; over `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} *)
Definition L2C : Type := (Lp lebesgue 2 * Lp lebesgue 2)%type.
Definition l2c_of (g : R -> C) (r : IsLp lebesgue 2 (fun x => Re (g x)))
  (i : IsLp lebesgue 2 (fun x => Im (g x))) : L2C
  := (lp_class lebesgue 2 (Build_LpFun lebesgue 2 _ r),
      lp_class lebesgue 2 (Build_LpFun lebesgue 2 _ i)).
Definition l2c_inner (u v : L2C) : R
  := l2_qinner lebesgue (fst u) (fst v) + l2_qinner lebesgue (snd u) (snd v).

(* with (f : R -> C) `{!IsCIntegrable lebesgue f}
   (r : IsLp lebesgue 2 (fun x => Re (f x))) (i : IsLp lebesgue 2 (fun x => Im (f x))) *)
Lemma fourier_gauss_smooth (e t : R) (he : 0 < e)
  : fourier_transform (gauss_smooth f e) t = fourier_transform f t * C_of_R (gaussian (e * t)).
Lemma gauss_approx_l2
  : Un_cv (fun n => integral lebesgue
             (fun x => C_norm_sq (gauss_smooth f (/ INR (S n)) x - f x))) 0.
Lemma plancherel_inverse_case `{!IsCIntegrable lebesgue (fourier_transform f)}
  : integral lebesgue (fun t => C_norm_sq (fourier_transform f t))
    = integral lebesgue (fun x => C_norm_sq (f x)).
Theorem plancherel_re : IsLp lebesgue 2 (fun t => Re (fourier_transform f t)).
Theorem plancherel_im : IsLp lebesgue 2 (fun t => Im (fourier_transform f t)).
Theorem plancherel
  : integral lebesgue (fun t => C_norm_sq (fourier_transform f t))
    = integral lebesgue (fun x => C_norm_sq (f x)).

Theorem l1_l2_dense (u : L2C) (eps : R) (he : 0 < eps)
  : merely {g : R -> C & {_ : IsCIntegrable lebesgue g &
      {r : IsLp lebesgue 2 (fun x => Re (g x)) & {i : IsLp lebesgue 2 (fun x => Im (g x)) &
        l2c_inner (fst u - fst (l2c_of g r i), snd u - snd (l2c_of g r i))
                  (fst u - fst (l2c_of g r i), snd u - snd (l2c_of g r i)) < eps * eps}}}}.
Theorem fourier_l2
  : {F2 : L2C -> L2C & prod (forall u, l2c_inner (F2 u) (F2 u) = l2c_inner u u)
      (forall (g : R -> C) (c : IsCIntegrable lebesgue g)
              (r : IsLp lebesgue 2 (fun x => Re (g x))) (i : IsLp lebesgue 2 (fun x => Im (g x))),
         F2 (l2c_of g r i)
         = l2c_of (fourier_transform g) (plancherel_re g r i) (plancherel_im g r i))}.
```

**Already in Quince.**

- `L2Hilbert.l2_qinner`, `isinnerproduct_l2`, `ishilbert_l2`,
  `l2_inner_dist`, and its `plus_l2` and `neg_l2` instances;
  `LpSpace.lp_class`, `Build_LpFun`.
- `Holder.holder`, `L2Inner.islp_rind` for step 4;
  `Measure/Integral`'s monotone convergence for step 2.
- (a)'s `fourier_inversion_at`, `fourier_multiplication`,
  `integral_reflect`, `gauss_smooth`, `translate_continuous_lp`.

**Obstacles.**

- Quince has no complex Hilbert space. `L2C` is a real Hilbert space,
  and complex linearity is real linearity plus commuting with
  `(u, v) ↦ (−v, u)`. Section 27's normed spaces (a), which make `C` an
  instance, may give a better carrier; until then the pair is enough.
- The isometric extension (step 5) needs a general Topology lemma that
  does not exist; it serves section 27 too. Completeness takes
  `HasTrChoice 0 nat` (`ishilbert_l2`).
- `fourier_l2` names the parts' `L²` proofs `plancherel_re` and
  `plancherel_im` inside its statement, so those two must be
  transparent enough to state, or the agreement is stated up to
  `ae_eq`.
- Axler's 11.87 (unitarity, `F⁴ = I`) is outside the row.

**Split.** (b1) Plancherel on `L¹ ∩ L²`, steps 1–2; (b2) the extension,
steps 3–5, with the Topology lemma. Two batches, after (a5).

**Checked against.** Axler, 11.82–11.87, pp. 375–377 (text; p. 375
rendered); the statements typechecked at `05b6a89`.
