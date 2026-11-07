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
The measure foundations these nodes use are present, as rows of section
13. "Lebesgue measure on `R` (c1)" is `Measure/LebesgueTranslate` and
`IntegralTranslate` (`lebesgue_translate`, `lebesgue_dilate`,
`integral_translate`, `integrable_translate`); (c2) is
`Measure/IntegralDilate` (`integral_dilate`, `integrable_dilate`,
`integral_reflect`, for any `c ≠ 0`, with `/ Rabs c`). "Density in `Lᵖ`
(c)" is `Measure/ContinuousDense` (`continuous_dense_lp`,
`continuous_dense_lp_interval`), and (d) is `Measure/LpTranslate` and
`TranslateContinuous` (`lp_translate_small`, `lp_translate_uniform`). No
node here waits on them.

Axler, *Measure, Integration & Real Analysis* (GTM 282, 2020), is read
in the author's PDF dated 12 June 2026; Lebl, *Basic Analysis II*, in
version 6.3 (15 May 2026). Page numbers are the printed ones.

Fourier series (a) and (b) landed on 2026-11-06. Two choices there matter below.
`circle_measure` is `with_density lebesgue (rind circle_set)`, not `restrict lebesgue
(ico (- pi) pi)`, because the integral lemmas of `Measure/WithDensity` apply to it; a
statement proposed below over `restrict` reaches it through `integral_with_density` and
`integrable_with_density`, for measurable functions. `trig n` is `trig_code (trig_half
n)`, a product `/ sqrt pi * sin (INR (S k) * x)` or `trig_norm k * cos (INR k * x)`, so
the constant `trig 0` is `/ sqrt (2 * pi) * cos (INR 0 * x)`. Where a hint below says
"(b)'s", it means `Fourier/KernelProduct`, `PartialSums`, `MeanPolynomial`, `Periodic` and `Fejer`, with density from
section 13's `Measure/ContinuousDense` (`continuous_dense_lp`, `continuous_dense_lp_interval`).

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

1. Measure foundations are present: translation, reflection and dilation
   invariance of `lebesgue` and of its integrals (`Measure/IntegralTranslate`,
   `LebesgueVecInvariant`, `IntegralDilate`); `exhaustion_lebesgue`, by
   `[−(k+1), k+1]`, for `Fubini` (`Measure/LebesgueVec`);
   `continuous_dense_lp`; and continuity of translation in `Lᵖ`,
   `lp_translate_small`, which bounds `‖f − f(· − h)‖ₚ` for small `h`.
2. Complex integrals as pairs: landed as (a1) on 2026-11-06, `Measure/ComplexIntegral`
   (`IsCIntegrable mu g`, `Cintegral mu g`, `Cmod_Cintegral_le`, `Cintegral_plus`,
   `Cintegral_scal`, `Cintegral_of_R`) and `Measure/L1Subsequence` (`ae_subseq_of_l1_cv`).
3. The transform: landed as (a2) on 2026-11-06, `Fourier/Transform` (`fourier_char`,
   `fourier_transform`, `fourier_transform_bound`, `fourier_transform_minus`,
   `Cintegral_translate`, `Cintegral_dilate`) and `Fourier/TransformDecay`
   (`fourier_transform_uniform`, `riemann_lebesgue_line`, `integral_window_cv`).
4. Translation, modulation and dilation landed with step 3, `fourier_dilate` for any `b <> 0`
   with `/ Rabs b`, as Axler's 11.55(c). The multiplication formula landed as (a2b) on 2026-11-06,
   `Fourier/Multiplication` (`fourier_multiplication`), over `Measure/ComplexFubini`
   (`integrable_prod_mult`, `cintegrable_prod_mult`, `Cintegral_fubini`).
5. The Gaussian landed as (a3) on 2026-11-06, `Fourier/Gaussian` (`gaussian`,
   `integrable_gaussian`, `integral_gaussian`, `fourier_gaussian`, `integral_gaussian_mult`),
   by a dilation of `Probability/NormalTrig`'s `normal_expect_cos` and `normal_expect_sin`,
   not a second differential equation. 11.50 landed with it, `Fourier/TransformDerivative`
   (`fourier_deriv`).
6. Inversion at a continuity point landed as (a4a) on 2026-11-06, `Fourier/GaussKernel`
   (`gauss_kernel`, `gauss_smooth`, `integral_kernel_shift`, `fourier_gauss_damped`),
   `Fourier/GaussApprox` (`integrable_shift`, `gauss_smooth_cv_real`) and `Fourier/Inversion`
   (`damped_cv`, `fourier_inversion_at`). `gauss_smooth_cv_real` does not split at `|s| = δ`
   with a tail of `φ_e`: the part of `h` near `x` is bounded, so dominated convergence takes it
   (`bounded_near_cv`), and the kernel is at most `e / (π d²)` on the rest (`vanishing_near_cv`).
7. For Axler's almost-everywhere form, (a4b): `f ∗ K_e → f` in `L¹` (as 11.74, by step 1's
   continuity of translation), and a subsequence converges almost everywhere.

**Lemmas in build order.**

```coq
(* the remaining lemmas are (a4b)'s, over Fourier/GaussKernel and Fourier/GaussApprox *)
Theorem gauss_approx_l1 (f : R -> C) `{!IsCIntegrable lebesgue f}
  : Un_cv (fun n => integral lebesgue
             (fun x => Cmod (gauss_smooth f (/ INR (S n)) x - f x))) 0.
Theorem fourier_inversion (f : R -> C) `{!IsCIntegrable lebesgue f}
  `{!IsCIntegrable lebesgue (fourier_transform f)}
  : ae_eq lebesgue f
      (fun x => Cintegral lebesgue (fun t => fourier_transform f t * Cconj (fourier_char t x))).
Corollary fourier_injective (f : R -> C) `{!IsCIntegrable lebesgue f}
  (h0 : forall t, fourier_transform f t = 0)
  : ae_eq lebesgue f (fun _ => 0).
```

The route for `gauss_approx_l1`, one real part at a time, for fixed `e` with
`F(x, u) = h(x − e u) G(u)`: `F` is integrable on the plane, by Tonelli integrating `x` first;
so is `D = F − h(x) G(u)`, by `integrable_prod_mult`; `|(h ∗ K_e)(x) − h x| ≤ ∫ |D(x, u)| du`, by
`integral_kernel_shift`, `integrable_shift` and `integral_gaussian`; `fubini_l` and `fubini_r`
swap the order; `∫ |D(x, u)| dx = G(u) ω(e u)`, with `ω(v) = ‖h(· − v) − h‖₁` (`lp_norm_one`); and
`∫ G(u) ω(e_n u) du → 0` by dominated convergence, with `lp_translate_small` and the bound
`ω ≤ 2 ‖h‖₁`. `fubini_integrable_l` gives `h ∗ K_e` integrable, which `ae_subseq_of_l1_cv` needs.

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

- **`F` integrable on the plane, the open step of (a4b).** Tried on 2026-11-06, with the Gaussian
  replaced by any non-negative integrable `g`. These checked, each with its own
  `` `{HasTrChoice 0 nat} `` binder: `lintegral_translate`, through `lintegral_pushforward` and
  `epushforward_translate`; the section integral
  `∫ of_real (A (x − e u) * g u) dx = of_real r * of_real (g u)` from
  `∫ of_real A = of_real r`; and `plane_finite`, finiteness on the plane from that section integral
  by `tonelli_r`, with `F` a binder. Applying `plane_finite` to the section integral of `|h|`, for
  one `h` with `IsIntegrable lebesgue h`, did not end in 90 s, with `F` a `Definition` over the
  Gaussian or a `fun` over `g`; under `with_strategy opaque [lintegral]` it did not end in 60 s.
  The cause is not established; a universe clash is the guess, since earlier forms of the same
  step failed with one. Untried: a translation lemma on `lintegral` that does not go through
  `epushforward`, and a shear of `prod_measure`.

**Split.** (a1), landed; (a2) `Fourier/Transform`: definition, bound, continuity, decay,
translation and dilation, multiplication formula; (a3) the Gaussian, landed; (a4a) inversion at a
continuity point, landed; (a4b) the `L¹` limit and inversion almost everywhere. One batch left.

**Checked against.** Axler, pp. 363–375 (text; pp. 365, 374 and 375
rendered); Mathlib's `Analysis/Fourier/Inversion.lean`, module docstring
and statement names (source, master branch, fetched 2026-10-21; docstring reread 2026-11-06 at the
pinned checkout); (a4b)'s statements typechecked at `05b6a89` and not since. Axler's 11.74 and 11.76
reread in the extracted text, pp. 388 and 389 of the PDF, 2026-11-06.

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
   `lp_translate_small`. The right side increases to `‖f̂‖²` by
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
  `integral_reflect`, `gauss_smooth`, `lp_translate_small`.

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
steps 3–5, with the Topology lemma. Two batches, after (a4a).

**Checked against.** Axler, 11.82–11.87, pp. 375–377 (text; p. 375
rendered); the statements typechecked at `05b6a89`.
