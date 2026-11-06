# Hints: 25. Complex analysis

Hints for the absent original nodes of section 25 of the
[concept map](../concept-map/25-complex-analysis.md);
[README.md](README.md) says what a hint holds. The statements below
typecheck, with their proofs `Admitted`, against `05b6a89`, in one
scratch file that imports `Analysis/Complex`, `ComplexModulus`,
`ComplexCauchy`, `ComplexSeries`, `ComplexPowerSeries`, `ComplexExp`,
the integration files of section 5, `TrigDerivative`, `TrigIdentities`,
`Pi`, `Tan`, `Radius`, `RealPower`, `Sqrt`, `IntermediateValue`,
`PolyFun`, and `Algebra/Polynomial`, `PolyRing`, `PolyEval`,
`PolyDegree`.

The complex limit, derivative, power series derivative and integrals along
paths are in `Complex/`, whose rows (a), (b) and (c) of section 25 landed on
2026-11-05; "(1b)" and "(1c)" below name rows (b) and (c), and "row 1" names
the three together. The hints follow section 5's style: functions are total
(`C -> C`, `R -> C`), hypotheses restrict them to a disc or an interval, and
a derivative is a function passed in, as `FTC_Riemann` takes `F` and `f`.

## Cauchy's theorem for a disc (Goursat) and the integral formula; holomorphic functions analytic; Cauchy's estimates

**Statements.**

- Tao, *Math 246A, Notes 3: Cauchy's theorem and its consequences*
  (blog notes, 2016-10-02), read in the page's text: Theorem 8
  (Goursat): `f` holomorphic on an open set containing a closed,
  possibly degenerate, triangle has zero integral round it;
  Corollary 13 (local Cauchy theorem): on a convex open set `f` has an
  antiderivative and zero integral on closed curves; Theorem 17 (the
  integral formula, special case) `f(z₀) = (1/2πi) ∫_γ f(z)/(z - z₀) dz`;
  Corollary 20: on a disc `f` is the sum of its power series with
  `aₙ = (1/2πi) ∮ f(z)/(z - z₀)ⁿ⁺¹ dz`; Corollary 29 (Cauchy
  inequalities): `|f⁽ⁿ⁾(z₀)| ≤ n! M / rⁿ` when `|f| ≤ M` on the circle.
- Beck et al., edition 1.6: Theorem 4.4.1 (p. 71), the integral formula
  at the centre for `f` holomorphic on an open set containing the closed
  disc; Theorem 8.1.8 (p. 123); Corollary 8.1.13 (p. 124), the estimate.
  Beck proves Cauchy's theorem (4.3.4, p. 68) only for `f'` continuous
  and a homotopy with continuous second partials (p. 69), and has no
  Goursat argument; so the Goursat route is Tao's.
- Ahlfors, *Complex Analysis*, is cited by the row; no open copy was
  found, and nothing here was read in it.

**Route.**

1. Segments `Csegment z w t = z + t (w - z)` on `[0, 1]`, and the disc
   is convex. A triangle is three segments, so no area or interior is
   needed.
2. Goursat, with an exceptional point `p` at which `f` is only
   continuous. Split the triangle at the midpoints into four; the four
   boundary integrals sum to the whole. Choose one whose modulus is at
   least a quarter: comparisons of reals are decidable, so this is a
   function, not a choice. The nested triangles' vertices converge by
   `C_complete`. Near the limit `f(z) = f(z₀) + f'(z₀)(z - z₀) + o`,
   and the linear part has zero integral (it has a primitive, 1c), so
   the `n`-th integral is at most `ε · diam · perimeter / 4ⁿ`. Prove
   `|I| ≤ ε d L` for every `ε > 0`, which needs no contradiction, unlike
   Tao's proof. The exceptional point is this hint's suggestion (from memory,
   Ahlfors's chapter 4 allows exceptional points; unchecked):
   cut out a small triangle at `p`, whose integral is at most its
   perimeter times a bound of `f`.
3. Primitive on the disc: `F(z) = ∫_[c, z] f`. Goursat on the triangle
   `c, z, z + h` gives `F(z + h) - F(z) = ∫_[z, z+h] f`, and continuity
   of `f` at `z` gives `F' = f`. FTC along a path (1c) then gives
   Cauchy's theorem for closed piecewise C¹ paths in the disc (Tao,
   Corollary 13, for the disc as the convex set).
4. Winding number of a circle about an interior point `w`: let
   `J(s) = ∮ dz / (z - w_s)` with `w_s = c + s (w - c)`.
   `param_derivative` on the parts gives
   `J'(s) = (w - c) ∮ dz / (z - w_s)²`, which is zero because
   `-1/(z - w_s)` is a primitive along the circle (FTC along a path),
   and `J(0) = 2πi` by (1c). This route is suggested here; Tao's
   Exercise 47 names the same idea for a different lemma.
5. The integral formula: `g(z) = (f(z) - f(w))/(z - w)`, with
   `g(w) = f'(w)`, is holomorphic off `w` and continuous at `w`; step 3
   with `p = w` gives `∮ g = 0`, and step 4 gives the formula.
6. Analytic: for `|z - c| < r`, expand `1/(ζ - z)` as a geometric
   series in `(z - c)/(ζ - c)`, uniformly on the circle, and integrate
   termwise. This needs a lemma that section 5 lacks: the integral of
   a uniform limit (`RiemannInt_cvu`), applied to real and imaginary
   parts. Then `f'` is a power series too, by (1b), so it is
   holomorphic.
7. The estimate is the bound of (1c) alone: `|2πi a_k| ≤ (M/rᵏ⁺¹) · r · 2π`.
   State it for the coefficients and with `M` bounding `f` only on the
   circle, as Tao's Corollary 29 does; rows 3 and 4 need exactly that
   form. The derivative form `k! a_k = f⁽ᵏ⁾(c)` follows from repeated
   (1b) and is not needed by the later rows.

**Lemmas in build order.**

```coq
Definition Csegment (z w : C) (t : R) : C := z + C_of_R t * (w - z).
Definition Csegment' (z w : C) (t : R) : C := w - z.
Lemma Cdisc_convex (c z w : C) (r t : R) (hz : Cdisc c r z) (hw : Cdisc c r w)
  (t0 : 0 ≤ t) (t1 : t ≤ 1) : Cdisc c r (Csegment z w t).
Lemma Csegment_C1 (z w : C) : IsC1On (Csegment z w) (Csegment' z w) 0 1.

(* in a section with `{ExcludedMiddle} *)
Theorem goursat (f f' : C -> C) (c p : C) (r : R)
  (hf : forall z, Cdisc c r z -> z <> p -> C_derivable_pt_lim f z (f' z))
  (hp : C_continuous_at f p)
  (z1 z2 z3 : C) (h1 : Cdisc c r z1) (h2 : Cdisc c r z2) (h3 : Cdisc c r z3) (I1 I2 I3 : C)
  (e1 : has_path_integral f (Csegment z1 z2) (Csegment' z1 z2) 0 1 I1)
  (e2 : has_path_integral f (Csegment z2 z3) (Csegment' z2 z3) 0 1 I2)
  (e3 : has_path_integral f (Csegment z3 z1) (Csegment' z3 z1) 0 1 I3)
  : I1 + I2 + I3 = 0.
Theorem disc_primitive (f f' : C -> C) (c p : C) (r : R)
  (hf : forall z, Cdisc c r z -> z <> p -> C_derivable_pt_lim f z (f' z))
  (hp : C_continuous_at f p)
  : {F : C -> C & forall z, Cdisc c r z -> C_derivable_pt_lim F z (f z)}.
Theorem cauchy_disc (f f' : C -> C) (c p : C) (r : R)
  (hf : forall z, Cdisc c r z -> z <> p -> C_derivable_pt_lim f z (f' z))
  (hp : C_continuous_at f p)
  (g g' : R -> C) (a b : R) (ts : list R) (hg : IsPiecewiseC1 g g' a ts b) (hcl : g b = g a)
  (hin : forall t, a ≤ t -> t ≤ b -> Cdisc c r (g t))
  : has_path_integral f g g' a b 0.
Theorem winding_circle (c w : C) (r : R) (hw : Cmod (w - c) < r)
  : has_path_integral (fun z => / (z - w)) (Ccircle c r) (Ccircle' r) 0 (2 * pi)
      (C_of_R (2 * pi) * Ci).
Theorem cauchy_integral_formula (f f' : C -> C) (c : C) (R0 r : R) (hrR : r < R0)
  (hf : holomorphic_on (Cdisc c R0) f f') (w : C) (hw : Cmod (w - c) < r)
  : has_path_integral (fun z => f z / (z - w)) (Ccircle c r) (Ccircle' r) 0 (2 * pi)
      (C_of_R (2 * pi) * Ci * f w).
Lemma RiemannInt_cvu (fn : nat -> R -> R) (f : R -> R) (a b : R) (hab : a ≤ b)
  (h : cvu fn f a b) (pn : forall n, Riemann_integrable (fn n) a b)
  (pf : Riemann_integrable f a b)
  : Un_cv (fun n => RiemannInt (fn n) a b (pn n)) (RiemannInt f a b pf).
Theorem holomorphic_analytic (f f' : C -> C) (c : C) (R0 r : R) (hr : 0 < r) (hrR : r < R0)
  (hf : holomorphic_on (Cdisc c R0) f f') (a : nat -> C)
  (ha : forall k, has_path_integral (fun z => f z / npow (z - c) (S k)) (Ccircle c r) (Ccircle' r)
                    0 (2 * pi) (C_of_R (2 * pi) * Ci * a k))
  (z : C) (hz : Cmod (z - c) < r)
  : C_infinite_sum (C_ps_term a (z - c)) (f z).
Corollary holomorphic_deriv_holomorphic (f f' : C -> C) (c : C) (R0 : R)
  (hf : holomorphic_on (Cdisc c R0) f f')
  : {f'' : C -> C & holomorphic_on (Cdisc c R0) f' f''}.
Theorem cauchy_estimate (f : C -> C) (c : C) (r M : R) (hr : 0 < r) (k : nat) (a : C)
  (ha : has_path_integral (fun z => f z / npow (z - c) (S k)) (Ccircle c r) (Ccircle' r)
          0 (2 * pi) (C_of_R (2 * pi) * Ci * a))
  (hM : forall t, 0 ≤ t -> t ≤ 2 * pi -> Cmod (f (Ccircle c r t)) ≤ M)
  : Cmod a ≤ M / pow r k.
```

**Already in Quince.**

- `ComplexCauchy.C_complete` for the nested triangles' limit point.
- `GeometricSeries.GP_infinite` is real; the complex geometric sum of
  step 6 is short from `Cmod_npow` and `C_sum_cv_abs`.
- `UniformConvergence.cvu` and `weierstrass_m`; the integral of a uniform limit
  is `IntegralUniform.RiemannInt_cvu`.
- Everything of (1c).

**Obstacles.**

- `ExcludedMiddle` throughout, through the integrals.
- Proofs by contradiction are avoidable in step 2 (decidable
  comparisons, `|I| ≤ ε` for all `ε`); Tao's own Exercise 10, which asked
  for this through compactness, was withdrawn by its author as harder
  than expected, so do not take that route.
- The row's "Li and Paulson, ITP 2016, for shapes": their paper shows
  only the global, homologous Cauchy theorem it ports from HOL Light
  (p. 3, `Cauchy_theorem_global`), not the disc or triangle forms. Tao's
  Notes 3 are added to the row as the source of the Goursat route.
- The general Cauchy theorem (homotopy or homology form) is not in any
  row; this row stays on discs, and row 5 works on circles only.

**Split.** (2a) segments, Goursat with an exceptional point, the
primitive and Cauchy's theorem on a disc; (2b) the winding number of a
circle and the integral formula; (2c) the integral of a uniform limit,
power series expansion, `f'` holomorphic, the estimate. Three batches;
"row 2" names the three together.

(2a) landed on 2026-11-06. Route steps 1-3 are done, with `goursat`,
`disc_primitive` and `cauchy_disc` as stated below, and `has_segment_integral f
z w I` for the path integral along `Csegment z w`. Step 2 needed two things it
does not name: a point inside the triangle is first made a vertex by a fan, and
three collinear points need their own case (`vertex_collinear`), since the
triangle cut from them may contain `p`. `disc_integral` is the primitive as a
function, and `disc_integral_derivable` its derivative, for step 5 and later.

(2b) landed on 2026-11-06, in `Complex/CWinding` and `CIntegralFormula`. Step 4
was not done by `param_derivative`: since `1/(z - w)²` has a primitive along the
circle, the integrals at `w₁` and `w₂` differ by at most `K |w₁ - w₂|²`
(`winding_quadratic`), and the midpoint halves `K` (`winding_halve`), so no
integral depending on a parameter is differentiated. Step 5 is as written, with
`C_slope` as `g`. `cauchy_integral_formula` has no `hr`, which `hw` implies.

(2c) landed on 2026-11-06, in `Analysis/IntegralUniform`, `Complex/CCoefficient`,
`CAnalytic` and `CAnalyticDeriv`, with the statements below. Step 6 needed no
limit under an integral: the geometric sum stops at `n`, its remainder is
written out (`analytic_remainder`), and `Ccircle_integral_bound` bounds it, so
`RiemannInt_cvu` is proved only because the row names it and row 5's route uses
it. `Ccircle_coef` gives the coefficients that `holomorphic_analytic` takes as a
hypothesis, and `analytic_coef_bounded` bounds them at the radius.

**Checked against.** Tao, Notes 3 (2016-10-02): Theorem 8, Exercise 10,
Corollaries 11, 13, 20, 29, Theorem 17 with its proof, and Exercise 47
(page text); Beck et al., edition 1.6, pp. 68–69, 71 (rendered), 123,
124 (rendered); Li and Paulson, p. 3 (text); Ahlfors not read; the
statements typechecked at `05b6a89`.

## Liouville (b): the identity theorem and the maximum modulus principle on a disc; the mean value (split 2026-11-06)

Liouville (a) landed as `Complex/CPsIdentity` and `CLiouville`: `C_ps_identity`,
`C_ps_unique`, `C_radial_seq`, `liouville`. It departs from this hint's step 2: no
case split and no `g_k`. The first coefficient is zero by continuity of the sum at the
centre, and the series is then divided by `z - c` once (`C_ps_shift_sum`), so
`C_ps_identity` takes no `ExcludedMiddle` and decides nothing.

Liouville (b) landed as `Analysis/IntegralPositive`, `Complex/CIdentityDisc` and
`CMaxModulus`. It departs from the route below in three places. Step 3 uses a finite
chain of balls of one radius along the segment, with `archimedes`, not a least upper
bound. `RiemannInt_nonneg_zero` needs `a < b`: the form below is false at `a = b`.
`identity_disc` needs no `hin`, and step 5 needs no case `a = 0`; `max_modulus_disc`
reaches every point through `identity_disc` from points of one radius, so no polar form.

**Statements.** Beck et al., edition 1.6: Corollary 5.3.4 (Liouville,
p. 86): a bounded entire function is constant. Theorem 8.2.1
(p. 125): a zero of a holomorphic function either has `f ≡ 0` on a disc
about it or is isolated, `f = (z - a)ᵐ g` with `g(a) ≠ 0`. Theorem 8.2.2
(p. 126): on a region, zeros at a sequence of distinct points converging
in the region make `f ≡ 0`. Corollary 4.4.2 (pp. 71–72): the mean value
over a circle. Theorem 8.2.4 (maximum modulus, p. 127): nonconstant
holomorphic `f` on a region has no weak relative maximum of `|f|`. Tao,
Notes 3: Theorem 30 (Liouville, from Corollary 29 with `n = 1`),
Corollaries 25 and 26 (analytic continuation, isolated zeros).

**Route.**

1. Liouville through coefficients, without derivatives: expand at `0`
   on the circle of any radius `r` (row 2); the coefficients do not
   depend on `r`, by uniqueness of power series coefficients (step 2
   with the difference series); `cauchy_estimate` gives
   `|a_k| ≤ M / rᵏ` for all `r`, so `a_k = 0` for `k ≥ 1` and
   `f z = a₀ = f 0`.
2. Identity theorem for a power series: show `a_k = 0` by strong
   induction. If `a₀ = … = a_{k-1} = 0`, the sum is `(z - c)ᵏ g_k(z)`
   with `g_k` a power series, `g_k(c) = a_k`; were `a_k ≠ 0`, continuity
   of `g_k` at `c` would forbid zeros `uₙ ≠ c` near `c`. Paths in `C`
   are decidable, so each step decides `a_k = 0` and no
   `ExcludedMiddle` is needed; this is Beck's case split (p. 126) done
   one coefficient at a time.
3. On a disc: zeros accumulating at `p` give `f = 0` near `p` (step 2
   and row 2's expansion at `p`). To reach a point `z` of the disc,
   take the least upper bound of the `s ∈ [0, 1]` such that `f`
   vanishes near every point of `[p, z]` up to `s`; at that point the
   expansion there again vanishes on a disc, so the bound is `1`. This
   is Tao's Corollary 25 argument (open, closed, connected) on a
   segment instead of a general region.
4. Mean value: the integral formula at `w = c`, with
   `dz = i r e^{it} dt`.
5. Maximum modulus on a disc, without Cauchy–Riemann (suggested here):
   with `a = f c`, the function `|a|² - Re (conj a · f(c + r e^{it}))`
   is continuous and nonnegative (since `|f| ≤ |a|`), and its integral
   is zero by step 4, so it vanishes; with `|f| ≤ |a|` this forces
   `f = a` on each circle (and `a = 0` forces `f = 0`).
   `RiemannInt_nonneg_zero` is a new real lemma.

**Lemmas in build order.**

```coq
Theorem C_ps_identity (a : nat -> C) (r : R) (c : C) (f : C -> C)
  (hf : forall z, Cmod (z - c) < r -> C_infinite_sum (C_ps_term a (z - c)) (f z))
  (u : nat -> C) (hu : C_cv u c) (hne : forall n, u n <> c) (hin : forall n, Cmod (u n - c) < r)
  (hz : forall n, f (u n) = 0) (k : nat) : a k = 0.
(* in a section with `{ExcludedMiddle} *)
Theorem liouville (f f' : C -> C) (hf : forall z, C_derivable_pt_lim f z (f' z)) (M : R)
  (hM : forall z, Cmod (f z) ≤ M) (z : C) : f z = f 0.
Theorem identity_disc (f f' : C -> C) (c : C) (R0 : R) (hf : holomorphic_on (Cdisc c R0) f f')
  (p : C) (hp : Cdisc c R0 p) (u : nat -> C) (hu : C_cv u p) (hne : forall n, u n <> p)
  (hin : forall n, Cdisc c R0 (u n)) (hz : forall n, f (u n) = 0)
  (z : C) (hzd : Cdisc c R0 z) : f z = 0.
Theorem mean_value_circle (f f' : C -> C) (c : C) (R0 r : R) (hr : 0 < r) (hrR : r < R0)
  (hf : holomorphic_on (Cdisc c R0) f f')
  : C_has_integral (fun t => f (Ccircle c r t)) 0 (2 * pi) (C_of_R (2 * pi) * f c).
Lemma RiemannInt_nonneg_zero (g : R -> R) (a b : R) (hc : continuous_on g a b)
  (h0 : forall t, a ≤ t -> t ≤ b -> 0 ≤ g t) (pr : Riemann_integrable g a b)
  (hI : RiemannInt g a b pr = 0) (t : R) (ht : a ≤ t) (ht' : t ≤ b) : g t = 0.
Theorem max_modulus_disc (f f' : C -> C) (c : C) (R0 : R) (hf : holomorphic_on (Cdisc c R0) f f')
  (hmax : forall z, Cdisc c R0 z -> Cmod (f z) ≤ Cmod (f c))
  (z : C) (hz : Cdisc c R0 z) : f z = f c.
```

**Already in Quince.**

- Row 2's `holomorphic_analytic` and `cauchy_estimate`; row 1's (1b).
- `Reals/Completeness.completeness` for step 3's bound, as
  `IntermediateValue.ivt_zero` uses it.
- `Pi.pi_pos`; `ComplexModulus.Cmod_conj`, `Cmult_conj`.

**Obstacles.**

- Beck's and Tao's forms are on regions (open, connected). Quince has
  no connectedness for subsets of `C`; this row is stated on discs.
  The region forms wait for a path-connected `U` and a chain-of-discs
  lemma, or for section 12's connectedness, and are not in the row.
- Section 27's Gelfand row needs Liouville for maps into a Banach
  space; the scalar form here suffices there with Hahn–Banach.

**Checked against.** Beck et al., edition 1.6, pp. 71–72, 86 (rendered),
125, 126 (rendered), 127; Tao, Notes 3, Theorem 30, Corollaries 25, 26
(page text); the statements typechecked at `05b6a89`.

## The fundamental theorem of algebra: by Liouville; and constructively, by Kneser's proof

**Statements.**

- Beck et al., edition 1.6: Proposition 5.3.1 (p. 85): for `p` of degree
  `d` with leading coefficient `a_d`,
  `½ |a_d| |z|ᵈ ≤ |p(z)| ≤ 2 |a_d| |z|ᵈ` for `|z|` large; Theorem 5.3.2
  (p. 85): every nonconstant polynomial has a root. Beck's proof uses
  only the integral formula at the centre (Theorem 4.4.1) on large
  circles; p. 86 announces a second proof by Liouville.
- Geuvers, Wiedijk and Zwanenburg, "A Constructive Proof of the
  Fundamental Theorem of Algebra without Using the Rationals", TYPES 2000
  proceedings, read in the authors' preprint (16 pp.; page numbers below
  are the preprint's): Lemma 3 (Main Lemma, p. 8): for `n > 0`,
  `ε > 0`, `a₀ > ε`, `a₁, …, a_{n-1} ≥ 0`, `a_n = 1`, there are `r > 0`
  and `k ∈ {1, …, n}` with `rⁿ < a₀`,
  `3^(-2n²) a₀ - 2ε < a_k rᵏ < a₀`, and
  `Σ_{i≠k} a_i rⁱ < (1 - 3⁻ⁿ) a_k rᵏ + 3ⁿ ε`. Lemma 4 (Kneser Lemma,
  pp. 9–10): with `q = 1 - 3^(-2n² - n)`, for every monic `f` of degree
  `n` and `c > |f(0)|` there is `z` with `|z|ⁿ < c` and `|f(z)| < q c`.
  Lemma 5 (p. 11): monic polynomials of positive degree have a root.
  Theorem 1 (pp. 12–13): every nonconstant polynomial has a root. They
  derive `k`-th roots in `C` from square roots and roots of odd-degree
  real polynomials (p. 6), citing Ebbinghaus et al., *Numbers*, and
  Littlewood (1941), which were not read.

**Route.**

(a) By Liouville, or Beck's direct form. A monic `P` of degree `d + 1`
with no root makes `1/P` entire (row 1's reciprocal rule and
`C_derivable_eval`). `cauchy_estimate` at `k = 0` on the circle of
radius `r`, with `|1/P| ≤ 2 / r^{d+1}` there (Proposition 5.3.1), gives
`|1/P(0)| ≤ 2 / r^{d+1}` for every large `r`, so `1/P(0) = 0`, which is
false. This is Beck's proof of 5.3.2; it needs no bound on the inner
disc, so no compactness. Liouville itself would need `1/P` bounded on a
closed disc, which needs the extreme value theorem in `C`. The
conclusion `~ (forall z, eval P z <> 0)` becomes `merely {z & …}` by
`ExcludedMiddle`.

(b) Kneser.

1. Square roots in `C`: the explicit formula with `sqrt` of
   `(|w| ± Re w)/2` and the sign of `Im w`, which is decidable.
2. Odd-degree real polynomials have a root: `ivt_zero` on `[-M, M]`,
   with `M` from a bound like Proposition 5.3.1, and
   `PolyFun.polyfun_eval` for continuity.
3. `k`-th roots, a way suggested here and not taken from the unread
   sources: write `k = 2ᵐ j` with `j` odd; take square roots `m` times;
   for odd `j` and `|u| = 1`, the real polynomial
   `t ↦ Im ((1 + i t)ʲ · conj u)` has odd degree when `Re u ≠ 0`, so
   step 2 gives `t` with `(1 + i t)ʲ = s u`, `s` real and nonzero; for
   odd `j`, `±(1 + i t) / |s|^{1/j}` is a root (`RealPower.power` gives
   `|s|^{1/j}`); `u = ±i` is direct. Decide `Re u = 0` by `R_decpaths`.
4. The Main Lemma is real arithmetic: GWZ build it from their Key
   Lemma (p. 7), the radii `r_j = 3⁻ʲ r₀`; their Lemma 1, the maximum
   "up to ε", is an exact maximum in Quince, where `<` is decidable.
5. Kneser Lemma: if `|f(0)| < q c` take `z = 0`; otherwise apply the
   Main Lemma to `a_i = |b_i|` and take
   `z = r · (k-th root of -(b₀/a₀)/(b_k/a_k))`, so that
   `|b₀ + b_k zᵏ| = a₀ - a_k rᵏ`, and the triangle inequality finishes.
6. Lemma 5: iterate on `f(z + zᵢ)`; `|z_{i+1} - zᵢ| < (qⁱ c)^{1/n}`
   makes `zᵢ` Cauchy, `C_complete` gives the limit, and continuity of
   `eval` gives a root. GWZ's Lemma 6 and Theorem 1 reduce the general
   case to the monic one without decidable equality; in Quince
   `C_decpaths` decides the top coefficient, so dividing by it suffices.

**Lemmas in build order.**

```coq
Lemma poly_lower_bound `{Funext} (P : poly (R := C)) (d : nat) (hP : IsMonicDeg P (S d))
  : merely {R0 : R & ((0 < R0)
      * (forall z, R0 ≤ Cmod z -> pow (Cmod z) (S d) / 2 ≤ Cmod (eval P z)))%type}.
Theorem fta_liouville `{ExcludedMiddle} `{Funext} (P : poly (R := C)) (d : nat)
  (hP : IsMonicDeg P (S d)) : merely {z : C & eval P z = 0}.

Lemma C_sqrt_exists (w : C) : {z : C & z * z = w}.
Lemma odd_degree_root `{Funext} (P : poly (R := R)) (d : nat) (hP : IsMonicDeg P (S (d + d)))
  : {x : R & eval P x = 0}.
Theorem C_root_exists (k : nat) (w : C) : {z : C & npow z (S k) = w}.
Lemma kneser_main (n : nat) (eps : R) (a : nat -> R) (he : 0 < eps) (h0 : eps < a O)
  (hpos : forall i, 0 ≤ a i) (hn : a (S n) = 1)
  : {r : R & {k : nat & ((0 < r) * (1 <= k)%nat * (k <= S n)%nat * (pow r (S n) < a O)
      * (a O / pow 3 (2 * (S n * S n))%nat - 2 * eps < a k * pow r k)%hierarchy
      * (a k * pow r k < a O)%hierarchy
      * (sum_range (fun i => a (S i) * pow r (S i)) (S n) - a k * pow r k
         < (1 - / pow 3 (S n)) * (a k * pow r k) + pow 3 (S n) * eps)%hierarchy)%type}}.
Theorem kneser_lemma `{Funext} (n : nat)
  : {q : R & ((0 < q) * (q < 1) * (forall (P : poly (R := C)), IsMonicDeg P (S n)
      -> forall c : R, Cmod (eval P 0) < c
      -> {z : C & ((pow (Cmod z) (S n) < c) * (Cmod (eval P z) < q * c)%hierarchy)%type}))%type}.
Theorem fta_monic `{Funext} (P : poly (R := C)) (n : nat) (hP : IsMonicDeg P (S n))
  : {z : C & eval P z = 0}.
Theorem fta `{Funext} (P : poly (R := C)) (n : nat) (hd : deg_lt P (S (S n)))
  (hc : pcoeff P (S n) <> 0) : {z : C & eval P z = 0}.
```

**Already in Quince.**

- `Algebra/Polynomial` (`poly`, `pcoeff`, `pclass`), `PolyEval.eval`,
  `PolyDegree` (`deg_lt`, `IsMonicDeg`, `pcoeff_mult_monic`),
  `PolyDivision`, `PolyRing`.
- `Analysis/Sqrt` (`sqrt_sqrt`, `sqrt_pos`), `RealPower.power` and
  `power_cancel_inv` for real roots, `IntermediateValue.ivt_zero` (a
  sigma type, no `ExcludedMiddle`), `PolyFun.polyfun_eval`.
- `ComplexCauchy.C_complete`, `ComplexModulus.Cmod_triangle`,
  `ComplexSeries.Cmod_npow`.

**Obstacles.**

- The point of (b) in Quince is a root as a sigma type with no
  `ExcludedMiddle`: `ivt_zero`, `sqrt`, `power` and `C_complete` take
  none, and `<` and paths in `R` and `C` are decidable. This is inferred
  from the files' hypotheses, not checked by an assumption audit. It
  still rests on the `exp` and `ln` axioms through `sqrt` and `power`
  until known defect S5-8 is fixed.
- The polar route to `k`-th roots would bring `ExcludedMiddle` back:
  `cos_pi` and the derivatives of `sin` and `cos` are under it. Hence
  step 3.
- Numerals: write `a O`, not `a 0`, for a real sequence at index zero
  (`0` reads in `hierarchy_scope`); `≤` on `nat` inside a statement
  needs `(… <= …)%nat` in ASCII; `3` and `2` are available, `n²` is
  `S n * S n` at `nat`.
- `IsCommutativeRing R` at `R` needs the `Field`, `OrderedRing` and
  `OrderedField` imports (`pitfalls.md`, Instance search).
- Scope: complex `k`-th roots and odd-degree real roots are in no row
  and are not section 9's polynomials; they are (4b1) here.

**Split.** (4a) the lower bound and the proof through the estimate,
after row 2 (Beck's proof needs row 2, not row 3; Liouville's form needs
row 3). (4b1) square roots, odd-degree real roots, `k`-th roots; (4b2)
the Main and Kneser Lemmas; (4b3) Lemma 5 and the general case. Four
batches; (4b) needs only section 5 and section 9, not rows 1–3.

**Checked against.** Beck et al., edition 1.6, pp. 85–86 (rendered);
Geuvers, Wiedijk and Zwanenburg, preprint pp. 6–13 (text), pp. 8–10
(rendered: the text extraction drops the exponents `2n²`, which the
rendered page shows); Ebbinghaus et al. and Littlewood not read; the
statements typechecked at `05b6a89`.

## Laurent series; the residue theorem on a circle; the argument principle and Rouché's theorem

**Statements.**

- Beck et al., edition 1.6: Definition 8.3.1 and Theorem 8.3.5
  (pp. 128–129): `f` holomorphic on `R₁ < |z - z₀| < R₂` is a Laurent
  series there, with `c_k = (1/2πi) ∮ f(w)/(w - z₀)ᵏ⁺¹ dw`. Definition
  9.2.1 (p. 144): the residue is `c₋₁`. Theorem 9.2.2 (Residue Theorem,
  p. 144): `∫_γ f = 2πi Σ Res`, over the singularities inside `γ`.
  Theorem 9.3.2 (Argument Principle, p. 148):
  `(1/2πi) ∫_γ f'/f = Z(f, γ) - P(f, γ)`, proved by writing
  `f'/f = Σ nⱼ/(z - zⱼ) - Σ mⱼ/(z - pⱼ) + g'/g`. Theorem 9.3.3
  (Rouché, p. 149): `|f| > |g|` on `γ` gives `Z(f + g, γ) = Z(f, γ)`,
  proved by a branch of `Log (1 + g/f)` along `γ`.
- Li and Paulson, ITP 2016, author's accepted version: the residue as
  the integral over small circles and `base_residue`, its independence
  of the radius (p. 4); `Residue_theorem` (p. 4); `argument_principle`
  (pp. 9–10) and the local factorization `f = (w - z)ⁿ g` (p. 10);
  `Rouche_theorem` (p. 14), whose proof sends `1 + g/f` into the disc of
  radius 1 about 1.

**Route.**

1. Radius independence: for `f` holomorphic on an annulus,
   `I(r) = ∫₀^{2π} f(c + r e^{it}) i r e^{it} dt` has
   `I'(r) = ∫₀^{2π} ∂_t [f(c + r e^{it}) e^{it}] dt = 0` by
   `param_derivative` and the periodicity of the circle. This needs `f'`
   continuous, which row 2's `holomorphic_deriv_holomorphic` gives
   locally. Suggested here, instead of Li and Paulson's keyhole path
   (p. 5), which needs the homologous Cauchy theorem.
2. Laurent: for `z` in the annulus and `r₁ < |z - c| < r₂`, apply step 1
   to `(f(w) - f(z))/(w - z)` (holomorphic at `w = z` by row 2's
   expansion at `z` and (1b)); `winding_circle` gives `2πi` on the outer
   circle, and `cauchy_disc` on the disc `|w - c| < |z - c|` gives `0` on
   the inner one. Expand both geometric series and integrate termwise
   (`RiemannInt_cvu`); step 1 again moves both coefficient integrals to
   one radius `r`.
3. Residue theorem on a circle, poles first: near each `p`,
   `f = g/(z - p)ᵐ` with `g` holomorphic; subtract the principal parts
   (finite sums of `(z - p)^(-j)`), whose circle integrals are
   `2πi · res` (`winding_circle`) and `0` for `j ≥ 2` (primitive
   `-(z-p)^(1-j)/(j-1)`, FTC along a path); the rest has removable
   singularities, so `cauchy_disc` gives `0` (with one exceptional point
   at a time, or by removing all of them first). Essential
   singularities need infinite principal parts from step 2; that is a
   second batch.
4. Argument principle on a circle, as Beck's proof: for
   `f = (Π (z - aⱼ)) g` with `g` holomorphic and nonzero on the disc,
   `f'/f = Σ 1/(z - aⱼ) + g'/g`; `winding_circle` gives `2πi` each, and
   `g'/g` is holomorphic, so `cauchy_disc` gives `0`. Zeros are counted
   by repetition in the list.
5. The factorization exists when `f` has no zero on the circle: row 3's
   isolated zeros (Beck 8.2.1) and compactness of the closed disc give
   finitely many zeros. This is the classical step, under
   `ExcludedMiddle`, and stated as `merely`.
6. Rouché: on the circle, `(f + g)'/(f + g) = f'/f + h'/h` with
   `h = 1 + g/f`, and `|h - 1| < 1` there. A primitive of `h'/h` along
   the circle is `L(h(z))` with `L(1 + u) = Σ (-1)ᵏ⁺¹ uᵏ / k` for
   `|u| < 1` (suggested here instead of a branch of `Log`: (1b) gives
   `L'(1 + u) = 1/(1 + u)` with no argument function). FTC along a path
   needs `L ∘ h` differentiable only at the circle's points (row 1, step
   8), so `|g| < |f|` on the circle alone suffices, with no annulus and
   no compactness. Counts then follow by steps 4 and 5.

**Lemmas in build order.**

```coq
Definition Cannulus (c : C) (r1 r2 : R) (z : C) : Type := (r1 < Cmod (z - c)) * (Cmod (z - c) < r2).
(* in a section with `{ExcludedMiddle} *)
Theorem Ccircle_integral_radius (f f' : C -> C) (c : C) (R1 R2 r1 r2 : R)
  (h1 : R1 < r1) (h12 : r1 ≤ r2) (h2 : r2 < R2) (hR1 : 0 ≤ R1)
  (hf : holomorphic_on (Cannulus c R1 R2) f f') (I : C)
  (hI : has_path_integral f (Ccircle c r1) (Ccircle' r1) 0 (2 * pi) I)
  : has_path_integral f (Ccircle c r2) (Ccircle' r2) 0 (2 * pi) I.
Theorem laurent (f f' : C -> C) (c : C) (R1 R2 r : R) (hR1 : 0 ≤ R1) (h1 : R1 < r) (h2 : r < R2)
  (hf : holomorphic_on (Cannulus c R1 R2) f f') (a b : nat -> C)
  (ha : forall k, has_path_integral (fun w => f w / npow (w - c) (S k)) (Ccircle c r) (Ccircle' r)
                    0 (2 * pi) (C_of_R (2 * pi) * Ci * a k))
  (hb : forall k, has_path_integral (fun w => f w * npow (w - c) k) (Ccircle c r) (Ccircle' r)
                    0 (2 * pi) (C_of_R (2 * pi) * Ci * b k))
  (z : C) (hz : Cannulus c R1 R2 z)
  : {s1 : C & {s2 : C & (C_infinite_sum (C_ps_term a (z - c)) s1
      * C_infinite_sum (C_ps_term b (/ (z - c))) s2 * (/ (z - c) * s2 + s1 = f z)%hierarchy)%type}}.
(* proposed shape *)
Definition IsResidue (f : C -> C) (p : C) (res : C) : Type
  := merely {rho : R & ((0 < rho) * (forall s, 0 < s -> s ≤ rho
       -> has_path_integral f (Ccircle p s) (Ccircle' s) 0 (2 * pi)%hierarchy
            (C_of_R (2 * pi) * Ci * res)%hierarchy))%type}.
Theorem residue_theorem_circle (f f' : C -> C) (c : C) (R0 r : R) (hr : 0 < r) (hrR : r < R0)
  (ps : list C) (res : C -> C)
  (hin : forall p, InList p ps -> Cmod (p - c) < r)
  (hf : forall z, Cdisc c R0 z -> (forall p, InList p ps -> z <> p) -> C_derivable_pt_lim f z (f' z))
  (hres : forall p, InList p ps -> IsResidue f p (res p))
  (hpole : forall p, InList p ps -> {m : nat & {g : C -> C & {g' : C -> C & {rho : R & ((0 < rho)
     * holomorphic_on (Cdisc p rho) g g'
     * (forall z, Cdisc p rho z -> z <> p -> f z = g z / npow (z - p) m))%type}}}})
  : has_path_integral f (Ccircle c r) (Ccircle' r) 0 (2 * pi)
      (C_of_R (2 * pi) * Ci * fold_right (fun p s => res p + s) 0 ps).
Definition zero_poly_fun (zs : list C) (z : C) : C := fold_right (fun a s => (z - a) * s) 1 zs.
Theorem argument_principle_circle (g g' : C -> C) (c : C) (R0 r : R) (hr : 0 < r) (hrR : r < R0)
  (hg : holomorphic_on (Cdisc c R0) g g') (hg0 : forall z, Cdisc c R0 z -> g z <> 0)
  (zs : list C) (hzs : forall a, InList a zs -> Cmod (a - c) < r) (f f' : C -> C)
  (hf : forall z, f z = zero_poly_fun zs z * g z) (hf' : holomorphic_on (Cdisc c R0) f f')
  : has_path_integral (fun z => f' z / f z) (Ccircle c r) (Ccircle' r) 0 (2 * pi)
      (C_of_R (2 * pi) * Ci * C_of_R (INR (length zs))).
Theorem zeros_factor (f f' : C -> C) (c : C) (R0 r : R) (hr : 0 < r) (hrR : r < R0)
  (hf : holomorphic_on (Cdisc c R0) f f')
  (hcirc : forall t, f (Ccircle c r t) <> 0)
  : merely {zs : list C & {r' : R & {g : C -> C & {g' : C -> C & ((r < r') * (r' < R0)
      * (forall a, InList a zs -> Cmod (a - c) < r)
      * holomorphic_on (Cdisc c r') g g' * (forall z, Cdisc c r' z -> Cmod (z - c) ≤ r -> g z <> 0)
      * (forall z, Cdisc c r' z -> (f z = zero_poly_fun zs z * g z)%hierarchy))%type}}}}.
Theorem rouche_integral (f f' g g' : C -> C) (c : C) (R0 r : R) (hr : 0 < r) (hrR : r < R0)
  (hf : holomorphic_on (Cdisc c R0) f f') (hg : holomorphic_on (Cdisc c R0) g g')
  (hlt : forall t, Cmod (g (Ccircle c r t)) < Cmod (f (Ccircle c r t))) (I : C)
  (hI : has_path_integral (fun z => f' z / f z) (Ccircle c r) (Ccircle' r) 0 (2 * pi) I)
  : has_path_integral (fun z => (f' z + g' z) / (f z + g z)) (Ccircle c r) (Ccircle' r) 0 (2 * pi) I.
```

**Already in Quince.**

- Rows 1–3 as proposed above; `ParamDerivative.param_derivative` for
  step 1; `HoTT`'s `InList`, `fold_right` and `length` on lists.
- `ComplexPowerSeries.C_abel` for both halves of the Laurent series.

**Obstacles.**

- `ExcludedMiddle` throughout; step 5 also uses compactness of the
  closed disc, which Quince has for boxes in `Rⁿ`
  (`Topology/CompactBox`, `EuclideanCompact`) but not for `C`.
- The node's prerequisites: step 5 needs row 3's isolated zeros, not
  only the Cauchy row; the row's Sources now says so.
- `zeros_factor` gives the zero count only up to the factorization;
  showing the count is independent of the factorization (Li and
  Paulson prove the order unique, p. 10) is part of (5c).
- Section 30's meromorphic asymptotics need the residue theorem with
  poles on a disc, which (5b) gives; the general region form is not in
  any row.

**Split.** (5a) radius independence and Laurent series; (5b) residues
and the residue theorem on a circle for poles (essential singularities
after); (5c) the argument principle, the factorization, Rouché. Three
batches.

**Checked against.** Beck et al., edition 1.6, pp. 128–129, 144, 148–149
(rendered); Li and Paulson, ITP 2016, pp. 2–5, 9–10, 14 (text); the
statements typechecked at `05b6a89`.
