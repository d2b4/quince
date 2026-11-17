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

## The fundamental theorem of algebra (a2)

Unlike the hints above, this one was not typechecked. No built tree was
available when it was written (2026-11-16), so every lemma is a
mathematical statement with a proposed name; the first batch on the node
turns its lemmas into Rocq. Notation: `x − a` is the polynomial
`linear_factor a`, `F(a)` is `eval F a`, and `deg F < d` is
`deg_lt F d`. "Tested" means checked on small cases in exact arithmetic
by a script kept outside this repository. "Beck" is Beck et al.,
edition 1.6, cited by printed page.

Ready: (b3) is present, and the route needs nothing else.

**Statements.**

1. Beck, Theorem 5.3.2, p. 85: every nonconstant polynomial has a root
   in `C`.
2. Beck, p. 86, the paragraph after the proof: Theorem 5.3.2 implies
   that any polynomial `p` factors into linear terms `z − a`, `a` a
   root of `p`; apply it again, after getting a root `a`, to
   `p(z)/(z − a)`, which is a polynomial by the division algorithm, and
   so on. The paragraph points to Exercise 5.4.11.
3. Beck, Theorem 1.1.4, p. 4: every nonconstant polynomial of degree
   `d` has `d` roots in `C`, counting multiplicity.

The forms to prove:

- F1. For `P` over `C` and `n` with `deg P < n + 1` and
  `pcoeff P n ≠ 0`: a list `a₁, …, aₙ` of complex numbers, as a value,
  with `P = const (pcoeff P n) · (x − a₁) ⋯ (x − aₙ)`.
- F2. For `P ≠ 0`: the `n` of F1 exists as a value, so F1 applies.
- F3. In F1, `P(z) = 0` exactly when `z` is in the list; and the list
  has length `n`, which is Theorem 1.1.4.

Departure. Beck's paragraph has no statement with a number; F1–F3 are
this hint's. F1 takes the degree as data and returns a list as a value,
with no `ExcludedMiddle`; the leading coefficient is `pcoeff P n`. The
constant polynomials, `n = 0`, are included.

**Route.**

1. The product of linear factors of a list, as a polynomial. It is monic
   of degree the list's length, and its value at `z` is
   `Π (z − aᵢ)`, which `Complex/CArgument.zero_poly_fun` already names
   as a function.
2. Induction on `n` with `P` universally quantified. For `n = 0`,
   `P` is the constant `pcoeff P 0`. For `n + 1`, `fta` gives a root
   `a` as a value; the factor theorem gives `P = P₁ (x − a)`; `P₁` has
   degree below `n + 1` and the same top coefficient; apply the
   induction hypothesis to `P₁`. Following Beck's paragraph. The step
   uses only that a root is given, so state it over any commutative
   ring with a hypothesis that supplies roots, and apply it to `C` with
   `fta`.
3. For F2, search down from a mere degree bound for the top nonzero
   coefficient. The index found is unique, so the mere bound gives a
   value. `Complex/KneserFta.top_index_search` does this for
   coefficients past the constant; the lemma wanted allows index `0`.
4. F3: a member of the list is a root by evaluation; a root is a member
   because otherwise every factor `z − aᵢ` is nonzero, and so is the
   product (`zero_poly_neq`), and membership in a list of complex
   numbers is decidable.

**Lemmas in build order.** All names proposed.

1. `linear_prod l` := the product of `linear_factor a` over the list
   `l` (`list_prod` of the mapped list). `eval_linear_prod`:
   `(linear_prod (a :: l))(z) = (z − a) · (linear_prod l)(z)`.
   `ismonicdeg_linear_prod`: monic of degree `length l`.
2. `quotient_top`: over a commutative ring, if `deg P < n + 2` and
   `P = P₁ · (x − a)`, then `deg P₁ < n + 1` and
   `pcoeff P₁ n = pcoeff P (n + 1)`.
3. `linear_factorization`: over a commutative ring `R`, given a function
   that returns a root of every `P` with `deg P < n + 2` and
   `pcoeff P (n + 1) ≠ 0`: for every `n` and `P` with `deg P < n + 1`
   and `pcoeff P n ≠ 0`, a list `l` with `length l = n` and
   `P = const (pcoeff P n) · linear_prod l`. A value.
4. `poly_top`: over a commutative ring with decidable paths, for
   `P ≠ 0`, the type of `n` with `pcoeff P n ≠ 0` and `deg P < n + 1` is
   a proposition and is inhabited.
5. `C_linear_factorization` (F1): lemma 3 at `C` with `fta`.
   `C_linear_factorization_nonzero` (F2).
6. `eval_linear_prod_zero_poly`:
   `(linear_prod l)(z) = zero_poly_fun l z` over `C`.
   `C_factorization_roots` (F3): if `a ≠ 0` and
   `P = const a · linear_prod l`, then `P(z) = 0` exactly when
   `InList z l`.

Tested: the recursion of lemma 3 with roots taken in random order, and
lemma 2's claim on the top coefficient.

**Already in Quince.**

- `Complex/KneserFta.v`, with `Funext` and no `ExcludedMiddle`: `fta`
  (for `deg_lt P (S (S n))` and `pcoeff P (S n) <> 0`, a root as a
  value, `{z : C & eval P z = 0}`), `fta_monic`, `fta_nonconstant`
  (the same from one nonzero coefficient past the constant),
  `top_index_search` (the search of step 3).
- `Complex/CFta.v`: `fta_estimate`, row (a)'s theorem, gives a root only
  merely, under `ExcludedMiddle`.
- `Algebra/PolyRoots.v`: `factor_theorem`, `deg_lt_mult_monic` (with
  `d = 1` it is the degree half of lemma 2, as `roots_in_length`'s own
  proof uses it), `deg_lt_one_const` (degree below `1` is a constant;
  the case `n = 0`), `roots_in`, `roots_in_length`.
  `Algebra/PolyDegree.v`: `pcoeff_mult_monic` (the other half of
  lemma 2), `deg_bound`.
- `Analysis/Complex.v`: `C_decpaths`, an exported instance of
  `DecidablePaths C` with no hypothesis, by cases on
  `Reals/Order.R_decpaths` for the two parts; `R_decpaths` is the
  decision of the axiomatic reals' ordered field and is deliberately not
  an instance. `C_decfield` is `IsDecField C`.
- `Complex/CArgument.v`: `zero_poly_fun zs z`, the product of `z − a`
  over the list `zs`, and `zero_poly_neq` (nonzero when `z` is not in
  the list). `Combinatorics/ListNoDup.v`: `inlist_dec`.
  `Combinatorics/ListSum.v`: `list_prod`.
- `LinearAlgebra/LinearFactors.v`: `ismonicdeg_prod_linear_factor`, for
  the product over `Fin n`. `Hierarchy/ListPairs.v`: `fin_list` turns a
  family over `Fin n` into a list.

Quince lacks: the product of linear factors over a list; the degree of
a nonzero polynomial as a value (`KneserFta`'s `top_index` is a local
definition that skips index `0`); a class for "every nonconstant
polynomial has a root".

**Obstacles.**

- Use (b3), not (a). The row says "by (a) or (b3)". With (a)'s
  `fta_estimate` the roots exist only merely and under
  `ExcludedMiddle`, and a list of roots is not a proposition, so F1
  would come out truncated. With `fta` it is a value with no
  `ExcludedMiddle`.
- The list is whatever `fta` returns at each step, in that order.
  `fta` is opaque, so the list does not compute, and two runs of F1 on
  equal polynomials give equal lists only because F1 is a function.
  That two factorizations of one polynomial are permutations of each
  other is not proved here; row (a3)'s last lemma states what the later
  rows need of it.
- Two shapes of one product. `LinearFactors` has the product over
  `Fin n`; this row and the rows after it want lists (`InList`,
  `list_nodup`, `roots_in` and `zero_poly_fun` are over lists).
  `docs/standards/hierarchy.md` ("One definition per concept across
  sources") asks for a lemma showing that two definitions of one notion
  agree. Here that lemma is
  `prod_fin n (fun i => linear_factor (a i)) = linear_prod (fin_list n a)`,
  which holds in whatever order `fin_list` lists the factors, since the
  ring is commutative. `Complex/` can state it, since it may import both
  layers. Prove it when a consumer needs it.
- `pitfalls.md`, "Instance search: missing or wrong instances":
  `pcoeff P n` at `P : poly (R := C)` needs `Hierarchy.Ring` imported,
  not only `Field`.

**Split.** One sub-node, one session: `Algebra/PolyLinearProduct`
(lemmas 1–4) and `Complex/CFactor` (lemmas 5–6). Locators: Beck,
Theorem 5.3.2 (p. 85), p. 86, Theorem 1.1.4 (p. 4).

**Faults in the source.** None found on these pages.

**Checked against.** Beck, pp. 4, 86, 89 (rendered pages), p. 85 (page
text). The Quince declarations named were read and found by `git grep`
at `178c0857`; nothing was typechecked.

## The fundamental theorem of algebra (a3)

Not typechecked, with the notation and the meaning of "tested" of the
hint for (a2) above. "de Oliveira" is arXiv 1803.11250v1, as in
[09-algebra.md](09-algebra.md), which also holds the hint for section
9's row; "F&S" is Flajolet and Sedgewick, *Analytic Combinatorics*, in
the copy that [30-analytic-combinatorics.md](30-analytic-combinatorics.md)
names.

Blocked on two absent rows: (a2) and
section 9's "Polynomials over a commutative ring (b)". Nothing else is
missing.

**Statements.**

1. Beck, Exercise 5.4.11, p. 89: for a polynomial `p` of degree
   `n > 0` there are complex numbers `c, z₁, …, z_k` and positive
   integers `j₁, …, j_k` with
   `p(z) = c (z − z₁)^{j₁} (z − z₂)^{j₂} ⋯ (z − z_k)^{j_k}` and
   `j₁ + ⋯ + j_k = n`.
2. Beck, section 8.2, p. 125, the paragraph before Theorem 8.2.1: a
   polynomial `p` of degree `d > 0` with a zero at `a` factors as
   `p(z) = (z − a)ᵐ g(z)` with `m` a positive integer `≤ d` and `g` a
   polynomial with no zero at `a`; `m` is the multiplicity of the zero.
3. de Oliveira, Theorem 1, p. 6, as statement 1 of the hint for section
   9's row.
4. F&S, proof of Theorem IV.9, p. 256: a rational `f = N/D` has an
   expansion `f(z) = Q(z) + Σ_{(α, r)} c_{α,r} / (z − α)^r`, with `Q` a
   polynomial of degree `n₀ := deg(N) − deg(D)`, `α` ranging over the
   poles of `f` and `r` bounded by the multiplicity of `α` as a pole.

The forms to prove:

- G1. For `q ≠ 0` over `C`: a shape `l = [(λ₁, m₁), …, (λₛ, mₛ)]` as a
  value, with the `λⱼ` distinct, every `mⱼ ≥ 1`, `Σ mⱼ` the degree, and
  `q = const a · Π (x − λⱼ)^{mⱼ}`, `a` the leading coefficient. The
  `λⱼ` are exactly the roots of `q`.
- G2. For every `f` and every `q ≠ 0`, with `l` and `a` from G1: a
  polynomial `Q` and constants `c_{j,k}` with
  `f(z)/q(z) = Q(z) + Σⱼ Σ_{k=1}^{mⱼ} c_{j,k}/(z − λⱼ)ᵏ` at every `z`
  with `q(z) ≠ 0`. They are the data of section 9's P1 for the
  polynomial `const (/ a) · f` and the shape `l`.
- G3. `Q` and the `c_{j,k}` of G2 are the only ones: if `Q′`, `c′`
  satisfy the same identity at every `z` with `q(z) ≠ 0`, then
  `Q′ = Q` and `c′ = c`.
- G4 (later). The shape of G1 is determined by `q` up to order: if
  `Π (x − λⱼ)^{mⱼ} = Π (x − μᵢ)^{nᵢ}` with distinct roots and positive
  exponents on both sides, each `λⱼ` is a `μᵢ` with `mⱼ = nᵢ`.

Departure. Beck's Exercise 5.4.11 does not ask the `zᵢ` to be distinct;
G1 does, since without it the exponents mean nothing. G1 takes `q ≠ 0`
where Beck takes degree `n > 0`, so nonzero constants are included with
the empty shape. G2 is de Oliveira's theorem for a polynomial `f`, with
any `q ≠ 0` in place of a monic `p` of positive degree, and with the
hypothesis `q(z) ≠ 0` in place of `z ∉ {λ₁, …, λₘ}`. F&S's expansion
differs from G2 in indexing by poles: where `N` and `D` share a root,
some top constants of G2 are `0`.

**Route.**

1. Regroup a list of roots into a shape, with a decision of equality:
   insert a root into a shape by raising the exponent of its entry if
   there is one and appending `(a, 1)` if not. The denominator of the
   result is `(x − a)` times the old denominator; distinct first
   components and positive exponents are kept. Worked out here.
2. G1: (a2) gives the list of roots; regroup it.
3. G2: section 9's `pfrac_exists` applied to `const (/ a) · f` and `l`,
   then `pfrac_eval`, with `q(z) = a · (pfrac_den l)(z)`. The
   hypothesis `q(z) ≠ 0` gives `z ≠ λⱼ` for every `j`, since each `λⱼ`
   is a root.
4. G3. Multiply both function forms by `(pfrac_den l)(z)`: the two
   polynomials `F = Q · den + sum` and `F′` agree wherever
   `den(z) ≠ 0`. So `(F − F′) · den` vanishes at every complex number.
   A polynomial that vanishes everywhere on `C` is `0`: it vanishes on
   `0, 1, …, d`, more distinct points than a degree bound allows.
   Cancel the monic `den`, and apply section 9's uniqueness. Worked out
   here.
5. G4, when a row asks: by `pfrac_num_zero`'s argument, `(x − λ)ᵐ g =
   (x − λ)ⁿ g′` with `g(λ) ≠ 0` and `g′(λ) ≠ 0` forces `m = n`.

**Lemmas in build order.** All names proposed.

1. `insert_root a l` and `group_roots rs`, over a type with decidable
   paths: `insert_root a nil = [(a, 1)]`;
   `insert_root a ((b, m) :: l)` is `(b, m + 1) :: l` if `a = b` and
   `(b, m) :: insert_root a l` otherwise;
   `group_roots (a :: rs) = insert_root a (group_roots rs)`.
2. `pfrac_den_insert_root`:
   `pfrac_den (insert_root a l) = (x − a) · pfrac_den l`.
   `pfrac_den_group_roots`: `pfrac_den (group_roots rs) = linear_prod rs`.
3. `nodup_group_roots`: the first components of `group_roots rs` are
   distinct. `group_roots_pos`: every exponent is at least `1`.
   `group_roots_total`: the exponents sum to `length rs`.
   `inlist_group_roots`: `a` is a first component of `group_roots rs`
   exactly when `InList a rs`.
4. `C_factor_powers` (G1): for `q ≠ 0`, the shape `l`, as a value, with
   the four properties of G1 and `q(z) = 0` exactly when `z` is a first
   component of `l`.
5. `C_pfrac` (G2).
6. `poly_zero_of_eval_zero`: over a decidable field with decidable
   paths and an injective map `nat → K`, a polynomial with
   `F(z) = 0` for every `z` is `0`. `C_poly_zero_of_eval_zero`: its
   case `K = C`, with the map `n ↦ C_of_R (INR n)`.
7. `C_pfrac_unique` (G3).
8. (later) `root_exponent_unique` (G4).

Tested: lemmas 1–3 on random lists; G2 for a non-monic `q` over
`Q(i)`, with a control that omits the factor `1/a`.

**Already in Quince.**

- Everything listed under (a2) above, and the lemmas of section 9's
  row "Polynomials over a commutative ring (b)".
- `Analysis/Complex.v`: `C_decpaths` (for lemma 1 and for the case
  split `den(z) = 0` or not in step 4), `C_decfield`, `C_of_R`.
  `Reals/Archimedean.v`: `INR_inj`, for the injective map of lemma 6.
- `Algebra/PolyRoots.v`: `roots_in_length_decfield` (a duplicate-free
  list of roots of a nonzero polynomial of degree below `n + 1` has
  length at most `n`). `Combinatorics/PermutationFin.v`:
  `nodup_fin_list` (the list of an injective family over `Fin m` is
  duplicate-free), with `Hierarchy/ListPairs.fin_list`.
- `Algebra/PolyDivision.v`: `monic_mult_vanish`, to cancel `den`.
- `Complex/CDerivativeRational.v` has the complex derivative of a
  quotient (`C_derivable_pt_lim_div`) and of a polynomial function
  (`C_derivable_eval`, the derivative's value only, with no polynomial
  for it). Nothing in this row uses them.

**Obstacles.**

- No `ExcludedMiddle`. Paths in `C` are decidable outright, so the
  regrouping and the case split of step 4 are functions.
- Lemma 6 and stability. `roots_in_length` concludes a bound from
  `F <> 0`, so more roots than the bound give only `~~ (F = 0)`. Paths
  in `poly C` have no decision in Quince. Close the gap through the
  coefficients: `F = 0` follows from `pcoeff F k = 0` for every `k`
  (`poly_path`), and each of those is a decidable, hence stable,
  proposition. The degree bound is a mere `deg_bound`, which is enough
  because the goal is a proposition.
- G3 is relative to the shape of G1. Until G4 is proved, "the"
  decomposition of `f/q` means the one for the shape that
  `C_factor_powers` returns.
- The hypothesis of G2 is `q(z) ≠ 0`. At a root the identity is false
  under `/ 0 = 0`; see the obstacle in section 9's hint.
- Do not connect to residues here. `c_{j,1}` is the residue of `f/q` at
  `λⱼ`, but `Complex/CResidue` is under `ExcludedMiddle` and this row
  is not; a later row can state it.

**Split.** One sub-node, one session: `Algebra/PolyRootGroup` (lemmas
1–3 and the general half of lemma 6) and `Complex/CPartialFractions`
(lemmas 4, 5, 7 and the complex half of lemma 6). Locators: Beck,
Exercise 5.4.11 (p. 89), section 8.2 (p. 125); de Oliveira, Theorem 1
(p. 6); F&S, p. 256. Lemma 8 waits for a row that needs it.

**Faults in the source.** None that makes a statement false. Beck's
Exercise 5.4.11, p. 89, does not say that the `zᵢ` are distinct; as
printed it is true, and also holds with every `jᵢ = 1`, so it is weaker
than the factorization that section 8.2's multiplicity needs (see
"Departure"). Read on the rendered page. The faults of de Oliveira's
pp. 6–7 are listed in section 9's hint.

**Checked against.** Beck, pp. 89, 125 (rendered pages); de Oliveira,
p. 6 (rendered page); F&S, p. 256 (rendered page). The Quince
declarations named were read and found by `git grep` at `178c0857`;
nothing was typechecked.

## Laurent series (c) and (d): the argument principle and Rouché's theorem; essential singularities

Laurent series (a) landed on 2026-11-06 (`Complex/CCircleRadius`,
`CLaurent`). `Ccircle_integral_radius` takes its two radii in either order,
and `C_slope_holomorphic` makes the slope `C_slope f z (f' z)` holomorphic on
any set holding a disc about `z`, the annulus through `Cannulus_ball`. Laurent series (b) landed the same day (`Complex/CPrincipalPart`,
`CResidue`, `CPoleRemoved`, `CResidueTheorem`). Its `residue_theorem_circle`
adds `list_nodup ps` to the statement this hint proposed, which a repeated pole
made false, and it takes a pole's split from `pole_split` by induction on the
order, with no list of coefficients. Laurent series (c1) landed the same day
(`Complex/CArgument`, `CRouche`): `argument_principle_circle` takes `hf` on the disc
only, and `rouche_integral` uses a primitive of `1 / w` from `disc_primitive`
instead of the series of step 4. Laurent series (c2) also landed that day
(`Complex/CDiscCompact`, `CZeroOrder`, `CZerosFactor`): its `zeros_factor` gives
`IsZeroCount`, whose `g` has no zero on an open disc past the circle, unlike the
statement below, and its hypotheses on the circle hold at every point of modulus
`r`, since no lemma says each such point is `Ccircle c r t`. Laurent series (d) landed
the same day (`Complex/CPrincipalSeries`, `CIsolatedSplit`): `principal_series` integrates the
series in `1 / (z - p)` by a primitive past its first term, not termwise as step 1 says, and
`residue_theorem_circle` no longer takes a pole hypothesis. All of this section's rows are present.

**Statements.**

- Beck et al., edition 1.6:
  Theorem 9.3.2 (Argument Principle, p. 148):
  `(1/2πi) ∫_γ f'/f = Z(f, γ) - P(f, γ)`, proved by writing
  `f'/f = Σ nⱼ/(z - zⱼ) - Σ mⱼ/(z - pⱼ) + g'/g`. Theorem 9.3.3
  (Rouché, p. 149): `|f| > |g|` on `γ` gives `Z(f + g, γ) = Z(f, γ)`,
  proved by a branch of `Log (1 + g/f)` along `γ`.
- Li and Paulson, ITP 2016, author's accepted version: `argument_principle`
  (pp. 9–10) and the local factorization `f = (w - z)ⁿ g` (p. 10);
  `Rouche_theorem` (p. 14), whose proof sends `1 + g/f` into the disc of
  radius 1 about 1.

**Route.**

1. Essential singularities, row (d): near `p`, `laurent` gives an infinite
   principal part, the series in `1 / (z - p)`. It has no `pole_split`, since no
   finite number of slopes removes it; subtracting it needs the sum of the series
   holomorphic off `p`, with its integrals around circles termwise.
2. Argument principle on a circle, as Beck's proof: for
   `f = (Π (z - aⱼ)) g` with `g` holomorphic and nonzero on the disc,
   `f'/f = Σ 1/(z - aⱼ) + g'/g`; `winding_circle` gives `2πi` each, and
   `g'/g` is holomorphic, so `cauchy_disc` gives `0`. Zeros are counted
   by repetition in the list.
3. The factorization exists when `f` has no zero on the circle: row 3's
   isolated zeros (Beck 8.2.1) and compactness of the closed disc give
   finitely many zeros. This is the classical step, under
   `ExcludedMiddle`, and stated as `merely`.
4. Rouché: on the circle, `(f + g)'/(f + g) = f'/f + h'/h` with
   `h = 1 + g/f`, and `|h - 1| < 1` there. A primitive of `h'/h` along
   the circle is `L(h(z))` with `L(1 + u) = Σ (-1)ᵏ⁺¹ uᵏ / k` for
   `|u| < 1` (suggested here instead of a branch of `Log`: (1b) gives
   `L'(1 + u) = 1/(1 + u)` with no argument function). FTC along a path
   needs `L ∘ h` differentiable only at the circle's points (row 1, step
   8), so `|g| < |f|` on the circle alone suffices, with no annulus and
   no compactness. Counts then follow by steps 2 and 3.

**Lemmas in build order.**

```coq
(* in a section with `{ExcludedMiddle} *)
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
- `Complex/CLaurent.laurent` and `CCircleRadius.Ccircle_integral_radius`,
  so a residue's integral does not depend on the small radius.

**Obstacles.**

- `ExcludedMiddle` throughout; step 3 also uses compactness of the
  closed disc, which Quince has for boxes in `Rⁿ`
  (`Topology/CompactBox`, `EuclideanCompact`) but not for `C`.
- The node's prerequisites: step 3 needs row 3's isolated zeros, not
  only the Cauchy row; the row's Sources now says so.
- `zeros_factor` gives the zero count only up to the factorization;
  showing the count is independent of the factorization (Li and
  Paulson prove the order unique, p. 10) is part of (c).
- Section 30's meromorphic asymptotics need the residue theorem with
  poles on a disc, which (b) gives; the general region form is not in
  any row.

**Split.** (c1) the argument principle and Rouché for given factorizations;
(c2) the factorization; (d) essential singularities.

**Checked against.** Beck et al., edition 1.6, p. 144 (rendered on 2026-11-06), pp. 148–149
(rendered); Li and Paulson, ITP 2016, pp. 2–5, 9–10, 14 (text); the
statements typechecked at `05b6a89`.
