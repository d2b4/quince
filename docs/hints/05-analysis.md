# Hints: 5. Analysis

Hints for the absent original nodes of section 5 of the
[concept map](../concept-map.md); [README.md](README.md) says what a
hint holds. The statements below typecheck, with their proofs
`Admitted`, against `05b6a89`.

## The Gamma function (d): the Beta function

**Statements.** Artin, *The Gamma Function*, transl. M. Butler (Holt,
Rinehart and Winston, 1964), read in a scan of that edition:

- Eq. (2.12), p. 18: Euler's first integral,
  `B(x, y) = ∫₀¹ t^(x-1) (1 - t)^(y-1) dt`, which exists for `x, y > 0`.
- p. 18: the functional equation `B(x + 1, y) = x / (x + y) · B(x, y)`.
- Eq. (2.13), p. 19: `Γ(x) Γ(y) / Γ(x + y) = B(x, y)` for all positive
  `x` and `y`.
- The tools these use: Theorem 2.1, p. 14 (Bohr–Mollerup, landed as
  `bohr_mollerup`), and Theorem 1.9, p. 10: `∫ φ(t) t^(x-1) dt` is
  log-convex in `x` for positive continuous `φ`, on any interval where
  the integral, proper or improper, exists.

Flajolet and Sedgewick, *Analytic Combinatorics* (the book site's PDF
dated 2008/10/3), Note B.10, p. 747, give the same integral and
formula without a proof.

**Route.** Artin's route needs no integral over the plane. Fix `y`;
the function `x ↦ B(x, y) Γ(x + y) / Γ(y)` satisfies the three
hypotheses of Bohr–Mollerup, so it equals `Γ`.

1. Split at `1/2`, where the integral is improper at both ends.
   Quince has improper integrals at a finite left end only
   (`ImproperLeft`). So define the head `h(x, y)` as the improper
   integral of `b(x, y, t) = t^(x-1) (1 - t)^(y-1)` over `(0, 1/2]`.
   Then set `B(x, y) = h(x, y) + h(y, x)`. Since `b(y, x, 1 - t) =
   b(x, y, t)`, the second head is the integral over `[1/2, 1)` read
   backwards. `B(x, y) = B(y, x)` holds by definition.
2. Existence. On `(0, 1/2]`, `1 - t` lies in `[1/2, 1)`, so
   `(1 - t)^(y-1)` lies between `2^(-|y-1|)` and `2^|y-1|`. The upper
   bound and `improper_left_comparison` against `t^(x-1)` give the
   head, as `euler_head` does. The lower bound gives `B > 0`.
3. A primitive at the left end: if `F' = f` on `(a, b]` and `F(c) → L`
   as `c → a⁺`, then `f` has improper integral `F(b) - L` over
   `(a, b]`. This mirrors `improper_from_primitive`. The integral of
   `t^(s-1)` over `(0, b]` follows, as `b^s / s`.
4. `B(1, y) = 1/y`. The first head integrates `(1 - t)^(y-1)`, whose
   primitive `-(1 - t)^y / y` is continuous at `0`. The second head is
   step 3's `(1/2)^y / y`. The two sum to `1/y`.
5. The recurrence, in two identities. This is the hint's own
   arrangement: Artin integrates `(1 - t)^(x+y-1) (t / (1 - t))^x` by
   parts once.
   - Pointwise, `t + (1 - t) = 1` gives
     `B(x, y) = B(x + 1, y) + B(x, y + 1)`.
   - By parts, `t^x (1 - t)^y` has derivative
     `x b(x, y + 1) - y b(x + 1, y)`. It tends to `0` at `0` and equals
     `2^(-(x+y))` at `1/2`. Step 3 on each head gives
     `x h(x, y + 1) - y h(x + 1, y) = 2^(-(x+y))`. The mirrored head
     gives `y h(y, x + 1) - x h(y + 1, x) = 2^(-(x+y))`. Their
     difference is `x B(x, y + 1) = y B(x + 1, y)`.

   Together the two identities give
   `(x + y) B(x + 1, y) = x B(x, y)`.
6. Log-convexity in `x`. On the first head `b = exp(x ln t + …)`; on
   the second, `exp(x ln(1 - t) + …)`. Both exponents are affine in
   `x`. `gamma_log_convex` proves Hölder's inequality by hand. Its
   pointwise bound `euler_integrand_convex`, generalised to any
   exponent `x g + h`, integrates over each head. The proof is then
   word for word that of `gamma_log_convex`. This is Theorem 1.9's
   content for this integrand.
7. The formula. Let `f(x) = B(x, y) Γ_ext(x + y) / Γ(y)`, made total by
   a case on the sign of `x`, as `gamma_ext` is. Then:
   - it is positive;
   - it satisfies `f(x + 1) = x f(x)`, by step 5 and `gamma_ext_succ`
     at `x + y`;
   - `f(1) = 1`, by step 4 and `gamma_ext_succ` at `y`;
   - it is log-convex: step 6 times `gamma_ext_log_convex` at
     `x₁ + y`, `x₂ + y`, through `Rpower (a b) λ = Rpower a λ ·
     Rpower b λ`.

   `bohr_mollerup` makes `f = Γ`, and dividing gives (2.13).

**Lemmas in build order.**

```coq
(* the integrand; no ExcludedMiddle *)
Definition beta_integrand (x y t : R) : R := Rpower t (x - 1) * Rpower (1 - t) (y - 1).
Lemma beta_integrand_pos (x y t : R) : 0 < beta_integrand x y t.
Lemma beta_integrand_flip (x y t : R) : beta_integrand y x (1 - t) = beta_integrand x y t.
Lemma beta_integrand_split (x y t : R) (h0 : 0 < t) (h1 : t < 1)
  : beta_integrand x y t = beta_integrand (x + 1) y t + beta_integrand x (y + 1) t.
Lemma beta_integrand_le_Rpower (x y t : R) (h0 : 0 < t) (h1 : t ≤ / 2)
  : beta_integrand x y t ≤ Rpower 2 (Rabs (y - 1)) * Rpower t (x - 1).
Lemma beta_integrand_ge_Rpower (x y t : R) (h0 : 0 < t) (h1 : t ≤ / 2)
  : Rpower 2 (- Rabs (y - 1)) * Rpower t (x - 1) ≤ beta_integrand x y t.
Lemma continuity_beta_integrand (x y t : R) (h0 : 0 < t) (h1 : t < 1)
  : continuity_pt (beta_integrand x y) t.
Lemma derivable_pt_lim_beta_parts (x y t : R) (h0 : 0 < t) (h1 : t < 1)
  : derivable_pt_lim (fun t => Rpower t x * Rpower (1 - t) y) t
      (x * beta_integrand x (y + 1) t - y * beta_integrand (x + 1) y t).

(* in ImproperPower's ExcludedMiddle section *)
Lemma improper_left_primitive (f F : R -> R) (a b L : R)
  (pf : forall c, a < c -> c ≤ b -> Riemann_integrable f c b)
  (hF : forall x, a < x -> x ≤ b -> derivable_pt_lim F x (f x))
  (lim : forall eps, 0 < eps
     -> merely {d : R & prod (0 < d) (forall c, a < c -> c < a + d -> Rdist (F c) L < eps)})
  : is_improper_left f a b (F b - L).
Lemma improper_left_Rpower_to (s b : R) (hs : 0 < s) (hb : 0 < b)
  : is_improper_left (fun t => Rpower t (s - 1)) 0 b (Rpower b s / s).

(* (d1): the function and its recurrence, under ExcludedMiddle *)
Lemma beta_integrable (x y c b : R) (hc : 0 < c) (cb : c ≤ b) (b1 : b < 1)
  : Riemann_integrable (beta_integrand x y) c b.
Definition beta_head (x y : R) (hx : 0 < x)
  : {l : R & is_improper_left (beta_integrand x y) 0 (/ 2) l}.
Definition beta (x y : R) (hx : 0 < x) (hy : 0 < y) : R
  := (beta_head x y hx).1 + (beta_head y x hy).1.
Theorem beta_eq (x y : R) (hx : 0 < x) (hy : 0 < y) (l m : R)
  (hl : is_improper_left (beta_integrand x y) 0 (/ 2) l)
  (hm : is_improper_left (beta_integrand y x) 0 (/ 2) m)
  : beta x y hx hy = l + m.
Theorem beta_sym (x y : R) (hx : 0 < x) (hy : 0 < y) : beta x y hx hy = beta y x hy hx.
Theorem beta_pos (x y : R) (hx : 0 < x) (hy : 0 < y) : 0 < beta x y hx hy.
Theorem beta_one (y : R) (h1 : 0 < 1) (hy : 0 < y) : beta 1 y h1 hy = / y.
Theorem beta_split (x y : R) (hx : 0 < x) (hy : 0 < y) (hx1 : 0 < x + 1) (hy1 : 0 < y + 1)
  : beta x y hx hy = beta (x + 1) y hx1 hy + beta x (y + 1) hx hy1.
Lemma beta_head_parts (x y : R) (hx : 0 < x) (hy : 0 < y)
  : is_improper_left (fun t => x * beta_integrand x (y + 1) t - y * beta_integrand (x + 1) y t)
      0 (/ 2) (Rpower (/ 2) x * Rpower (/ 2) y).
Theorem beta_parts (x y : R) (hx : 0 < x) (hy : 0 < y) (hx1 : 0 < x + 1) (hy1 : 0 < y + 1)
  : x * beta x (y + 1) hx hy1 = y * beta (x + 1) y hx1 hy.
Theorem beta_succ (x y : R) (hx : 0 < x) (hy : 0 < y) (hx1 : 0 < x + 1)
  : beta (x + 1) y hx1 hy = x / (x + y) * beta x y hx hy.

(* (d2): log-convexity and the formula *)
Lemma beta_integrand_exp_l (x y t : R)
  : beta_integrand x y t = exp (x * ln t + ((y - 1) * ln (1 - t) - ln t)).
Lemma beta_integrand_exp_r (x y t : R)
  : beta_integrand y x t = exp (x * ln (1 - t) + ((y - 1) * ln t - ln (1 - t))).
Lemma exp_affine_convex (g h x1 x2 lam A B : R) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
  (hA : 0 < A) (hB : 0 < B)
  : exp ((lam * x1 + (1 - lam) * x2) * g + h)
    ≤ Rpower A lam * Rpower B (1 - lam)
      * (lam * / A * exp (x1 * g + h) + (1 - lam) * / B * exp (x2 * g + h)).
Lemma Rpower_mult_base (a b z : R) (ha : 0 < a) (hb : 0 < b)
  : Rpower (a * b) z = Rpower a z * Rpower b z.
Theorem beta_log_convex (x1 x2 lam y : R) (hx1 : 0 < x1) (hx2 : 0 < x2) (hy : 0 < y)
  (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hz : 0 < lam * x1 + (1 - lam) * x2)
  : beta (lam * x1 + (1 - lam) * x2) y hz hy
    ≤ Rpower (beta x1 y hx1 hy) lam * Rpower (beta x2 y hx2 hy) (1 - lam).
Definition beta_gamma_ratio (y : R) (hy : 0 < y) (x : R) : R
  := match Rle_lt_dec x 0 with
     | inl _ => 1
     | inr hx => beta x y hx hy * gamma_ext (x + y) / gamma y hy
     end.
Lemma beta_gamma_ratio_eq (y : R) (hy : 0 < y) (x : R) (hx : 0 < x)
  : beta_gamma_ratio y hy x = beta x y hx hy * gamma_ext (x + y) / gamma y hy.
Lemma beta_gamma_ratio_pos (y : R) (hy : 0 < y) (x : R) (hx : 0 < x)
  : 0 < beta_gamma_ratio y hy x.
Lemma beta_gamma_ratio_succ (y : R) (hy : 0 < y) (x : R) (hx : 0 < x)
  : beta_gamma_ratio y hy (x + 1) = x * beta_gamma_ratio y hy x.
Lemma beta_gamma_ratio_one (y : R) (hy : 0 < y) : beta_gamma_ratio y hy 1 = 1.
Lemma beta_gamma_ratio_log_convex (y : R) (hy : 0 < y) (x1 x2 lam : R) (hx1 : 0 < x1)
  (hx2 : 0 < x2) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
  : beta_gamma_ratio y hy (lam * x1 + (1 - lam) * x2)
    ≤ Rpower (beta_gamma_ratio y hy x1) lam * Rpower (beta_gamma_ratio y hy x2) (1 - lam).
Theorem beta_gamma (x y : R) (hx : 0 < x) (hy : 0 < y) (hxy : 0 < x + y)
  : beta x y hx hy = gamma x hx * gamma y hy / gamma (x + y) hxy.
```

The scratch file imported HoTT `Basics Types Truncations.Core
ExcludedMiddle`; Hierarchy `Operations Notations Orders OrderedRing
Field`; Reals `Axioms Ring Order Inequalities Abs Dist MinMax`; Analysis
`Exp Ln Rpower Young Continuity Derivatives ChainRule LnDerivative
Integral IntegralLinear IntegralContinuous Primitive FTC Improper
ImproperLeft ImproperShift ImproperComparison ImproperPower GammaReal
GammaRecurrence GammaConvex LogConvexUnique ConvexSet ConvexFunction
BohrMollerup`; and Numbers `Linarith`. The real files need fewer. Each
proposed name was checked free under `theories/` by `grep` and, in the
scratch file, by `Fail Check`. No `Beta` file exists in `Analysis/`.

**Already in Quince.**

- The comparison and improper integrals:
  - `GammaReal.euler_head` is the model for `beta_head`;
    `gamma_eq` is the model for `beta_eq`.
  - `ImproperLeft` has `improper_left_comparison`, `improper_left_plus`,
    `improper_left_scal`, `improper_left_le`, `improper_left_unique`
    and `integral_le_improper_left`.
  - `ImproperShift` has `improper_left_ext_on` and `RiemannInt_ext_on`,
    for the pointwise identities of step 5.
- Powers and derivatives:
  - `Rpower` has `Rpower_pred`, `Rpower_base_1`, `ln_Rpower` and the
    monotonicity laws; `ImproperPower` has `derivable_pt_lim_Rpower`,
    `continuity_Rpower`, `Rpower_small` (the boundary term at `0`),
    `RiemannInt_Rpower`, and `improper_left_Rpower`, the `b = 1` case
    of `improper_left_Rpower_to`.
  - `ImproperPiecewise.improper_from_primitive` is the model for
    `improper_left_primitive`.
  - `FTC.FTC_Riemann`, `ChainRule.derivable_pt_lim_comp` and
    `Derivatives.derivable_pt_lim_mult` give the parts identity.
- The recurrence and convexity:
  - `GammaRecurrence.euler_head_succ` and `Rdist_scaled_step` show how
    a boundary term is passed to the limit.
  - `GammaConvex.euler_integrand_convex` is the special case
    `g = ln t`, `h = - ln t - t` of `exp_affine_convex`.
  - `gamma_log_convex` is the proof that `beta_log_convex` repeats;
    `gamma_pos` is the `Γ y > 0` that the ratio divides by.
- The formula:
  - `BohrMollerup` has `bohr_mollerup` and `gamma_ext`, with
    `gamma_ext_eq`, `gamma_ext_succ`, `gamma_ext_one` and
    `gamma_ext_log_convex`.
  - `Young.convex_exp`; `Ln.ln_mult`, `ln_le`, `ln_Rinv` for
    `Rpower_mult_base` and the bounds of step 2.

**Obstacles.**

- Quince has no improper integral at a finite right end, and the
  substitution `u = 1 - t` cannot make one. `RiemannInt_substitution`
  needs its integrand continuous on all of `R`, and `b` is not
  continuous at `0` and `1`. The two-heads definition avoids both. A later node that
  needs the integrals over `[1/2, c]` as `c → 1⁻` (a Beta
  distribution, say) will need an `is_improper_right` or a reflection
  lemma for `RiemannInt`.
- Don't copy `euler_integrand_convex` for `exp_affine_convex`. Put
  `exp_affine_convex` in `GammaConvex`, and re-derive
  `euler_integrand_convex` from it there in a few lines. Put
  `improper_left_primitive` and `improper_left_Rpower_to` in
  `ImproperPower`, which already imports `FTC` and `ImproperLeft`, so
  no new import edge appears.
  `Rpower_mult_base` belongs in `Analysis/Rpower` beside `Rpower_plus`.
- `ExcludedMiddle` enters through `improper_left_comparison` and
  `FTC_Riemann`, as in the other Gamma files. Steps 1–2's pointwise
  lemmas need none.
- `beta` takes positivity proofs, as `gamma` does. A statement at
  `x + 1` takes a fresh proof, and `beta_eq` (by
  `improper_left_unique`) or `path_ishprop` (as `gamma_ext_eq` does)
  identifies two of them.
- `beta_integrand x (y + 1)` unfolds to `Rpower (1 - t) (y + 1 - 1)`.
  Rewrite `y + 1 - 1 = y` first, as `euler_integrand_succ` does.
  `1 - / 2 = / 2` and `x / (x + y)` need `field_paths`, with the side
  condition from `Rlt_Req_neq'` (`pitfalls.md`, ring_paths and
  field_paths).
- In the convexity sum, `clearbody` the abbreviations before
  `linarith`, as `gamma_log_convex` does (`pitfalls.md`, linarith,
  atoms).

**Split.** (d1) and (d2) are one batch each:

- (d1) `Analysis/BetaReal` and `BetaRecurrence`, steps 1–5, with the
  two `ImproperPower` lemmas.
  Landed 2026-10-23 with the names above, except that
  `improper_left_Rpower_to` needs no `0 < b`, and with two additions:
  `improper_left_primitive_at` in `ImproperPower` (a primitive on all
  of `[a, b]`, used for `beta_one`) and `beta_head_split`,
  `beta_head_parts_eq` in `BetaRecurrence`, the two identities of the
  heads as equations of reals.
- (d2) `Analysis/BetaGamma`, steps 6–7, with `exp_affine_convex` in
  `GammaConvex` and `Rpower_mult_base` in `Rpower`.
  Landed 2026-10-23 with the names above, and `beta_half_half`,
  `B (1/2, 1/2) = π` from `gamma_half`.

**Checked against.**

- Artin (1964 translation), rendered pages of the scan, which has no
  text layer: Theorem 1.8, p. 8; Theorem 1.9, p. 10; Theorem 2.1,
  p. 14; eqs. (2.12) and (2.13), pp. 18–19.
- Flajolet and Sedgewick, Note B.10, p. 747 (text and rendered page).
- Gubner, "The Gamma Function and Stirling's Formula" (2021): a search
  of its text finds no Beta function, so it gives no statement here.
- Steps 1, 3 and 5 arrange the proof in this hint's own way. The
  statements typechecked at `05b6a89`.
