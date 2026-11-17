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

## Holomorphic functions (a2)

Ready. Every prerequisite is present in `Complex/`.

**Statements.**

- Beck, Proposition 2.1.6, p. 24: for `f`, `g` with domain `G`, `z₀` an
  accumulation point of `G` and `c` in `C`, if `lim f` and `lim g` exist
  at `z₀` then (a) `lim (f + c g) = lim f + c lim g`, (b)
  `lim (f g) = lim f · lim g`, (c) `lim (f / g) = lim f / lim g`, where
  (c) also requires `lim g ≠ 0`.
- Beck, Proposition 2.2.5, p. 27: for `f`, `g` differentiable at `z`, (a)
  `(f + c g)' = f' + c g'` for any `c` in `C`, and (d)
  `(zⁿ)' = n zⁿ⁻¹` for any nonzero integer `n`.

The forms to prove, which are the parts row (a) lacks:

- F1. 2.1.6 (a) for every `c`.
- F2. 2.1.6 (c) for quotients.
- F3. 2.2.5 (a) for every `c`, as one lemma; `CDerivative` has the sum and
  the constant factor as two.
- F4. 2.2.5 (d) for negative `n`: for a natural `n` and `z ≠ 0`,
  `(1 / zⁿ⁺¹)' = −(n + 1) / zⁿ⁺²`.

Departures. The domain is every point other than `z₀`, as in `CLimit`.
Quince has no integer power on a field, so the exponent `−(n + 1)` is
written as the reciprocal of `npow w (S n)`. F4 has the hypothesis
`z ≠ 0`, which Beck's (d) omits (see "Faults").

**Route.**

1. F1: the constant map has limit `c` (`C_limit_const`), so
   `C_limit_mult` gives the factor and `C_limit_plus` the sum.
2. F2: `C_limit_mult` with `C_limit_inv`, since `f z / g z` is
   `f z * / g z`.
3. F3: `C_derivable_pt_lim_plus` with `C_derivable_pt_lim_scal`.
4. F4: `C_derivable_pt_lim_inv` applied to `C_derivable_pt_lim_npow`
   gives the value `−((n + 1) zⁿ / (zⁿ⁺¹ zⁿ⁺¹))`; transport it to
   `−((n + 1) / zⁿ⁺²)` by a field identity with `z ≠ 0`.

**Lemmas in build order.** L1 to L4 compiled with the proofs shown.

L1. `lim c f = c lim f`. L2. F1. L3. F2. L4. F3.

```coq
Lemma C_limit_scal (c : C) (f : C -> C) (z0 l : C)
  : C_limit f z0 l -> C_limit (fun z => c * f z) z0 (c * l).
Proof. exact (C_limit_mult _ f z0 c l (C_limit_const c z0)). Qed.

Lemma C_limit_linear (f g : C -> C) (c z0 l m : C)
  : C_limit f z0 l -> C_limit g z0 m -> C_limit (fun z => f z + c * g z) z0 (l + c * m).
Proof.
  intros hf hg. exact (C_limit_plus f _ z0 l _ hf (C_limit_scal c g z0 m hg)).
Qed.

Lemma C_limit_div (f g : C -> C) (z0 l m : C) (ne : m <> 0)
  : C_limit f z0 l -> C_limit g z0 m -> C_limit (fun z => f z / g z) z0 (l / m).
Proof.
  intros hf hg. exact (C_limit_mult f _ z0 l _ hf (C_limit_inv g z0 m ne hg)).
Qed.

Lemma C_derivable_pt_lim_linear (f g : C -> C) (c z l m : C)
  : C_derivable_pt_lim f z l -> C_derivable_pt_lim g z m
    -> C_derivable_pt_lim (fun w => f w + c * g w) z (l + c * m).
Proof.
  intros hf hg.
  exact (C_derivable_pt_lim_plus f _ z l _ hf (C_derivable_pt_lim_scal c g z m hg)).
Qed.
```

L5. F4: `(1 / wⁿ⁺¹)' = −(n + 1) / zⁿ⁺²` at `z ≠ 0`.

```coq
Theorem C_derivable_pt_lim_inv_npow (n : nat) (z : C) (nz : z <> 0)
  : C_derivable_pt_lim (fun w => / npow w (S n)) z (- (C_of_R (INR (S n)) * / npow z (S (S n)))).
```

Tested by hand: at `n = 0` the value is `−1 / z²`, which is
`C_derivable_pt_lim_inv_id`'s `- (/ w0 * / w0)`; at `n = 1`,
`(1 / z²)' = −2 / z³`.

**Already in Quince.**

- `Complex/CLimit.v`: `C_limit_const`, `C_limit_plus`, `C_limit_neg`.
- `Complex/CLimitAlgebra.v`: `C_limit_mult`, `C_limit_inv` (the reciprocal
  of a map with a nonzero limit).
- `Complex/CDerivative.v`: `C_derivable_pt_lim_plus`,
  `C_derivable_pt_lim_scal`.
- `Complex/CDerivativeRational.v`: `C_derivable_pt_lim_inv`, whose value is
  `- (l / (f z * f z))`; `C_derivable_pt_lim_inv_id`;
  `C_derivable_pt_lim_npow`, `(wⁿ⁺¹)' = (n + 1) zⁿ`;
  `C_derivable_pt_lim_div`.
- `Analysis/ComplexSeries.v`: `Cnpow_neq_0`.
- `Complex/CPrincipalPart.v`: `C_derivable_inv_npow_sub` already
  differentiates `1 / (w − p)ᵏ`, with the value left as
  `- (npow_sub_deriv p k z / (npow (z - p) k * npow (z - p) k))`, and
  `inv_npow_algebra` is the field identity it needs. That file is far
  above `CDerivativeRational` in the import order and is under
  `ExcludedMiddle`, so prove L5 from `C_derivable_pt_lim_inv`, not from it.

Quince lacks only L1 to L5.

**Obstacles.** None is classical. The headers of `CLimit`, `CLimitAlgebra`
and `CDerivativeRational` say these parts are "not stated", and row (a)'s
Sources cell sends them to (a2); the batch that lands them corrects those
sentences.

**Split.** One sub-node, (a2) itself, one session. L1 to L3 go in
`Complex/CLimitAlgebra` (L1 needs `C_limit_mult`), L4 in
`Complex/CDerivative`, L5 in `Complex/CDerivativeRational`. Locators:
Beck, Propositions 2.1.6 (p. 24) and 2.2.5 (p. 27).

**Faults in the source.** Beck, Proposition 2.2.5 (d), p. 27, states
`(zⁿ)' = n zⁿ⁻¹` "for any nonzero integer n" at any `z` in `C`. For
negative `n` the map `zⁿ` is not defined at `z = 0`, so the hypothesis
`z ≠ 0` is missing there. Checked by reading the statement on the rendered
page; F4 carries the hypothesis.

**Checked against.** Beck, edition 1.6, pp. 24, 27 (rendered pages). The
Quince declarations named were found by `git grep` at `2c4ebfcd`, and the
statements typecheck there, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## Holomorphic functions (a3)

Ready. Short: Beck proves the statement in full, and
`CDerivative`'s chain rule already goes through the same slope.

**Statement.** Beck, Proposition 2.2.8, p. 28 (the proof runs on to p. 29;
"bijection" and "inverse" are Definition 2.2.7, p. 28): for open sets
`G`, `H` in `C`, a bijection `f : G → H` with inverse `g : H → G`, and
`w₀` in `H`, if `f` is differentiable at `g(w₀)` with `f'(g(w₀)) ≠ 0` and
`g` is continuous at `w₀`, then `g` is differentiable at `w₀` with
`g'(w₀) = 1 / f'(g(w₀))`.

The form to prove:

- F1. If `f (g w) = w` for every `w` within `d > 0` of `w₀`, `g` is
  continuous at `w₀`, and `f` has derivative `l ≠ 0` at `g w₀`, then `g`
  has derivative `1 / l` at `w₀`.

Departure. F1 asks only that `g` be a right inverse of `f` near `w₀`.
Beck's statement follows from it: `H` is open, so it holds a disc about
`w₀`, and `f (g w) = w` on `H`. Neither `g (f z) = z` nor an open domain
for `f` is used. Row (c3) needs exactly this local form (see its
"Faults").

**The proof to follow.** Beck, pp. 28–29. In Quince's terms:

1. For `w` within `d` of `w₀`, `w − w₀` is
   `C_slope f (g w₀) l (g w) * (g w − g w₀)` (L1 below, from
   `C_slope_mult`). For `w ≠ w₀` this gives `g w ≠ g w₀` (L2), a step
   Beck's proof uses without saying so when it divides by
   `g(w) − g(w₀)`.
2. So near `w₀`, off `w₀`, the difference quotient of `g` is
   `/ C_slope f (g w₀) l (g w)`.
3. `C_limit_comp` with `hg` and `C_slope_continuous` gives the limit `l`
   of `C_slope f (g w₀) l (g w)` at `w₀`, since `C_slope_at` makes the
   slope's value at `g w₀` equal to `l`; `C_limit_inv` gives `/ l`.
4. `C_limit_near_ext` carries the limit to the difference quotient, and
   `C_limit_shift` puts it in the form `h → 0` that
   `C_derivable_pt_lim` unfolds to.

**Typechecked statements.** L1 and L2 compiled with the proofs shown; L3
is F1.

```coq
Lemma C_inverse_slope (f g : C -> C) (w0 l w : C) (e : f (g w) = w) (e0 : f (g w0) = w0)
  : w - w0 = C_slope f (g w0) l (g w) * (g w - g w0).
Proof.
  pose proof (C_slope_mult f (g w0) l (g w)) as S. rewrite e, e0 in S. exact S.
Qed.

Lemma C_inverse_neq (f g : C -> C) (w0 w : C) (e : f (g w) = w) (e0 : f (g w0) = w0)
  (n : w <> w0) : g w <> g w0.
Proof. intro p. apply n. rewrite <- e, <- e0, p. reflexivity. Qed.

Theorem C_derivable_pt_lim_inverse (f g : C -> C) (w0 l : C) (d : R) (pd : 0 < d)
  (hfg : forall w, Cmod (w - w0) < d -> f (g w) = w)
  (hg : C_continuous_at g w0)
  (hf : C_derivable_pt_lim f (g w0) l) (nl : l <> 0)
  : C_derivable_pt_lim g w0 (/ l).
```

The test, which compiled: the identity is its own inverse, with derivative
`/ 1`.

```coq
Example C_derivable_pt_lim_inverse_id (w0 : C) : C_derivable_pt_lim (fun w => w) w0 (/ 1).
Proof.
  refine (C_derivable_pt_lim_inverse (fun z => z) (fun w => w) w0 1 1 Rlt_0_1 (fun _ _ => idpath)
            (C_limit_id w0) (C_derivable_pt_lim_id w0) _).
  refine (decfield_mult_one_nonzero (A := C) 1 1 _). cring_paths.
Qed.
```

**Already in Quince.** `Complex/CDerivative.v`: `C_slope`, `C_slope_at`,
`C_slope_off`, `C_slope_mult`, `C_slope_continuous`, `C_derivable_pt_lim`.
`Complex/CLimit.v`: `C_limit_comp`, `C_limit_near_ext`, `C_limit_shift`,
`C_limit_unshift`, `Cnear_ball`, `Cnear_off`, `Cnear_and`,
`C_continuous_at`. `Complex/CLimitAlgebra.v`: `C_limit_inv`.
`Hierarchy/DecField.v`: `decfield_mult_one_nonzero`. No `ExcludedMiddle`
is needed: `C_slope` decides `w = w₀` by `C_decpaths`.

**Split.** One sub-node, (a3) itself, one session, one file (for example
`Complex/CDerivativeInverse.v`). Locator: Beck, Proposition 2.2.8, pp.
28–29.

**Faults in the source.** None in Proposition 2.2.8.

**Checked against.** Beck, edition 1.6, pp. 28–29 (rendered pages). The
Quince declarations named were found by `git grep` at `2c4ebfcd`, and the
statements typecheck there, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## Holomorphic functions (a4)

Ready. Short: Beck's proof is complete once the angle
between two tangent vectors is defined, and its one computation is
`CPath`'s `path_deriv_comp`.

**Statement.** Beck, Proposition 2.2.6, p. 28: if `f` is holomorphic at
`a` with `f'(a) ≠ 0`, and `γ₁`, `γ₂` are two smooth paths through `a`
making an angle of `φ` with each other, then `f` transforms them into
smooth paths which meet at `f(a)` and make an angle of `φ` with each
other.

Beck does not define the angle between two paths. His proof takes it
between the tangent vectors `γ₁'(0)` and `γ₂'(0)`, and concludes because
`f` multiplies both by the same nonzero number `f'(a)`.

The forms to prove:

- D1. For `u`, `v` in `C` and a real `φ`, "`v` is at the angle `φ` from
  `u`" means `conj u · v = |u| |v| (cos φ + i sin φ)`. For nonzero `u`,
  `v` this says `v / |v| = (cos φ + i sin φ) u / |u|`.
- F1. Multiplying both vectors by one `l` keeps the angle.
- F2. If `f` has derivative `l ≠ 0` at `a`, the paths `g₁`, `g₂` pass
  through `a` at `t₁`, `t₂` with nonzero derivatives `u`, `v` there, and
  `v` is at the angle `φ` from `u`, then `f ∘ g₁` and `f ∘ g₂` have the
  derivatives `l u` and `l v` at `t₁` and `t₂`, both nonzero, and `l v` is
  at the angle `φ` from `l u`.

Departures. D1 is this hint's own; it needs no argument function, and it fixes
`φ` only up to a multiple of `2π`. The angle is oriented, from `u` to `v`,
which implies Beck's unoriented statement. F2 asks for a derivative of `f`
at `a` only, not on a disc, and lets each path pass through `a` at its own
parameter, where Beck takes `γ₁(0) = γ₂(0) = a`. "Smooth" enters as the
nonzero derivative at the point; `CPath`'s header says its C¹ paths do not
ask for one.

The row's Sources cell says the row is "over (a) and angles between
paths, which no row defines". D1 is three lines and belongs in the row's
own file, so no new row is needed.

**The proof to follow.** Beck, p. 28. Step 1 is `path_deriv_comp`, with
`e1 : g1 t1 = a` transported into `hf`. Step 2: `l u ≠ 0` by
`decfield_mult_nonzero`. Step 3 is F1: `conj (l u) (l v)` is
`(conj l · l) (conj u · v)`, and `|l u| |l v|` is `|l|² |u| |v|`, by
`Cconj_mult`, `Cmod_mult`, `Cmult_conj` and `Cmod_sq`.

**Typechecked statements.**

```coq
Definition C_angle (u v : C) (phi : R) : Type
  := Cconj u * v = C_of_R (Cmod u * Cmod v) * Build_C (cos phi) (sin phi).

Lemma C_angle_mult (l u v : C) (phi : R)
  : C_angle u v phi -> C_angle (l * u) (l * v) phi.

Theorem conformal_at (f : C -> C) (a l : C) (g1 g2 : R -> C) (t1 t2 : R) (u v : C) (phi : R)
  (hf : C_derivable_pt_lim f a l) (nl : l <> 0)
  (e1 : g1 t1 = a) (e2 : g2 t2 = a)
  (h1 : path_deriv g1 t1 u) (h2 : path_deriv g2 t2 v) (nu : u <> 0) (nv : v <> 0)
  (ha : C_angle u v phi)
  : (path_deriv (fun s => f (g1 s)) t1 (l * u)) * (path_deriv (fun s => f (g2 s)) t2 (l * v))
    * (l * u <> 0) * (l * v <> 0) * C_angle (l * u) (l * v) phi.
```

The test of D1, which compiled: `i` is at a right angle from `1`.

```coq
Example C_angle_1_Ci (phi : R) (ec : cos phi = 0) (es : sin phi = 1) : C_angle 1 Ci phi.
Proof.
  unfold C_angle. rewrite ec, es, Cmod_1, Cmod_Ci. apply path_C; cbn; cring_paths.
Qed.
```

F1 was tested by hand at `u = 1`, `v = i`, `l = 2i`, `φ = π/2`:
`conj (2i) · (−2) = 4i = |2i| |−2| i`.

**Already in Quince.** `Complex/CPath.v`: `path_deriv`, and
`path_deriv_comp`, which gives `path_deriv (fun s => F (g s)) t (l * m)`
from `path_deriv g t m` and `C_derivable_pt_lim F (g t) l`.
`Analysis/ComplexModulus.v`: `Cconj`, `Cconj_mult`, `Cmult_conj`,
`Cmod_sq`, `Cmod_mult`, `Cmod_1`, `Cmod_Ci`.
`Hierarchy/DecField.v`: `decfield_mult_nonzero`. `Analysis/TrigSeries.v`
has `cos` and `sin` with no `ExcludedMiddle`, so nothing here needs it.
No definition of an angle was found in `theories/` (searched for
declarations named `angle`).

**Split.** One sub-node, (a4) itself, one session, one file (for example
`Complex/CConformal.v`). Locator: Beck, Proposition 2.2.6, p. 28.

**Faults in the source.** None; the angle is left undefined, as said
above.

**Checked against.** Beck, edition 1.6, p. 28 (rendered pages). The Quince
declarations named were found by `git grep` at `2c4ebfcd`, and the
statements typecheck there, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## Holomorphic functions (b2)

Ready. Half of the row is one step from present: `CAnalyticDeriv`'s
`C_ps_deriv_sum` already constructs the derived series' sum on a disc.

**Statements.** Beck, Theorem 8.1.2, p. 121: if
`f(z) = Σ_{k≥0} c_k (z − z₀)ᵏ` has radius of convergence `R > 0`, then
`f'(z) = Σ_{k≥1} k c_k (z − z₀)ᵏ⁻¹` for any `z` in `D[z₀, R]`, and the
radius of convergence of this power series is also `R`.

The forms to prove:

- F1. If `Σ a_k (z − c)ᵏ` sums to `f z` at every `z` of the disc of
  radius `R₀` about `c`, then some `f'` sums the derived series at every
  point of that disc and is the derivative of `f` on it. No bound on the
  coefficients is a hypothesis, and no `ExcludedMiddle`.
- F2. `ρ` is the radius of `Σ |a_k| xᵏ` exactly when it is the radius of
  the derived series, in `Radius`'s sense (`is_radius`); and the terms of
  one are bounded at every radius exactly when the other's are (`R = ∞`).
- F3. Beck's statement for a radius given as a least upper bound, under
  `ExcludedMiddle`: `f` and `f'` exist on the disc of radius `ρ`, `f'` is
  the derivative of `f` there, and the derived series has radius `ρ`.

Departures. Quince's radius is the least upper bound of the `r ≥ 0` at
which `|a_k| rᵏ` is bounded; the header of `Analysis/ComplexPowerSeries`
says how that differs from Beck's. F1 is stated for any disc on which the
series sums, which covers the disc of convergence. The derived
coefficients are `C_ps_deriv_coef a k = (k + 1) a_{k+1}`, so the derived
series is indexed from `0`.

**Route.**

1. L1: a series that sums at every point of the disc of radius `R₀` has
   terms bounded at every `r` with `0 ≤ r < R₀`: it sums at `c + r`, and
   `C_ps_cv_bounded` bounds the terms at `|c + r − c| = r`.
2. L2 (F1): for `z` in the disc choose `|z − c| < ρ' < r < R₀`. The
   coefficients are bounded at `r` (L1), so the derived ones are bounded
   at `ρ'` (`C_ps_deriv_bounded`) and the derived series sums at `z`
   (`C_abel`). `C_disc_values` makes the sums one function `f'`.
   `C_ps_derivable` at the radius `r` gives the derivative at `z`.
   `C_ps_deriv_sum` does the first half of this for a radius with bounded
   terms.
3. L3: if `(k + 1) |a_{k+1}| rᵏ ≤ M` for all `k` and `r ≥ 0`, then
   `|a_{k+1}| rᵏ⁺¹ ≤ M r` and `|a₀| r⁰ = |a₀|`, so `|a₀| + M r` bounds the
   terms of `a` at `r`. This is Beck's remark that the coefficients of
   `(z − z₀) f'(z)` are larger than those of `f(z)`.
4. L4, L5 (F2): with L3 and `C_ps_deriv_bounded`. An upper bound `u` of
   the derived series' radii bounds every radius `r` of `a`: decide
   `r ≤ u` by `Rle_lt_dec`; if `u < r` the midpoint is a radius of the
   derived series above `u`. So no `ExcludedMiddle` enters.
5. L6: `ps_entire` from L3. L7 (F3): `C_radius_inside_at` and
   `C_sum_cv_abs` sum the series inside `ρ`, `C_disc_values` gives `f`,
   then L2 and L4.

**Lemmas in build order.** L1 compiled with the proof shown. L4 compiled
with a full proof from L3 and `C_ps_deriv_bounded` (twelve lines, by step
4). The rest are `Admitted`.

L1. Terms bounded at every smaller radius.

```coq
Lemma C_ps_disc_bounded (a : nat -> C) (c : C) (R0 : R) (f : C -> C)
  (ha : forall z, Cmod (z - c) < R0 -> C_infinite_sum (C_ps_term a (z - c)) (f z))
  (r : R) (h0 : 0 ≤ r) (hr : r < R0)
  : ps_bounded (fun k => Cmod (a k)) r.
Proof.
  pose (z := c + C_of_R r).
  assert (e : z - c = C_of_R r) by (unfold z; cring_paths).
  assert (m : Cmod (z - c) = r) by (rewrite e, Cmod_C_of_R; exact (Rabs_pos_eq _ h0)).
  assert (hz : Cmod (z - c) < R0) by (rewrite m; exact hr).
  pose proof (C_ps_cv_bounded a _ _ (ha z hz)) as B. rewrite m in B. exact B.
Qed.
```

L2. F1.

```coq
Theorem C_ps_disc_holomorphic (a : nat -> C) (c : C) (R0 : R) (f : C -> C)
  (ha : forall z, Cmod (z - c) < R0 -> C_infinite_sum (C_ps_term a (z - c)) (f z))
  : {f' : C -> C
     & ((forall z, Cmod (z - c) < R0
         -> C_infinite_sum (C_ps_term (C_ps_deriv_coef a) (z - c)) (f' z))
        * holomorphic_on (Cdisc c R0) f f')%type}.
```

L3. Bounded derived terms bound the terms. L4, L5. F2. L6. `R = ∞`.

```coq
Lemma C_ps_bounded_of_deriv (a : nat -> C) (r : R) (h0 : 0 ≤ r)
  (hb : ps_bounded (fun k => Cmod (C_ps_deriv_coef a k)) r)
  : ps_bounded (fun k => Cmod (a k)) r.

Theorem C_ps_deriv_radius (a : nat -> C) (rho : R)
  (h : is_radius (fun k => Cmod (a k)) rho)
  : is_radius (fun k => Cmod (C_ps_deriv_coef a k)) rho.

Theorem C_ps_deriv_radius_inv (a : nat -> C) (rho : R)
  (h : is_radius (fun k => Cmod (C_ps_deriv_coef a k)) rho)
  : is_radius (fun k => Cmod (a k)) rho.

Lemma ps_entire_of_deriv (a : nat -> C) (ha : ps_entire (C_ps_deriv_coef a)) : ps_entire a.
```

L7. F3, in a section with `` `{ExcludedMiddle} ``.

```coq
Theorem C_radius_holomorphic (a : nat -> C) (rho : R)
  (h : is_radius (fun k => Cmod (a k)) rho) (c : C)
  : {f : C -> C & {f' : C -> C
     & ((forall z, Cmod (z - c) < rho -> C_infinite_sum (C_ps_term a (z - c)) (f z))
        * (forall z, Cmod (z - c) < rho
           -> C_infinite_sum (C_ps_term (C_ps_deriv_coef a) (z - c)) (f' z))
        * holomorphic_on (Cdisc c rho) f f'
        * is_radius (fun k => Cmod (C_ps_deriv_coef a k)) rho)%type}}.
```

This example, which compiled, pins the derived coefficients of the geometric
series, `a_k = 1`:

```coq
Example C_ps_deriv_coef_one (k : nat)
  : C_ps_deriv_coef (fun _ => 1) k = C_of_R (INR (S k)) * 1 := idpath.
```

Tested by hand on it. The terms `1 · rᵏ` are bounded for `r ≤ 1`, the
derived terms `(k + 1) rᵏ` for `r < 1` only. So the two sets of radii
differ at `r = 1` and have the same least upper bound, as L4 says; L3
holds at `r = 0`, where the only nonzero term is `|a₀|`.

**Already in Quince.**

- `Complex/CPowerDerivative.v`: `C_ps_deriv_coef`, `Cmod_ps_deriv_coef`,
  `C_ps_deriv_bounded` (bounded at `r` gives the derived series bounded at
  each `0 < ρ < r`), `C_ps_derivable` (the theorem, with `f'` a
  hypothesis and the coefficients bounded at `r`).
- `Complex/CAnalyticDeriv.v`: `C_disc_values` (values given at the points
  of a disc form one map; the order of `R` is decided, so no choice), and
  `C_ps_deriv_sum`, which is F1's sum under `ps_bounded` at `r`.
- `Complex/CPsIdentity.v`: `C_ps_sum`, the same for the series itself.
- `Analysis/ComplexPowerSeries.v`: `C_ps_term`, `C_abel`,
  `C_ps_cv_bounded`, `C_radius_inside`.
  `Complex/CPowerSeriesCentre.v`: `C_radius_inside_at`.
- `Analysis/Radius.v`: `ps_bounded`, `radius_set`, `radius_set_0`,
  `is_radius`. `Analysis/ComplexSeries.v`: `C_sum_cv_abs`.
  `Reals/Derived.v`: `Rle_lt_dec`.
- `Complex/CPrincipalSeries.v`: `ps_entire`, `ps_entire_deriv` (the
  converse of L6), `ps_bounded_le`.

Quince lacks L1 to L7.

**Obstacles.**

- Beck's proof does not transfer. It uses Cauchy's integral formula for
  `f'` (his Theorem 5.1.1, p. 81) and termwise integration (his
  Corollary 7.4.10, p. 114). `C_ps_derivable` is already proved
  directly, so F1 is short from it.
- `ExcludedMiddle` enters F3 only, through `C_radius_inside_at`: a point
  inside a least upper bound lies below some radius with bounded terms
  only classically. F1 and F2 have none.
- `C_ps_disc_holomorphic` cannot live in `CPowerDerivative`, which
  `CAnalyticDeriv` imports; it needs `C_disc_values` from the latter.
- The header of `CPowerDerivative` says the derived series' sum "is a
  hypothesis, not constructed", and row (b)'s Sources cell says the same
  in other words; the batch corrects both.

**Split.** One sub-node, (b2) itself, one session: a new file after
`CAnalyticDeriv` (for example `Complex/CPowerRadius.v`) for L1 to L5 and
L7, and L6 beside `ps_entire_deriv` in `Complex/CPrincipalSeries`.
Locator: Beck, Theorem 8.1.2, p. 121. Cauchy's theorem for a disc (c2)
uses L1 and L2.

**Faults in the source.** None found.

**Checked against.** Beck, edition 1.6, p. 121 (rendered pages), pp. 81, 114
(page text). The Quince declarations named were found by `git grep` at
`2c4ebfcd`, and the statements typecheck there, with their proofs `Admitted`
unless a proof is shown, in a scratch file outside the repository.

## Holomorphic functions (c2)

Ready. Short: the chain from Darboux sums to the row's theorem compiled
with full proofs in a scratch file, about sixty lines, with no
`ExcludedMiddle`.

**Statement.** Beck, Proposition 4.1.8 (b), p. 63: for a piecewise smooth
path `γ` parametrized by `γ(t)`, `a ≤ t ≤ b`, and `f` continuous on `γ`,
define `−γ` by `−γ(t) := γ(a + b − t)`, `a ≤ t ≤ b`; then
`∫_{−γ} f = − ∫_γ f`.

The forms to prove:

- F1. For a real `h` and `J`: if `J` is the integral of `h` on `[a, b]`
  then it is the integral of `t ↦ h (a + b − t)` on `[a, b]`.
- F2. If `I` is the integral of `f` along `(g, g')` on `[a, b]`, then
  `−I` is the integral of `f` along the reversed path
  `t ↦ g (a + b − t)`, whose derivative is `t ↦ − g' (a + b − t)`.
- F3. The reversed path of a piecewise C¹ path is piecewise C¹, with the
  break points `a + b − t` in the opposite order.

Departures. F2 has no hypothesis on `f` or the path beyond the integral's
existence: `has_path_integral` is a relation, and the reflection holds for
every integrable integrand. Beck asks `f` continuous and `γ` piecewise
smooth, which is F2 with F3.

**Route.** This is not Beck's change of variables (see "Obstacles").

1. Reflect a Darboux sum: a lower sum of `f` on `[a, b]` is a lower sum of
   `t ↦ f (k − t)` on `[k − b, k − a]`, with the same value. Induction on
   the sum; the first piece `[a, c]` with constant `m` becomes the last
   piece `[k − c, k − a]`, appended by `lower_sum_concat` to a
   `lower_sum_one`. The same for upper sums.
2. So `squeezed` reflects, and with `k = a + b` the interval is `[a, b]`
   again (F1). The parts of a complex integral reflect one by one.
3. F2: the reversed integrand is `−1` times the reflected integrand;
   `C_has_integral_scal` and `C_has_integral_ext`.
4. F3: the derivative of `t ↦ g (a + b − t)` by
   `derivable_pt_lim_affine` on the parts; a C¹ piece on
   `[a + b − v, a + b − u]` reverses to one on `[u, v]`; pieces append at
   the right end (L11), which turns the reversed list into an induction.

**Lemmas in build order.** L1 to L7 and L11 compiled with full proofs; L8
to L10 and L12 are `Admitted`. `path_reverse_start` and
`path_reverse_end`, each one line, also compiled.

L1, L2. A Darboux sum of the reflected map. L3. `squeezed` reflects.

```coq
Lemma lower_sum_reflect (f : R -> R) (k a b s : R)
  : lower_sum f a b s -> lower_sum (fun t => f (k - t)) (k - b) (k - a) s.

Lemma upper_sum_reflect (f : R -> R) (k a b S : R)
  : upper_sum f a b S -> upper_sum (fun t => f (k - t)) (k - b) (k - a) S.

Lemma squeezed_reflect (f : R -> R) (k a b J : R)
  : squeezed f a b J -> squeezed (fun t => f (k - t)) (k - b) (k - a) J.
```

L4, L5. F1, for `squeezed` and for `RiemannInt`. L6. The complex integral.

```coq
Corollary squeezed_reverse (f : R -> R) (a b J : R)
  : squeezed f a b J -> squeezed (fun t => f (a + b - t)) a b J.

Theorem RiemannInt_reverse (f : R -> R) (a b : R) (p : Riemann_integrable f a b)
  (q : Riemann_integrable (fun t => f (a + b - t)) a b)
  : RiemannInt (fun t => f (a + b - t)) a b q = RiemannInt f a b p.

Lemma C_has_integral_reverse (g : R -> C) (a b : R) (I : C)
  : C_has_integral g a b I -> C_has_integral (fun t => g (a + b - t)) a b I.
```

L7. F2, with the reversed path and its derivative as definitions.

```coq
Definition path_reverse (g : R -> C) (a b : R) (t : R) : C := g (a + b - t).
Definition path_reverse' (g' : R -> C) (a b : R) (t : R) : C := - g' (a + b - t).

Lemma path_reverse_start (g : R -> C) (a b : R) : path_reverse g a b a = g b.
Lemma path_reverse_end (g : R -> C) (a b : R) : path_reverse g a b b = g a.

Theorem path_integral_reverse (f : C -> C) (g g' : R -> C) (a b : R) (I : C)
  : has_path_integral f g g' a b I
    -> has_path_integral f (path_reverse g a b) (path_reverse' g' a b) a b (- I).
```

L8 to L12. F3.

```coq
Lemma path_deriv_reverse (g : R -> C) (a b t : R) (l : C)
  : path_deriv g (a + b - t) l -> path_deriv (path_reverse g a b) t (- l).

Lemma IsC1On_reverse (g g' : R -> C) (a b u v : R)
  : IsC1On g g' (a + b - v) (a + b - u) -> IsC1On (path_reverse g a b) (path_reverse' g' a b) u v.

Lemma IsC1Piece_reverse (g g' : R -> C) (a b u v : R)
  : IsC1Piece g g' (a + b - v) (a + b - u)
    -> IsC1Piece (path_reverse g a b) (path_reverse' g' a b) u v.

Lemma IsPiecewiseC1_snoc (g g' : R -> C) (ts : list R)
  : forall a c b, IsPiecewiseC1 g g' a ts c -> IsC1Piece g g' c b
    -> IsPiecewiseC1 g g' a (ts ++ c :: nil) b.

Theorem IsPiecewiseC1_reverse (g g' : R -> C) (a b : R) (ts : list R)
  : IsPiecewiseC1 g g' a ts b
    -> IsPiecewiseC1 (path_reverse g a b) (path_reverse' g' a b) a
         (reverse (list_map (fun t => a + b - t) ts)) b.
```

The tests, which compiled: the reversed path starts at `g (a + b − a)`,
and one break at `c` goes to the break at `a + b − c`.

```coq
Example path_reverse_at_a (g : R -> C) (a b : R) : path_reverse g a b a = g (a + b - a) := idpath.

Example reverse_break (a b c : R)
  : reverse (list_map (fun t => a + b - t) (c :: nil)) = (a + b - c) :: nil := idpath.
```

**Already in Quince.**

- `Analysis/DarbouxSums.v`: `lower_sum`, `upper_sum` (inductive, pieces
  from the left), `lower_sum_one`, `upper_sum_one`, `lower_sum_eq`.
  `Analysis/DarbouxAlgebra.v`: `lower_sum_concat`, `upper_sum_concat`.
- `Analysis/IntegralLinear.v`: `squeezed`, `RiemannInt_squeeze`,
  `integrable_squeezed`.
- `Complex/CIntegral.v`: `C_has_integral_squeezed`,
  `C_has_integral_of_squeezed`, `C_has_integral_scal`,
  `C_has_integral_ext`.
- `Complex/CPathIntegral.v`: `has_path_integral`; its header says
  reversing a path "is not here". `Complex/CPath.v`: `path_deriv`,
  `IsC1On`, `IsC1Piece`, `IsPiecewiseC1`.
- `Analysis/ChainRule.v`: `derivable_pt_lim_affine`,
  `derivable_pt_lim_reflect`. `Hierarchy/List.v`: `reverse`, `list_map`;
  `Hierarchy/ListReverse.v`: `reverse_cons`.
- Two special cases are present, both under `ExcludedMiddle` and by
  primitives: `Analysis/IntegralReflect.v`, `riemann_reflect_continuous`
  (`t ↦ 1 − t`, `f` continuous everywhere), and
  `Complex/CSegmentSplit.v`, `segment_reverse` (a segment in a convex set
  on which `f` is continuous). Leave both; L5 and L7 are the general
  statements.

Quince lacks L1 to L12; no concatenation lemma for `IsPiecewiseC1` was
found.

**Obstacles.**

- The row says "by a change of variables in section 5's integral", as
  Beck's proof does. That route is worse here.
  `IntegrationRules.RiemannInt_substitution` and
  `SubstitutionOn.RiemannInt_subst_on_rev` need `ExcludedMiddle` and a
  continuous integrand, and the integrand of a piecewise C¹ path may jump
  at a break point. Reflecting Darboux sums has no such limit and needs
  no `ExcludedMiddle`.
- `a + b − b` is not `a` by computation, so L4 transports along two
  `cring_paths` equations.

**Split.** One sub-node, (c2) itself, one session: L1 and L2 in
`Analysis/DarbouxAlgebra`, L3 to L5 in `Analysis/IntegralReflect`, L6 in
`Complex/CIntegral`, L7 to L12 in a new `Complex/CPathReverse.v`.
Locator: Beck, Proposition 4.1.8 (b), p. 63.

**Faults in the source.** None found.

**Checked against.** Beck, edition 1.6, p. 63 (rendered pages). The Quince
declarations named were found by `git grep` at `2c4ebfcd`, and the
statements typecheck there, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## Holomorphic functions (c3)

(c3a) and (c3b) are ready. (c3c), the derivative of `Log`, is blocked on
Holomorphic functions (a3), which is absent and ready.

**Statements.**

- Beck, Example 4.2.3, p. 65: since
  `d/dz ((1/2i)(exp(iz) − exp(−iz))) = (1/2)(exp(iz) + exp(−iz))`,
  `F(z) = sin z` is an antiderivative of `f(z) = cos z` on `C`.
- Beck, Definition 3.4.4, p. 49: `sin z := (1/2i)(exp(iz) − exp(−iz))`,
  `cos z := (1/2)(exp(iz) + exp(−iz))`. The same page checks that
  `sin z` is the real `sin x` at a real `z = x`. Proposition 3.4.5, pp.
  49–50, lists `cos² z + sin² z = 1`, `d/dz sin z = cos z` and
  `d/dz cos z = − sin z` (those three on p. 50) without proof.
- Beck, Example 4.2.4, p. 65: `F(z) = Log(z)` is an antiderivative of
  `f(z) = 1/z` on `C ∖ R≤0`.
- Beck, Definition 3.5.2, p. 51: `Arg z` is the unique argument of
  `z ≠ 0` in `(−π, π]`, and `Log(z) := ln |z| + i Arg(z)` on `C ∖ {0}`.
  Definition 3.5.1, p. 51: a branch of the logarithm on a region `G` is a
  continuous `Log : G → C` with `exp(Log z) = z`. Proposition 3.5.4, p.
  52: a branch of the logarithm on `G` is differentiable on `G` with
  derivative `1/z`.

The forms to prove:

- F1. `sin` and `cos` on `C`, by Definition 3.4.4.
- F2. `sin' = cos` and `cos' = − sin` at every point; so `sin` is a
  primitive of `cos` on `C`.
- F3. `sin² + cos² = 1`; on the real axis they are the real `sin` and
  `cos`.
- F4. On the slit plane `C ∖ R≤0`: `Arg z := 2 arctan (Im z / (|z| + Re
  z))` lies in `(−π, π)`, and `|z| cos (Arg z) = Re z`,
  `|z| sin (Arg z) = Im z`.
- F5. `Log z := ln |z| + i Arg z` has `exp (Log z) = z` on the slit plane.
- F6. `Log` is continuous on the slit plane.
- F7. `Log' z = 1 / z` on the slit plane; so `Log` is a primitive of
  `1 / z` there.

Departures. The slit plane is the predicate `Im z = 0 → 0 < Re z`. F4's
formula for `Arg` is this hint's own, the half-angle formula; Beck defines
`Arg` by uniqueness and proves neither existence nor uniqueness. The
formula is right only on the slit plane: on the negative real axis Beck's
`Arg` is `π`, and the formula divides by `0`. The row asks for
`C ∖ R≤0` only, so `Log` is not extended. That an argument in `(−π, π]`
is unique is not proved here; nothing in the row needs it.

**Route.**

1. F1, F2: `Cexp` is its own derivative (`C_derivable_pt_lim_Cexp`); the
   chain rule with `w ↦ i w` and `w ↦ −(i w)`, then the sum, the constant
   factor and a ring identity. Following Beck's Example 4.2.3.
2. F3: `Cexp_mult_neg` gives `exp(iz) exp(−iz) = 1`, and the identity is
   algebra. On the reals, `Cexp_Ci` gives `exp(ix) = cos x + i sin x`,
   and `sin_cos_neg` the value at `−x`; that needs `ExcludedMiddle`, as
   `TrigIdentities` does.
3. F4: with `t = Im z / (|z| + Re z)` and `θ = arctan t`,
   `cos 2θ = (1 − t²)/(1 + t²)` and `sin 2θ = 2t/(1 + t²)`, from
   `sin_cos_plus`, `tan_arctan`, `sin2_cos2` and `cos θ > 0`
   (`cos_pos_pi_half` with `arctan_bounds`). On the slit plane
   `|z| + Re z > 0`, and with `|z|² = (Re z)² + (Im z)²` the two quotients
   are `Re z / |z|` and `Im z / |z|`. The bounds are `arctan_bounds`
   doubled.
4. F5: `Cexp_Re_Im` gives
   `exp (Log z) = exps (ln |z|) (cos (Arg z) + i sin (Arg z))`;
   `exp_is_series` and `exp_ln` turn the factor into `|z|`; then F4.
5. F6: `Re`, `Im` and the modulus are continuous as maps into `C`
   through `C_of_R`, each being 1-Lipschitz (`Rabs_Re_le`, `Rabs_Im_le`,
   `Cmod_triang_inv`); a real map continuous at `p z₀` composes with them
   (L8). `ln` is continuous at `|z| > 0` (`continuity_ln`), `arctan`
   everywhere (`derivable_pt_lim_arctan` with `derivable_continuous_pt`),
   and the quotient by `C_limit_div` of (a2), or `C_limit_mult` with
   `C_limit_inv`. `C_parts` writes `Log z` as
   `C_of_R (ln |z|) + i C_of_R (Arg z)`.
6. F7: (a3)'s `C_derivable_pt_lim_inverse` with `f := Cexp`, `g := CLog`
   and `w₀ := z`. Its hypotheses: `Cexp (CLog w) = w` near `z` by F5 and
   the ball of L10; continuity by F6; the derivative of `Cexp` at `CLog z`
   is `Cexp (CLog z) = z`, nonzero by L9. Following Beck's proof of
   Proposition 3.5.4.

**Lemmas in build order.**

L1. F1. L2, L3. F2. L4. F3.

```coq
Definition Csin (z : C) : C := (Cexp (Ci * z) - Cexp (- (Ci * z))) / (2 * Ci).
Definition Ccos (z : C) : C := (Cexp (Ci * z) + Cexp (- (Ci * z))) / 2.

Lemma C_derivable_pt_lim_Csin (z : C) : C_derivable_pt_lim Csin z (Ccos z).
Lemma C_derivable_pt_lim_Ccos (z : C) : C_derivable_pt_lim Ccos z (- Csin z).

Corollary Csin_entire : holomorphic_on (fun _ => Unit) Csin Ccos.
Corollary Ccos_entire : holomorphic_on (fun _ => Unit) Ccos (fun z => - Csin z).

Lemma Csin2_Ccos2 (z : C) : Csin z * Csin z + Ccos z * Ccos z = 1.

(* in a section with `{ExcludedMiddle} *)
Lemma Csin_C_of_R (x : R) : Csin (C_of_R x) = C_of_R (sin x).
Lemma Ccos_C_of_R (x : R) : Ccos (C_of_R x) = C_of_R (cos x).
```

L5 to L8. Real-valued maps on `C`, for F6.

```coq
Lemma C_continuous_Re (z0 : C) : C_continuous_at (fun z => C_of_R (Re z)) z0.
Lemma C_continuous_Im (z0 : C) : C_continuous_at (fun z => C_of_R (Im z)) z0.
Lemma C_continuous_Cmod (z0 : C) : C_continuous_at (fun z => C_of_R (Cmod z)) z0.

Lemma C_continuous_real_comp (phi : R -> R) (p : C -> R) (z0 : C)
  (hp : C_continuous_at (fun z => C_of_R (p z)) z0) (hphi : continuity_pt phi (p z0))
  : C_continuous_at (fun z => C_of_R (phi (p z))) z0.
```

L9, L10. The slit plane: positive denominator, no zero, open.

```coq
Definition Cslit (z : C) : Type := Im z = 0 -> 0 < Re z.

Lemma Cslit_pos (z : C) (hz : Cslit z) : 0 < Cmod z + Re z.
Lemma Cslit_neq_0 (z : C) (hz : Cslit z) : z <> 0.
Lemma Cslit_ball (z : C) (hz : Cslit z)
  : {d : R & ((0 < d) * (forall w, Cmod (w - z) < d -> Cslit w))%type}.
```

L11 to L14. F4 and F5. L15 to L17. F6 and F7. All in a section with
`` `{ExcludedMiddle} ``, since `arctan` is defined under it.

```coq
Definition CArg (z : C) : R := 2 * arctan (Im z / (Cmod z + Re z)).
Definition CLog (z : C) : C := Build_C (ln (Cmod z)) (CArg z).

Lemma CArg_bounds (z : C) : (- pi < CArg z) * (CArg z < pi).
Lemma cos_double_arctan (t : R) : cos (2 * arctan t) = (1 - t * t) / (1 + t * t).
Lemma sin_double_arctan (t : R) : sin (2 * arctan t) = 2 * t / (1 + t * t).
Lemma CArg_cos_sin (z : C) (hz : Cslit z)
  : (Cmod z * cos (CArg z) = Re z) * (Cmod z * sin (CArg z) = Im z).
Theorem Cexp_CLog (z : C) (hz : Cslit z) : Cexp (CLog z) = z.

Theorem CLog_continuous (z : C) (hz : Cslit z) : C_continuous_at CLog z.
Theorem C_derivable_pt_lim_CLog (z : C) (hz : Cslit z) : C_derivable_pt_lim CLog z (/ z).
Corollary CLog_holomorphic : holomorphic_on Cslit CLog (fun z => / z).

Lemma CLog_C_of_R (x : R) (hx : 0 < x) : CLog (C_of_R x) = C_of_R (ln x).
```

The tests, which compiled. `sin 0 = 0`; and `Arg i = π/2`, the value in
Beck's Example 3.5.3 (p. 51), which checks the half-angle formula.

```coq
Example Csin_0 : Csin 0 = 0.
Proof.
  unfold Csin. assert (e : Ci * 0 = (0 : C)) by cring_paths.
  assert (e' : - (0 : C) = 0) by cring_paths.
  rewrite e, e'. cring_paths.
Qed.

Example CArg_Ci : CArg Ci = pi / 2.
Proof.
  unfold CArg. cbn [Im Re Ci]. rewrite Cmod_Ci.
  pose proof Rlt_0_1 as H1. pose proof Rlt_0_2 as H2. pose proof Rlt_0_4 as H4.
  assert (e0 : (1 : R) + 0 = 1) by cring_paths.
  rewrite e0.
  assert (e : 1 / 1 = (1 : R)) by cfield_lra.
  rewrite e, arctan_1.
  assert (e4 : (4 : R) = 2 * 2) by cring_paths.
  rewrite e4. cfield_lra.
Qed.
```

Tested by hand: at `z = 1 − i`, `t = −1/(√2 + 1) = −(√2 − 1) = −tan (π/8)`,
so `Arg z = −π/4`, as in Example 3.5.3; and F4's algebra,
`(|z| + x)² − y² = 2x (|z| + x)` and `(|z| + x)² + y² = 2|z| (|z| + x)`
for `|z|² = x² + y²`.

**Already in Quince.**

- `Analysis/ComplexExp.v`: `Cexp`, `Cexp_0`, `Cexp_Ci`
  (`Cexp (Ci * C_of_R t) = Build_C (cos t) (sin t)`, no
  `ExcludedMiddle`). `Complex/CExpAdd.v`: `Cexp_add`, `Cexp_mult_neg`,
  `Cexp_Re_Im`
  (`Cexp z = C_of_R (exps (Re z)) * Build_C (cos (Im z)) (sin (Im z))`).
  `Complex/CPowerDerivative.v`: `C_derivable_pt_lim_Cexp`,
  `Cexp_entire`.
- `Complex/CDerivative.v`: `C_derivable_pt_lim_comp`,
  `C_derivable_pt_lim_scal`, `C_derivable_pt_lim_plus`,
  `C_derivable_pt_lim_minus`, `C_derivable_pt_lim_neg`.
- `Analysis/Arctan.v` (under `ExcludedMiddle`): `arctan`,
  `arctan_bounds`, `tan_arctan`, `arctan_0`, `arctan_1`,
  `derivable_pt_lim_arctan`. `Analysis/Tan.v`: `tan`, `cos_pos_pi_half`.
  `Analysis/TrigIdentities.v`: `sin2_cos2`, `sin_cos_neg`,
  `sin_cos_plus`.
- `Analysis/Ln.v`: `ln`, `exp_ln`. `Analysis/Exp.v`: `exp_is_series`
  (`exp = exps`). `Analysis/LnDerivative.v`: `continuity_ln`.
  `Analysis/Derivatives.v`: `derivable_continuous_pt`.
- `Analysis/ComplexModulus.v`: `Cmod`, `Cmod_sq`, `Cmod_pos`,
  `Cmod_C_of_R`, `Cmod_Ci`, `Rabs_Re_le`, `Rabs_Im_le`,
  `Cmod_triang_inv`. `Analysis/Complex.v`: `C_parts`
  (`z = C_of_R (Re z) + Ci * C_of_R (Im z)`), `C_of_R`, `Ci`.

Quince lacks: `sin` and `cos` on `C`; any argument or logarithm on `C`
(searched for `Arg`, `Carg`, `Clog`, `atan2`, `polar`); continuity of
`Re`, `Im` and the modulus as maps on `C`. `Complex/CArgument.v` uses a
primitive of `1 / w` on the disc about `1` in place of `Log`, as row
"Laurent series (c1)" says.

**Obstacles.**

- `ExcludedMiddle`: `arctan` and the identities of `TrigIdentities` are
  under it, so F4 to F7 and the real-axis half of F3 are. F1, F2 and
  `sin² + cos² = 1` need none.
- The row's Sources cell says the row is "over (c) and section 5's
  Complex numbers (b)". The derivative of `Log` also needs row (a3), and
  `Cexp_Re_Im` is row (b3)'s.
- `2 * Ci` and `/ 2` typecheck at type `C`; proving `(2 : C) ≠ 0` and
  dividing by it is the work (`pitfalls.md`, Notations, "Scopes and
  numerals"). `C_of_R 2` is an alternative.
- A quotient `Im w / (|w| + Re w)` is a quotient in `R`; to use
  `C_limit_div` it must be read as `C_of_R (Im w) / C_of_R (|w| + Re w)`
  where the denominator is nonzero, that is, near `z` by L10.

**Split.**

- (c3a): `sin` and `cos` on `C`. L1 to L4. Locators: Beck, Definition
  3.4.4 (p. 49), Proposition 3.4.5 (pp. 49–50), Example 4.2.3 (p. 65).
  One file, for example `Complex/CTrig.v`.
- (c3b): the principal argument and logarithm, `exp (Log z) = z`. L9 to
  L14 and `CLog_C_of_R`. Locators: Beck, Definitions 3.5.1 and 3.5.2
  (p. 51), Example 3.5.3 (p. 51). One file, for example
  `Complex/CLog.v`.
- (c3c): `Log` continuous and a primitive of `1 / z`. L5 to L8, L15 to
  L17. Locators: Beck, Proposition 3.5.4 (p. 52), Example 4.2.4 (p. 65).
  Needs (c3b) and Holomorphic functions (a3).

**Faults in the source.** Beck, proof of Proposition 3.5.4, p. 52, applies
Proposition 2.2.8 with `H := {Log(z) : z ∈ G}`, the image of `Log`.
Proposition 2.2.8 (p. 28) assumes both sets open, and the proof does not
show that this image is open. Checked by reading both pages. The gap does
not reach F7: (a3)'s local form F1 asks for a derivative of `f` only at
the point `g w₀`, and `exp` has one everywhere. Beck also states, on
p. 51, that `Log` is a branch on `C ∖ R≤0`, that is, continuous there,
without proof; F6 supplies it.

**Checked against.** Beck, edition 1.6, pp. 28, 49–52, 65 (rendered pages).
The Quince declarations named were found by `git grep` at `2c4ebfcd`, and
the statements typecheck there, with their proofs `Admitted` unless a proof
is shown, in a scratch file outside the repository.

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
