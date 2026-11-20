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
- `Hierarchy/DecField.v`: `npow_nonzero`.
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
has `cos` and `sin`, which on the cuts take `ExcludedMiddle`, as
everything here does.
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
  coefficients is a hypothesis.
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
   derived series above `u`. So `ExcludedMiddle` enters only through
   `Rle_lt_dec`, which takes it on the cuts.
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

L7. F3, with `` `{ExcludedMiddle} `` on each lemma that uses it.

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
  at a break point. Reflecting Darboux sums has no such limit.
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

(* `{ExcludedMiddle} on each declaration that uses it *)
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

L11 to L14. F4 and F5. L15 to L17. F6 and F7. All with
`` `{ExcludedMiddle} `` on each lemma that uses it, since `arctan` is defined under it.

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

(* `{ExcludedMiddle} on each declaration that uses it *)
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

## Cauchy's theorem for a disc (a2)

Two of the row's three clauses are worth building. Equal integrals along two
paths with the same ends is ready now on a disc. The primitive on a convex open
set is a corollary of (a3) and should wait for it. Rectifiable curves are a far
target.

**Statements.**

- Tao, Notes 3, Corollary 13 (local Cauchy theorem): for `U` convex and open and
  `f` holomorphic on `U`, (1) `f` has an antiderivative on `U`; (2) `∫_γ f = 0`
  for every closed rectifiable curve in `U`; (3) `∫_γ₁ f = ∫_γ₂ f` for two
  rectifiable curves in `U` with the same initial and the same terminal point.
  Its proof cites Corollary 11 (closed polygonal paths) and Theorems 28 and 31
  of Tao's Notes 2, which were not read.
- Beck, Theorem 4.2.5 (p. 65): `∫_γ f = F(γ(b)) − F(γ(a))` when `F` is an
  antiderivative of `f`; Corollaries 5.2.4 and 5.2.5 (p. 84): on a
  simply-connected region a holomorphic function has an antiderivative, and its
  integral does not depend on the path between two points. Beck's
  "simply connected" is defined by homotopy (Definition 5.2.2, p. 84).

**Route.**

1. Same ends, with a primitive given. If `F' = f` along two paths with the same
   ends, both integrals are `F(end) − F(start)` by `path_integral_primitive`,
   and `C_has_integral_unique` identifies each given value with that. No set
   appears.
2. On a disc, `disc_primitive` supplies `F`, with row (a)'s exceptional point
   kept.
3. After (a3): a convex set is star-shaped about each of its points
   (`C_star_shaped_convex`, proved in a scratch file), so the primitive, the
   closed-path theorem and path independence on a convex open set are (a3)'s
   theorems at any centre. A closed path supplies its own centre `g a`, so
   `cauchy_convex` is not truncated. `convex_primitive` is `merely`: a centre
   must be chosen, and `U` may be empty.
4. Rectifiable curves: not planned. Nothing in `theories/` or the map defines a
   rectifiable curve, bounded variation or a Stieltjes integral (searched for
   "rectifiable", "bounded variation" and "stieltjes" at `2c4ebfcd`; the only
   hits are this row and the header of `Complex/CDiscPrimitive.v`, which says it
   has piecewise C¹ paths where Tao has rectifiable curves). Tao's integral
   along a rectifiable curve is built in his Notes 2. When clauses 1 and 2 land,
   keep the rectifiable clause as the row's remainder.

**Lemmas in build order.**

1. If `F' = f` along two piecewise C¹ paths with the same ends, the two
   integrals of `f` are equal.

   ```coq
   Lemma path_integral_same_ends `{ExcludedMiddle} (F f : C -> C) (g g' k k' : R -> C)
     (a b a2 b2 : R) (ts ts2 : list R)
     (hg : IsPiecewiseC1 g g' a ts b) (hk : IsPiecewiseC1 k k' a2 ts2 b2)
     (hFg : forall t, a ≤ t -> t ≤ b -> C_derivable_pt_lim F (g t) (f (g t)))
     (hFk : forall t, a2 ≤ t -> t ≤ b2 -> C_derivable_pt_lim F (k t) (f (k t)))
     (hfg : forall t, a ≤ t -> t ≤ b -> C_continuous_at f (g t))
     (hfk : forall t, a2 ≤ t -> t ≤ b2 -> C_continuous_at f (k t))
     (e0 : g a = k a2) (e1 : g b = k b2) (I J : C)
     (hI : has_path_integral f g g' a b I) (hJ : has_path_integral f k k' a2 b2 J)
     : I = J.
   ```

2. Two paths in a disc with the same ends, for `f` differentiable off one point
   `p` and continuous at `p`.

   ```coq
   Theorem disc_path_independent `{ExcludedMiddle} (f f' : C -> C) (c p : C) (r : R)
     (hf : forall z, Cdisc c r z -> z <> p -> C_derivable_pt_lim f z (f' z))
     (hp : C_continuous_at f p)
     (g g' k k' : R -> C) (a b a2 b2 : R) (ts ts2 : list R)
     (hg : IsPiecewiseC1 g g' a ts b) (hk : IsPiecewiseC1 k k' a2 ts2 b2)
     (hgin : forall t, a ≤ t -> t ≤ b -> Cdisc c r (g t))
     (hkin : forall t, a2 ≤ t -> t ≤ b2 -> Cdisc c r (k t))
     (e0 : g a = k a2) (e1 : g b = k b2) (I J : C)
     (hI : has_path_integral f g g' a b I) (hJ : has_path_integral f k k' a2 b2 J)
     : I = J.
   ```

3. After (a3). A convex set, and that it is star-shaped about each of its
   points (proved in a scratch file; `C_open` and `C_star_shaped` are (a3)'s
   definitions).

   ```coq
   Definition C_convex (U : C -> Type) : Type
     := forall a b t, U a -> U b -> 0 ≤ t -> t ≤ 1 -> U (Csegment a b t).

   Lemma C_star_shaped_convex (U : C -> Type) (hU : C_convex U) (c : C) (hc : U c)
     : C_star_shaped U c.

   Example C_convex_disc (c : C) (r : R) : C_convex (Cdisc c r)
     := fun a b t ha hb t0 t1 => Cdisc_convex c a b r t ha hb t0 t1.
   ```

4. On a convex open set: a primitive exists; a closed path has integral `0`; two
   paths with the same ends have equal integrals.

   ```coq
   Corollary convex_primitive `{ExcludedMiddle} (U : C -> Type) (f f' : C -> C)
     (hopen : C_open U) (hconv : C_convex U) (hf : holomorphic_on U f f')
     : merely {F : C -> C & holomorphic_on U F f}.

   Corollary cauchy_convex `{ExcludedMiddle} (U : C -> Type) (f f' : C -> C)
     (hopen : C_open U) (hconv : C_convex U) (hf : holomorphic_on U f f')
     (g g' : R -> C) (a b : R) (ts : list R) (hg : IsPiecewiseC1 g g' a ts b)
     (hcl : g b = g a) (hin : forall t, a ≤ t -> t ≤ b -> U (g t))
     : has_path_integral f g g' a b 0.

   Corollary convex_path_independent `{ExcludedMiddle} (U : C -> Type) (f f' : C -> C)
     (hopen : C_open U) (hconv : C_convex U) (hf : holomorphic_on U f f')
     (g g' k k' : R -> C) (a b a2 b2 : R) (ts ts2 : list R)
     (hg : IsPiecewiseC1 g g' a ts b) (hk : IsPiecewiseC1 k k' a2 ts2 b2)
     (hgin : forall t, a ≤ t -> t ≤ b -> U (g t)) (hkin : forall t, a2 ≤ t -> t ≤ b2 -> U (k t))
     (e0 : g a = k a2) (e1 : g b = k b2) (I J : C)
     (hI : has_path_integral f g g' a b I) (hJ : has_path_integral f k k' a2 b2 J)
     : I = J.
   ```

**Already in Quince.**

- `Complex/CPathPrimitive.v`: `path_integral_primitive` (the integral is
  `F (g b) - F (g a)`), `path_integral_primitive_closed`.
- `Complex/CIntegral.v`: `C_has_integral_unique`.
- `Complex/CDiscPrimitive.v`: `disc_primitive` (a primitive on a disc, with the
  exceptional point), `cauchy_disc` (closed piecewise C¹ paths in the disc).
- `Complex/CGoursatVertex.v`: `disc_continuous` (`f` is continuous on the disc,
  from the two hypotheses of lemma 2).
- `Complex/CSegment.v`: `Cdisc_convex`. `Complex/CPath.v`: `IsPiecewiseC1_le`
  (`a ≤ b`, so the point `g a` exists).

**Obstacles.**

- `ExcludedMiddle` enters only through `path_integral_primitive` and
  `disc_primitive`. No `Funext`, no choice.
- Do not prove the convex case by repeating the disc proof on a convex set. It
  needs the same tube as (a3), and (a3) then gives it for nothing.

**Split.** One batch now: lemmas 1 and 2, in a new file beside
`Complex/CPathPrimitive.v`. Lemmas 3 and 4 are a few lines each after (a3) and
can land with it.

**Checked against.** Tao, Notes 3 (the web page, read 2026-11-17); Beck,
edition 1.6, p. 65 (page text), p. 84 (rendered pages). The Quince
declarations named were found by `git grep` at `2c4ebfcd`, and the
statements typecheck there, with their proofs `Admitted` unless the hint
says a proof compiled, in a scratch file outside the repository.

## Cauchy's theorem for a disc (a3)

Landed in `Complex/CStarTube` and `CStarPrimitive`, by the route below. Departures:
`star_triangle` also returns the disc about `z` inside `U`, which
`star_integral_derivable` needs for `star_integral_spec` at `w`; the far case of
`star_tube` is its own lemma, `star_rescale`; `C_star_shaped_disc` needs no
`0 < r`. `CDiscPrimitive.disc_integral_derivable` still does lemma 5's argument
inline.

**Statements.**

- Tao, Notes 3, Exercise 16: `U` is star-shaped when there is `z₀ ∈ U` such
  that for every `z ∈ U` the segment `{(1 − t) z₀ + t z : t ∈ [0, 1]}` lies in
  `U`; every star-shaped set is simply connected. Theorem 14 (simply connected
  case): `∫_γ f = 0` for every closed curve in `U`, and `f` has an
  antiderivative. Tao records Theorem 14 as a special case of his Theorem 4, the
  homotopy form; this row does not go that way.
- Tao, Notes 3, Corollary 13 and Theorem 8 (Goursat): the route here is
  Corollary 13's, Goursat's theorem and then a primitive by integrating along
  segments, moved from a convex set to a star-shaped one.
- Beck, Theorem 4.2.9 (p. 66; proof pp. 66–67): if `f` is continuous and its
  integrals along closed paths vanish, `F(z) := ∫_{γ_z} f` is an antiderivative.
  Its last step, `(F(z + h) − F(z))/h − f(z) = (1/h) ∫_λ (f(w) − f(z)) dw` along
  the segment `λ`, is lemma 6 below. Beck has no star-shaped sets (searched the
  text for "star").
- The statement proved, worked out here: for `U` open and star-shaped about `c`
  and `f` holomorphic on `U`, the function `F(z) := ∫_{[c, z]} f` has `F' = f`
  on `U`, and `∫_γ f = 0` for every closed piecewise C¹ path in `U`. No stored
  work proves this form. Ash and Novinger's book is said to; its site was
  unreachable and nothing was read in it.

**Departures.** Paths are piecewise C¹, as in row (a). `U` is any predicate
`C -> Type`, with openness and star-shapedness as hypotheses; no exceptional
point, because (b2) does not need one (the slope of a holomorphic function is
holomorphic, `C_slope_holomorphic`).

**Route.**

1. The tube. Let `U` be open and star-shaped about `c`, and `z ∈ U`. Take balls
   of radii `e₁` about `c` and `e₂` about `z` in `U`, put
   `s₀ := (e₁/2)/(|z − c| + 1)` and `d := min(e₁/2, s₀ e₂)`. If
   `|x − (c + t(z − c))| < d` with `0 ≤ t ≤ 1`, then `x ∈ U`: for `t ≤ s₀`,
   `|x − c| < d + s₀ |z − c| ≤ e₁`; for `t > s₀`, `x = c + t(y − c)` with
   `y := z + (x − c − t(z − c))/t`, and `|y − z| < d/t < e₂`. The case split is
   `Rle_lt_dec`.
2. The closed tube `Ctube a b ρ`: the points within `ρ + e` of the segment for
   every `e > 0`. It is convex because `Csegment a b` is affine in `t`, closed
   under limits of sequences by an `e/2` argument, and inside the open tube of
   any radius `d > ρ`. No extreme-value theorem is used.
3. Goursat on the tube: `goursat_convex` with `X := Ctube c z (d/2)`.
4. The triangle. `c`, `z` and every `w` with `|w − z| < d/2` are in the tube, so
   `∫_{[c,z]} f + ∫_{[z,w]} f + ∫_{[w,c]} f = 0`; `segment_reverse` on the tube
   turns the last into `−∫_{[c,w]} f`.
5. `F z := ∫_{[c,z]} f` for `z ∈ U`, and `0` otherwise; the case is decided by
   `LEM (merely (U z))`. So `F w − F z = ∫_{[z,w]} f` for `w` near `z`.
6. The derivative: `F w − F z − f(z)(w − z) = ∫_{[z,w]} (f − f(z))`, at most
   `ε |w − z|` by continuity of `f` at `z` (`segment_const`, `segment_bound`).
   The proof of `disc_integral_derivable` does this inline; state it once as
   `primitive_of_segments` and use it here.
7. Closed paths by `path_integral_primitive_closed`; same ends by (a2)'s
   lemma 1.

**Lemmas in build order.**

1. Open sets and star-shaped sets of `C`, as predicates.

   ```coq
   Definition C_open (U : C -> Type) : Type
     := forall z, U z -> merely {e : R & ((0 < e) * (forall w, Cmod (w - z) < e -> U w))%type}.

   Definition C_star_shaped (U : C -> Type) (c : C) : Type
     := forall z t, U z -> 0 ≤ t -> t ≤ 1 -> U (Csegment c z t).

   Example C_open_disc (c : C) (r : R) : C_open (Cdisc c r).

   Example C_star_shaped_disc (c : C) (r : R) : C_star_shaped (Cdisc c r) c.
   ```

2. The closed tube of radius `ρ` about the segment from `a` to `b`: a point
   within `ρ` of the segment is in it; it is convex; it is closed under limits;
   its points are within any `d > ρ` of the segment.

   ```coq
   Definition Ctube (a b : C) (rho : R) (x : C) : Type
     := forall e : R, 0 < e
        -> merely {t : R & ((0 ≤ t) * (t ≤ 1) * (Cmod (x - Csegment a b t) < rho + e))%type}.

   Lemma Ctube_near (a b x : C) (rho t : R) (t0 : 0 ≤ t) (t1 : t ≤ 1)
     (hx : Cmod (x - Csegment a b t) ≤ rho) : Ctube a b rho x.

   Lemma Ctube_convex (a b : C) (rho : R) (x y : C) (s : R) (hx : Ctube a b rho x)
     (hy : Ctube a b rho y) (s0 : 0 ≤ s) (s1 : s ≤ 1) : Ctube a b rho (Csegment x y s).

   Lemma Ctube_closed (a b : C) (rho : R) (u : nat -> C) (l : C)
     (hu : forall n, Ctube a b rho (u n)) (hl : C_cv u l) : Ctube a b rho l.

   Lemma Ctube_inside (a b x : C) (rho d : R) (hd : rho < d) (hx : Ctube a b rho x)
     : merely {t : R & ((0 ≤ t) * (t ≤ 1) * (Cmod (x - Csegment a b t) < d))%type}.
   ```

3. An open set star-shaped about `c` holds every point within some `d > 0` of
   the segment from `c` to `z`, for each `z` in it. Proved in a scratch file.

   ```coq
   Lemma star_tube (U : C -> Type) (c : C) (hopen : C_open U) (hstar : C_star_shaped U c)
     (z : C) (hz : U z)
     : merely {d : R & ((0 < d)
         * (forall t w, 0 ≤ t -> t ≤ 1 -> Cmod (w - Csegment c z t) < d -> U w))%type}.
   ```

4. If the open tube of radius `d` about a segment is in `U` and `ρ < d`, a
   triangle with vertices in the closed tube of radius `ρ` has integral `0`.
   Proved in a scratch file from `goursat_convex` and lemma 2.

   ```coq
   Lemma goursat_tube `{ExcludedMiddle} (U : C -> Type) (f f' : C -> C)
     (hf : holomorphic_on U f f') (a b : C) (rho d : R) (hd : rho < d)
     (htube : forall t w, 0 ≤ t -> t ≤ 1 -> Cmod (w - Csegment a b t) < d -> U w)
     (x y z I : C) (hx : Ctube a b rho x) (hy : Ctube a b rho y) (hz : Ctube a b rho z)
     (hI : has_triangle_integral f x y z I) : I = 0.
   ```

5. If the integral of `f` along each short segment from `z` is `F w − F z`, and
   `f` is continuous at `z`, then `F' z = f z`.

   ```coq
   Lemma primitive_of_segments `{ExcludedMiddle} (F f : C -> C) (z : C) (rho : R) (prho : 0 < rho)
     (hc : C_continuous_at f z)
     (hseg : forall w, Cmod (w - z) < rho -> has_segment_integral f z w (F w - F z))
     : C_derivable_pt_lim F z (f z).
   ```

6. In a section over `U`, `f`, `f'` and the centre `c`: `f` is continuous on
   `U`; for `w` near `z`,
   `∫_{[c,z]} f + ∫_{[z,w]} f = ∫_{[c,w]} f`; the integral from the centre; its
   derivative is `f`; the primitive; closed paths; same ends. All but the last
   are proved in a scratch file from lemmas 2 to 5.

   ```coq
   Section Star.
     Context (U : C -> Type) (f f' : C -> C) (c : C)
       (hopen : C_open U) (hstar : C_star_shaped U c) (hf : holomorphic_on U f f').

   Lemma star_continuous (z : C) (hz : merely (U z)) : C_continuous_at f z.

   Lemma star_triangle (z : C) (hz : U z)
     : merely {rho : R & prod (0 < rho)
         (forall w I1 I2 I3, Cmod (w - z) < rho
            -> has_segment_integral f c z I1 -> has_segment_integral f z w I2
            -> has_segment_integral f c w I3 -> I1 + I2 = I3)}.

   Definition star_integral (z : C) : C :=
     match LEM (merely (U z)) _ with
     | inl u => (segment_integral_exists f c z (fun t t0 t1 =>
                   star_continuous _ (Trunc_functor (-1) (fun v => hstar z t v t0 t1) u))).1
     | inr _ => 0
     end.

   Lemma star_integral_spec (z : C) (hz : merely (U z))
     : has_segment_integral f c z (star_integral z).

   Theorem star_integral_derivable (z : C) (hz : U z)
     : C_derivable_pt_lim star_integral z (f z).

   Corollary star_primitive : {F : C -> C & holomorphic_on U F f}.

   Theorem cauchy_star (g g' : R -> C) (a b : R) (ts : list R) (hg : IsPiecewiseC1 g g' a ts b)
     (hcl : g b = g a) (hin : forall t, a ≤ t -> t ≤ b -> U (g t))
     : has_path_integral f g g' a b 0.

   Theorem star_path_independent (g g' k k' : R -> C) (a b a2 b2 : R) (ts ts2 : list R)
     (hg : IsPiecewiseC1 g g' a ts b) (hk : IsPiecewiseC1 k k' a2 ts2 b2)
     (hgin : forall t, a ≤ t -> t ≤ b -> U (g t)) (hkin : forall t, a2 ≤ t -> t ≤ b2 -> U (k t))
     (e0 : g a = k a2) (e1 : g b = k b2) (I J : C)
     (hI : has_path_integral f g g' a b I) (hJ : has_path_integral f k k' a2 b2 J)
     : I = J.
   ```

   Write `prod (0 < rho) (...)` in `star_triangle`: inside `(...)%type` the sum
   `I1 + I2` is read as a sum of types.

**Already in Quince.**

- `Complex/CGoursatConvex.v`: `goursat_convex` (a triangle in a convex set
  closed under limits of sequences, `f` differentiable at each of its points).
- `Complex/CSegment.v`: `Csegment`, `has_segment_integral`, `Csegment_0`,
  `Csegment_1`, `Cdisc_convex`.
- `Complex/CSegmentSplit.v`: `segment_integral_exists`, `convex_segment_exists`,
  `segment_reverse` (both in a section over any convex `D` on which `f` is
  continuous; take `D := Ctube c z (d/2)`), `segment_bound`, `segment_const`,
  `has_segment_integral_unique`.
- `Complex/CTriangle.v`: `has_triangle_integral` (three segment integrals and
  their sum).
- `Complex/CDiscPrimitive.v`: `disc_integral`, `disc_integral_diff`,
  `disc_integral_derivable` (the model for lemmas 5 and 6).
- `Complex/CPathPrimitive.v`: `path_integral_primitive_closed`.
- `Complex/CDerivative.v`: `holomorphic_on`, `Cdisc`, `C_derivable_pt_lim`,
  `C_derivable_continuous`. `Complex/CLimit.v`: `C_continuous_at`.
- `Analysis/ComplexCauchy.v`: `C_cv`.
- `Analysis/RadialIntegral.v`: `IsStarShaped`, for `fvec n -> HProp`, and
  `Analysis/OpenVec.v`: `IsOpenVec`. They serve section 24's Poincaré lemma.
  This row does not use them; see Obstacles.

**Obstacles.**

- `ExcludedMiddle` enters in three places: the integral along a segment exists
  (`segment_integral_exists`, as in the disc proof); `goursat_convex`; and
  `LEM (merely (U z))`, which makes `star_integral` a total function. The disc
  proof decided `Cmod (z - c) < r` by `Rle_lt_dec` and needed no `LEM` there; a
  general `U` has no such test. `star_tube` uses none. No `Funext`, no choice.
- `merely (U z)`, not `U z`, is what `LEM` decides, since `U : C -> Type` need
  not be a proposition. `star_continuous` and `star_integral_spec` therefore take
  `merely (U z)`. The goal of a `C_derivable_pt_lim` or `C_continuous_at` is a
  truncation after `intros eps heps`, so `Trunc_rec` applies there. Strip one
  hypothesis at a time: `docs/process/pitfalls.md`, "Other tactics: truncations,
  destruct and induction".
- Compactness is not needed. A tube about any segment in any open set does need
  it; a scratch file proves that form from `Topology/CompactInterval.v`'s
  `compact_interval` (`Csegment_cover`, `segment_tube_test`, with
  `open_segment_ball` left `Admitted`), and no universe problem arose with a
  cover indexed by a type that mentions `U`. Use it only if a later row needs a
  segment that does not start at the centre.
- The Poincaré lemma of section 24 is another route: it would need `f` C¹, the
  split into real and imaginary parts, and `C` identified with `fvec 2`. It is
  heavier than the seven steps above.
- `C_star_shaped` and `Analysis/RadialIntegral.v`'s `IsStarShaped` are one notion
  in two shapes (`C -> Type` with `Csegment`; `fvec n -> HProp` with
  `radial_point`). Say so in the new file's header.
- `cfield_lra` discharges `m + 1 <> 0` and `2 <> 0` from hypotheses `0 < m + 1`
  and `0 < 2` in the context; `star_tube`'s proof in a scratch file shows the
  steps.

**Split.** One batch. Suggested files: `Complex/CStarTube.v` (lemmas 1 to 4) and
`Complex/CStarPrimitive.v` (lemmas 5 and 6); (a2)'s lemmas 3 and 4 can follow in
the second file.

**Tests.** `star_tube`, `goursat_tube`, `star_triangle`, `star_integral_spec`,
`star_integral_derivable`, `star_primitive` and `cauchy_star` are proved in
a scratch file from five leaves left `Admitted` (`Ctube_near`, `Ctube_convex`,
`Ctube_closed`, `Ctube_inside`, `primitive_of_segments`), so the
statements fit together.

**Checked against.** Tao, Notes 3 (the web page, read 2026-11-17); Beck,
edition 1.6, p. 66 (rendered pages). The Quince declarations named were
found by `git grep` at `2c4ebfcd`, and the statements typecheck there, with
their proofs `Admitted` unless the hint says a proof compiled, in a scratch
file outside the repository.

## Cauchy's theorem for a disc (b2)

Landed 2026-11-20 as one batch, in `Complex/CPathFormula` (lemmas 1 to 4) and
`Complex/CWindingArc` (lemmas 5 to 8). Where the files depart from this hint:
`C_convex` does not exist, so lemma 8 proves `C_star_shaped_half_right`, star-shaped
about each of its points, in place of `C_convex_half_right`; `Ccircle_period` serves
`winding_circle_notch_closed` (the notch path is closed), not the notch theorem;
helpers `slope_split`, `slope_split_0`, `two_pi_i_cancel`, `Ccircle_in_disc`,
`Ccircle_arc_C1` and `holomorphic_inv_sub` were added. The machine tests below were
not run.

**Statements.**

- Tao, Notes 3, Definition 40, (6): `W_γ(z₀) := (1/2πi) ∫_γ dz/(z − z₀)` for a
  closed curve `γ` and `z₀` off it. Theorem 41 (general Cauchy integral
  formula): for `U` simply connected, `γ` a closed curve in `U`, `f` holomorphic
  on `U` and `z₀ ∈ U` off `γ`,
  `(1/2πi) ∫_γ f(z)/(z − z₀) dz = W_γ(z₀) f(z₀)`. Exercise 42:
  `W_γ(z₀) f⁽ⁿ⁾(z₀) = (n!/2πi) ∫_γ f(z)/(z − z₀)^(n+1) dz`. Corollary 20, (4):
  `aₙ := (1/2πi) ∫ f(z)/(z − z₀)^(n+1) dz` round a circle about `z₀`.
- The book, Theorem IV.4 (p. 237): `[zⁿ] f(z) = (1/2iπ) ∫_λ f(z) dz/z^(n+1)`
  for `f` analytic in a region containing `0` and `λ` a simple loop around `0`
  in it, positively oriented. The proof of Theorem VI.3 uses it along the
  contour `γ = γ₁ + γ₂ + γ₃ + γ₄` (p. 390), which lies in the Δ-domain when
  `1 < r < R` and `φ < θ < π/2` (p. 391).
- FO, (2.8) (p. 221): `fₙ = (1/2πi) ∫ f(z) dz/z^(n+1)` along "any positively
  oriented contour in Δ that encloses the origin".

**Departures.**

- In place of "simply connected", the main theorem takes one hypothesis: every
  function holomorphic on `U` has integral `0` along the path. `cauchy_disc`
  gives it on a disc and (a3)'s `cauchy_star` on a star-shaped open set.
- `W` is the integral `∫_γ dz/(z − z₀)` itself, not divided by `2πi`, and the
  statement has `aₖ`, the coefficient on a small circle about `z₀` in the form
  `Ccircle_coef` produces, where Exercise 42 has `f⁽ᵏ⁾(z₀)/k!`. So no
  derivative of order `k` and no factorial appear.
- `z₀` is any point of `U` off the path with a disc about it in `U`, not only
  the centre of a star.
- "Winds once" is not defined. `W = 2πi` is proved for a path that follows a
  circle about `z₀` and leaves it only inside an open star-shaped set that
  misses `z₀` (worked out here).

**Route.**

1. `1/(z − z₀)^(k+2)` has integral `0` along a closed path off `z₀`: it has the
   primitive of `Cinv_npow_primitive` there.
2. Tao's Theorem 41. The slope `f₁ := C_slope f z₀ (f' z₀)` is holomorphic on
   `U` (`C_slope_holomorphic`; this replaces Tao's Corollary 24), so its
   integral is `0`. Off `z₀`, `f(z)/(z − z₀) = f₁(z) + f(z₀)/(z − z₀)`, so the
   integral is `W f(z₀)`.
3. One step. Off `z₀`,
   `f(z)/(z − z₀)^(k+2) = f₁(z)/(z − z₀)^(k+1) + f(z₀)/(z − z₀)^(k+2)`
   (`C_slope_mult`), and the last term has integral `0` by step 1. The two
   integrands agree only on the path, so pass through
   `C_has_integral_agree_open`.
4. Induction on `k`, for all `f` at once. `k = 0`: step 2, and `a₀ = f(z₀)` by
   `cauchy_integral_formula_center`, `C_has_integral_unique` and
   `two_pi_i_neq_0`. `k + 1`: the circle integral of `f₁(z)/(z − z₀)^(k+1)`
   exists (`path_integral_exists`); by step 3 on the circle it equals the given
   `2πi aₖ₊₁`; the induction hypothesis for `f₁` gives `W aₖ₊₁` along the path;
   step 3 along the path finishes. This is Exercise 42's first hint, a partial
   Taylor expansion, taken one term at a time.
5. Instances: a disc (`cauchy_disc`, exceptional point `g a`, where `f` is
   continuous) and a star-shaped open set (`cauchy_star`).
6. The winding integral along an arc of the circle from angle `u` to `v` is
   `i (v − u)`: the integrand is the constant `i` (`Ccircle_integrand`).
7. Arc replacement. In an open star-shaped `V` missing `c`, `1/(z − c)` is
   holomorphic, so by (a3)'s `star_path_independent` a path in `V` from
   `Ccircle c r u` to `Ccircle c r v` has the same integral as the arc, if the
   arc is in `V`.
8. A path that is the circle on `[θ, 2π − θ]` and then runs in `V` to the
   circle's point at `2π + θ` has `W = i(2π − 2θ) + i · 2θ = 2πi`
   (`path_integral_concat`).

**Lemmas in build order.**

1. `∫_γ dz/(z − z₀)^(k+2) = 0` for a closed piecewise C¹ path off `z₀`.

   ```coq
   Lemma closed_path_inv_npow `{ExcludedMiddle} (g g' : R -> C) (a b : R) (ts : list R)
     (hg : IsPiecewiseC1 g g' a ts b) (hcl : g b = g a) (z0 : C)
     (hoff : forall t, a ≤ t -> t ≤ b -> g t <> z0) (k : nat)
     : has_path_integral (fun z => / npow (z - z0) (S (S k))) g g' a b 0.
   ```

2. If `∫_γ f₁(z)/(z − z₀)^(k+1) dz = I` for the slope `f₁` of `f` at `z₀`, then
   `∫_γ f(z)/(z − z₀)^(k+2) dz = I`.

   ```coq
   Lemma slope_coefficient_step `{ExcludedMiddle} (g g' : R -> C) (a b : R) (ts : list R)
     (hg : IsPiecewiseC1 g g' a ts b) (hcl : g b = g a) (z0 : C)
     (hoff : forall t, a ≤ t -> t ≤ b -> g t <> z0) (f : C -> C) (m : C) (k : nat) (I : C)
     (hI : has_path_integral (fun z => C_slope f z0 m z / npow (z - z0) (S k)) g g' a b I)
     : has_path_integral (fun z => f z / npow (z - z0) (S (S k))) g g' a b I.
   ```

3. In a section with a closed path in `U`, the hypothesis `cauchy`, a point `z0`
   off the path with a disc about it in `U`, and `W`:
   `∫_γ f(z)/(z − z₀) dz = W f(z₀)`, and `∫_γ f(z)/(z − z₀)^(k+1) dz = W aₖ`.

   ```coq
   Section Winding.
     Context (U : C -> Type) (g g' : R -> C) (a b : R) (ts : list R)
       (hg : IsPiecewiseC1 g g' a ts b) (hcl : g b = g a)
       (hin : forall t, a ≤ t -> t ≤ b -> U (g t))
       (cauchy : forall h h' : C -> C, holomorphic_on U h h' -> has_path_integral h g g' a b 0).

     Context (z0 : C) (rho : R) (prho : 0 < rho) (hb : forall w, Cdisc z0 rho w -> U w)
       (hoff : forall t, a ≤ t -> t ≤ b -> g t <> z0)
       (W : C) (hW : has_path_integral (fun z => / (z - z0)) g g' a b W).

     Theorem cauchy_formula_winding (f f' : C -> C) (hf : holomorphic_on U f f')
       : has_path_integral (fun z => f z / (z - z0)) g g' a b (W * f z0).

     Theorem coefficient_winding (k : nat)
       : forall (f f' : C -> C) (hf : holomorphic_on U f f') (r : R) (hr : 0 < r) (hrr : r < rho)
           (ak : C)
           (hak : has_path_integral (fun z => f z / npow (z - z0) (S k)) (Ccircle z0 r)
                    (Ccircle' r) 0 (2 * pi) (C_of_R (2 * pi) * Ci * ak)),
         has_path_integral (fun z => f z / npow (z - z0) (S k)) g g' a b (W * ak).
   End Winding.
   ```

4. The two instances.

   ```coq
   Corollary coefficient_winding_disc `{ExcludedMiddle} (c : C) (R0 : R) (f f' : C -> C)
     (hf : holomorphic_on (Cdisc c R0) f f')
     (g g' : R -> C) (a b : R) (ts : list R) (hg : IsPiecewiseC1 g g' a ts b) (hcl : g b = g a)
     (hin : forall t, a ≤ t -> t ≤ b -> Cdisc c R0 (g t))
     (z0 : C) (rho : R) (prho : 0 < rho) (hb : forall w, Cdisc z0 rho w -> Cdisc c R0 w)
     (hoff : forall t, a ≤ t -> t ≤ b -> g t <> z0)
     (W : C) (hW : has_path_integral (fun z => / (z - z0)) g g' a b W)
     (k : nat) (r : R) (hr : 0 < r) (hrr : r < rho) (ak : C)
     (hak : has_path_integral (fun z => f z / npow (z - z0) (S k)) (Ccircle z0 r)
              (Ccircle' r) 0 (2 * pi) (C_of_R (2 * pi) * Ci * ak))
     : has_path_integral (fun z => f z / npow (z - z0) (S k)) g g' a b (W * ak).

   Corollary coefficient_winding_star `{ExcludedMiddle} (U : C -> Type) (c : C)
     (hopen : C_open U) (hstar : C_star_shaped U c) (f f' : C -> C) (hf : holomorphic_on U f f')
     (g g' : R -> C) (a b : R) (ts : list R) (hg : IsPiecewiseC1 g g' a ts b) (hcl : g b = g a)
     (hin : forall t, a ≤ t -> t ≤ b -> U (g t))
     (z0 : C) (rho : R) (prho : 0 < rho) (hb : forall w, Cdisc z0 rho w -> U w)
     (hoff : forall t, a ≤ t -> t ≤ b -> g t <> z0)
     (W : C) (hW : has_path_integral (fun z => / (z - z0)) g g' a b W)
     (k : nat) (r : R) (hr : 0 < r) (hrr : r < rho) (ak : C)
     (hak : has_path_integral (fun z => f z / npow (z - z0) (S k)) (Ccircle z0 r)
              (Ccircle' r) 0 (2 * pi) (C_of_R (2 * pi) * Ci * ak))
     : has_path_integral (fun z => f z / npow (z - z0) (S k)) g g' a b (W * ak).
   ```

5. The circle has period `2π`; an arc of it is a C¹ path; the winding integral
   along the arc from `u` to `v` is `i (v − u)`.

   ```coq
   Lemma Ccircle_period (c : C) (r t : R) : Ccircle c r (t + 2 * pi) = Ccircle c r t.

   Lemma Ccircle_arc_piecewise `{ExcludedMiddle} (c : C) (r u v : R) (huv : u ≤ v)
     : IsPiecewiseC1 (Ccircle c r) (Ccircle' r) u nil v.

   Lemma Ccircle_arc_integral_inv `{ExcludedMiddle} (c : C) (r u v : R) (hr : 0 < r) (huv : u ≤ v)
     : has_path_integral (fun z => / (z - c)) (Ccircle c r) (Ccircle' r) u v (C_of_R (v - u) * Ci).
   ```

6. A path in an open star-shaped set `V` missing `c`, from the circle's point at
   `u` to its point at `v`, with the arc between them in `V`, has winding
   integral `i (v − u)`.

   ```coq
   Lemma winding_arc_replace `{ExcludedMiddle} (V : C -> Type) (p : C) (hopen : C_open V)
     (hstar : C_star_shaped V p) (c : C) (hc : V c -> Empty) (r u v : R) (hr : 0 < r)
     (huv : u ≤ v) (harc : forall t, u ≤ t -> t ≤ v -> V (Ccircle c r t))
     (g g' : R -> C) (a b : R) (ts : list R) (hg : IsPiecewiseC1 g g' a ts b)
     (hin : forall t, a ≤ t -> t ≤ b -> V (g t))
     (ea : g a = Ccircle c r u) (eb : g b = Ccircle c r v)
     : has_path_integral (fun z => / (z - c)) g g' a b (C_of_R (v - u) * Ci).
   ```

7. A path that is the circle on `[θ, 2π − θ]` and then runs inside `V` to the
   circle's point at `2π + θ` has winding integral `2πi`.

   ```coq
   Theorem winding_circle_notch `{ExcludedMiddle} (V : C -> Type) (p : C) (hopen : C_open V)
     (hstar : C_star_shaped V p) (c : C) (hc : V c -> Empty) (r th T : R) (hr : 0 < r)
     (h0 : 0 ≤ th) (hpi : th ≤ pi)
     (harc : forall t, 2 * pi - th ≤ t -> t ≤ 2 * pi + th -> V (Ccircle c r t))
     (g g' : R -> C) (ts : list R)
     (eg : forall t, th ≤ t -> t ≤ 2 * pi - th -> g t = Ccircle c r t)
     (eg' : forall t, th < t -> t < 2 * pi - th -> g' t = Ccircle' r t)
     (hg : IsPiecewiseC1 g g' (2 * pi - th) ts T)
     (hin : forall t, 2 * pi - th ≤ t -> t ≤ T -> V (g t))
     (eT : g T = Ccircle c r (2 * pi + th))
     : has_path_integral (fun z => / (z - c)) g g' th T (C_of_R (2 * pi) * Ci).
   ```

8. A set to use for `V`: the half-plane to the right of `x0`, which is convex
   and open and, for `0 ≤ x0`, misses `0`.

   ```coq
   Definition Chalf_right (x0 : R) (z : C) : Type := x0 < Re z.

   Lemma C_convex_half_right (x0 : R) : C_convex (Chalf_right x0).

   Lemma C_open_half_right (x0 : R) : C_open (Chalf_right x0).
   ```

**Already in Quince.**

- `Complex/CLaurent.v`: `C_slope_holomorphic` (the slope of a function
  holomorphic on any `U` holding a disc about the point is holomorphic on `U`).
- `Complex/CDerivative.v`: `C_slope`, `C_slope_mult`.
- `Complex/CPrincipalPart.v`: `Cinv_npow_primitive`, `C_derivable_inv_npow_sub`,
  and `Cinv_npow_closed`, which is lemma 1 on a circle.
- `Complex/CCoefficient.v`: `Ccircle_coef` (the coefficient `a` exists, in the
  form `C_of_R (2 * pi) * Ci * a`), `two_pi_i_neq_0`, `Cinv_npow_sub_continuous`.
- `Complex/CIntegralFormula.v`: `cauchy_integral_formula_center`.
- `Complex/CDiscPrimitive.v`: `cauchy_disc`; it takes any closed
  `IsPiecewiseC1` path in the disc.
- `Complex/CPathIntegral.v`: `path_integral_linear`, `path_integral_concat`,
  `path_integral_exists`. `Complex/CIntegral.v`: `C_has_integral_agree_open`,
  `C_has_integral_ext`, `C_has_integral_const`, `C_has_integral_unique`.
- `Complex/CPathPrimitive.v`: `path_integral_primitive_closed`.
- `Complex/CCircle.v`: `Ccircle`, `Ccircle'`, `Ccircle_integrand`,
  `Ccircle_deriv`, `Ccircle_closed`, `Ccircle_integral_inv` (lemma 5's integral
  at `u = 0`, `v = 2π`), `Cinv_sub_continuous`; `Ccircle_C1` and
  `Ccircle_piecewise` are stated on `[0, 2π]` only, so lemma 5 restates them on
  `[u, v]`. `Complex/CPath.v`: `IsC1On_piece`, `IsPiecewiseC1_le`.
- `Complex/CWinding.v`: `winding_circle` (the winding integral of a circle about
  a point off its centre); it does not cover a path that leaves the circle.
- `Fourier/TrigIntegrals.v`: `sin_cos_two_pi`. `Complex/` may not import
  `Fourier/`, so prove `Ccircle_period` from `Ccircle_closed`'s steps.

**Obstacles.**

- `ExcludedMiddle` enters through existence of path integrals and the
  fundamental theorem along paths, as in rows (a) to (c), and through (a3). No
  `Funext`, no choice.
- State `coefficient_winding` with `forall f` after `k`, as above: the induction
  hypothesis is used for the slope `f₁`, not for `f`.
- `npow (z - z0) 1` is not syntactically `z - z0`; rewrite before using
  `cauchy_formula_winding` in the case `k = 0`. See `docs/process/pitfalls.md`,
  "Other tactics: cbn, rewrite, change and apply".
- `C_slope` decides `w = w0` by `C_decpaths`. On the path the second branch
  holds by `hoff`; at other parameters nothing is known, which is why step 3
  goes through `C_has_integral_agree_open` and `IsPiecewiseC1_le`.
- `winding_circle_notch` takes `eg'` on the open interval only, so the path's
  derivative may jump at the two junctions.
- Overlap with "Cauchy's theorem for a disc (c2)": `coefficient_winding_disc` is
  that row's clause on a closed path about the centre, with `W = 2πi` as a
  hypothesis where (c2) says "positively oriented simple closed path". Whoever
  lands either row should reword the other.

**Split.** Two batches. First, lemmas 1 to 3 and `coefficient_winding_disc`,
ready now; suggested file `Complex/CPathFormula.v`. Second, after (a3):
`coefficient_winding_star` and lemmas 5 to 8; suggested file
`Complex/CWindingArc.v`.

**Tests.**

- By hand: `coefficient_winding` for `f = zᵐ`, `z₀ = 0` and a circle as the
  path gives `W aₖ = 2πi [k = m]` on both sides; `Ccircle_arc_integral_inv` at
  `u = 0`, `v = 2π` is `Ccircle_integral_inv`.
- By machine (a script with mpmath at 30 digits, kept outside the
  repository), on the book's contour for `(r, θ, n)` = `(2, 1, 5)`,
  `(1.2, 1.3, 2)`, `(3, 0.4, 10)`: `∫ dz/z = 2πi`; `∫ f(z)/z^(k+1) dz = 2πi aₖ`
  for `f = (1 − z)^(−1/2)` and `f = exp`, `k = 0, 1, 4`; the notch and the inner
  arc have `Re z ≥ 1 − 1/n > 0`.

**Checked against.** Tao, Notes 3 (the web page, read 2026-11-17); Flajolet
and Sedgewick, pp. 237, 390–391 (rendered pages), p. 234 (page text);
Flajolet and Odlyzko, p. 221 (rendered pages); Beck, edition 1.6, p. 68
(page text). The Quince declarations named were found by `git grep` at
`2c4ebfcd`, and the statements typecheck there, with their proofs `Admitted`
unless the hint says a proof compiled, in a scratch file outside the
repository.

## Cauchy's theorem for a disc (c2)

Ready. The row's parts on circles and on the disc need only present
declarations and two lemmas of Holomorphic functions (b2), which are short
enough to build here if (b2) has not landed. The part "along any
positively oriented simple closed path about the centre" is stated with
the path's integral of `1 / (z − c)` as a hypothesis (see "Obstacles").

Cauchy's theorem for a disc (b2) has landed (2026-11-20): `Complex/CPathFormula`'s
`closed_path_inv_npow` is L6 below, and `coefficient_winding_disc` is L7 for one `k`
with the coefficient of a small circle about the point; use them in place of L6 and L7.

**Statements.**

- Beck, Theorem 8.1.8, p. 123: if `f` is holomorphic in `D[z₀, R]`, then
  `f` is represented by a power series centred at `z₀` with radius of
  convergence `≥ R`: `f(z) = Σ_{k≥0} c_k (z − z₀)ᵏ` with
  `c_k = (1/2πi) ∫_γ f(w)/(w − z₀)ᵏ⁺¹ dw`, where `γ` is any positively
  oriented, simple, closed, piecewise smooth path in `D[z₀, R]` for which
  `z₀` is inside `γ`.
- Beck, Corollary 8.1.13, p. 124: if `f` is holomorphic in `D[w, R]` and
  `|f(z)| ≤ M` for all `z` in `D[w, R]`, then
  `|f⁽ᵏ⁾(w)| ≤ k! M / Rᵏ`.
- Beck, Corollary 8.1.5, p. 122, used for the second: if
  `f(z) = Σ c_k (z − z₀)ᵏ` has a positive radius of convergence, then
  `c_k = f⁽ᵏ⁾(z₀) / k!`. No map row names it.
- Beck, Corollary 8.1.12, p. 124, is how Beck gets 8.1.13:
  `f⁽ᵏ⁾(w) = (k!/2πi) ∫_γ f(z)/(z − w)ᵏ⁺¹ dz`. F3 with F4 gives it on a
  disc.
- Beck, p. 73, with Definition 4.4.4: the inside of a simple closed path
  comes from the Jordan curve theorem, which the book assumes, and the
  homotopy from `γ` to a circle from the annulus theorem, which it also
  assumes.

The forms to prove, for `f` with derivative `f'` on the disc of radius
`R₀` about `c`:

- F1. The coefficient integral `∫ f(z)/(z − c)ᵏ⁺¹ dz` is the same around
  every circle about `c` of radius in `(0, R₀)`.
- F2. For `R₀ > 0`, one sequence `a` has `2πi a_k` as the coefficient
  integral on every such circle, the series `Σ a_k (z − c)ᵏ` sums to
  `f z` at every point of the disc, and the terms `|a_k| rᵏ` are bounded
  at every `r < R₀` (Beck's "radius of convergence ≥ R").
- F3. For a closed piecewise C¹ path in the disc that misses `c`, whose
  integral of `1 / (z − c)` is `W`: if `Σ a_k (z − c)ᵏ` sums to `f` on the
  disc, the integral of `f(z)/(z − c)ᵏ⁺¹` along the path is `W a_k`. With
  `W = 2πi`: coefficients taken along such a path give a series that sums
  to `f` on the disc.
- F4. Beck's Corollary 8.1.5: for a tower `F 0 = f`, `F (j+1) = (F j)'`
  on the disc, `F k c = k! a_k`.
- F5. If `|f| ≤ M` on the open disc then `|a_k| ≤ M / R₀ᵏ`.
- F6. Beck's Corollary 8.1.13: `|F k w| ≤ k! M / R₀ᵏ` for a tower on the
  disc about `w`.

Departures. In F3 Beck's conditions that the path is positively
oriented and simple with `z₀` inside it are replaced by the hypothesis
that the integral of `1 / (z − c)` along the path is `2πi`. For Beck's
paths that is his Theorem 4.4.5 (p. 74), Cauchy's integral formula, at
`f = 1`.
F3 allows any value `W`, so it also covers paths that wind several times.
Higher derivatives are a tower of functions `F : nat -> C -> C`, as
`Analysis/TaylorPoly` does on the reals; `k!` is `TaylorPoly`'s `Rfact k`.
F5 and F6 are in the form the proof gives, which is Beck's bound.

**Route.**

1. F1: `f(w)/(w − c)ᵏ⁺¹` is holomorphic on the annulus `0 < |w − c| < R₀`
   (`Cannulus_div_npow`), and `Ccircle_integral_radius` moves the integral
   between two circles of it. This is the row's "Laurent series (a)'s
   radius independence".
2. F2: take `a_k` from `Ccircle_coef` on the circle of radius `R₀/2`. By
   F1 it is the coefficient on every circle. For `z` in the disc take
   `r = (|z − c| + R₀)/2`, Beck's choice, and apply
   `holomorphic_analytic` at `r`. The bound at `r` is
   `analytic_coef_bounded`.
3. Series lemmas, with no integral. (b2)'s L1 and L2: a series that sums
   on the disc has bounded terms at every smaller radius and is
   holomorphic there. L5: removing the first coefficient,
   `f z = a₀ + (z − c) f₁ z` with `f₁` the sum of the shifted series
   (`Csum_ps_shift`, `C_ps_shift_bounded`, `C_abel`, `C_disc_values`,
   `C_cv_scal`, `C_cv_plus`, `C_cv_S`).
4. L6: `1 / (z − c)ʲ⁺²` has the primitive of `Cinv_npow_primitive` off
   `c`, so its integral round a closed path that misses `c` is `0`
   (`path_integral_primitive_closed`). `CPrincipalPart`'s
   `Cinv_npow_closed` is this for circles.
5. F3 (L7), by induction on `k` for all `a` and `f`. On the path
   `f(z)/(z − c)ᵏ⁺¹` is `a₀/(z − c)ᵏ⁺¹ + f₁(z)/(z − c)ᵏ`. For `k = 0`
   the first integral is `a₀ W`, and the second is `∫ f₁ = 0` by
   `cauchy_disc`, since `f₁` is holomorphic on the disc (step 3). For
   `k + 1` the first is `0` by L6 and the second is `W a_{k+1}` by the
   induction hypothesis for the shifted series. Add them with
   `path_integral_linear`; the integrands agree on the path only, so use
   `C_has_integral_agree_open`. L8: with F2, `two_pi_i_neq_0` and
   uniqueness of the integral.
6. F4 (L10), by induction on `k` for all `a` and `F`. `F 0 c = a₀` by
   `C_ps_center`. `F 1` sums the derived series (L9: the derivative of
   (b2)'s L2, by `C_derivable_pt_lim_unique`), so the induction
   hypothesis for `C_ps_deriv_coef a` and `j ↦ F (j + 1)` gives
   `F (k+1) c = k! (k + 1) a_{k+1}`; `Rfact_S`.
7. F5 (L12): on the circle of radius `r < R₀` the coefficient integrals
   are `2πi a_k` (F2 and `C_ps_unique`), and `cauchy_estimate` gives
   `|a_k| rᵏ ≤ M`. L11 passes to `r = R₀`. F6: F4 with F5.

**Lemmas in build order.** All with `` `{ExcludedMiddle} `` on each lemma that uses it,
as in the files they rest on. All are `Admitted` in a scratch file.

L1. F1. L2. F2.

```coq
Theorem Ccircle_coef_radius (f f' : C -> C) (c : C) (R0 r1 r2 : R)
  (h1 : 0 < r1) (h1' : r1 < R0) (h2 : 0 < r2) (h2' : r2 < R0)
  (hf : holomorphic_on (Cdisc c R0) f f') (k : nat) (a : C)
  (ha : has_path_integral (fun z => f z / npow (z - c) (S k)) (Ccircle c r1) (Ccircle' r1)
          0 (2 * pi) (C_of_R (2 * pi) * Ci * a))
  : has_path_integral (fun z => f z / npow (z - c) (S k)) (Ccircle c r2) (Ccircle' r2)
      0 (2 * pi) (C_of_R (2 * pi) * Ci * a).

Theorem disc_expansion (f f' : C -> C) (c : C) (R0 : R) (hR : 0 < R0)
  (hf : holomorphic_on (Cdisc c R0) f f')
  : {a : nat -> C
     & ((forall r, 0 < r -> r < R0 -> forall k,
           has_path_integral (fun z => f z / npow (z - c) (S k)) (Ccircle c r) (Ccircle' r)
             0 (2 * pi) (C_of_R (2 * pi) * Ci * a k))
        * (forall z, Cmod (z - c) < R0 -> C_infinite_sum (C_ps_term a (z - c)) (f z))
        * (forall r, 0 < r -> r < R0 -> ps_bounded (fun k => Cmod (a k)) r))%type}.
```

L3, L4. Holomorphic functions (b2)'s L1 and L2, `C_ps_disc_bounded` and
`C_ps_disc_holomorphic`; statements there. L5. The shifted series.
L6. Negative powers round a closed path.

```coq
Lemma C_ps_disc_shift (a : nat -> C) (c : C) (R0 : R) (f : C -> C)
  (ha : forall z, Cmod (z - c) < R0 -> C_infinite_sum (C_ps_term a (z - c)) (f z))
  : {f1 : C -> C
     & ((forall z, Cmod (z - c) < R0
         -> C_infinite_sum (C_ps_term (fun j => a (S j)) (z - c)) (f1 z))
        * (forall z, Cmod (z - c) < R0 -> (f z = a 0%nat + (z - c) * f1 z)%hierarchy))%type}.

Lemma Cinv_npow_path_closed (c : C) (j : nat) (g g' : R -> C) (u v : R) (ts : list R)
  (hg : IsPiecewiseC1 g g' u ts v) (hcl : g v = g u)
  (hoff : forall t, u ≤ t -> t ≤ v -> g t <> c)
  : has_path_integral (fun z => / npow (z - c) (S (S j))) g g' u v 0.
```

L7, L8. F3.

```coq
Theorem C_ps_coef_path (c : C) (R0 : R) (g g' : R -> C) (u v : R) (ts : list R)
  (hg : IsPiecewiseC1 g g' u ts v) (hcl : g v = g u)
  (hin : forall t, u ≤ t -> t ≤ v -> Cdisc c R0 (g t))
  (hoff : forall t, u ≤ t -> t ≤ v -> g t <> c)
  (W : C) (hW : has_path_integral (fun z => / (z - c)) g g' u v W) (k : nat)
  : forall (a : nat -> C) (f : C -> C),
    (forall z, Cmod (z - c) < R0 -> C_infinite_sum (C_ps_term a (z - c)) (f z))
    -> has_path_integral (fun z => f z / npow (z - c) (S k)) g g' u v (W * a k).

Corollary holomorphic_coef_path (f f' : C -> C) (c : C) (R0 : R) (hR : 0 < R0)
  (hf : holomorphic_on (Cdisc c R0) f f')
  (g g' : R -> C) (u v : R) (ts : list R)
  (hg : IsPiecewiseC1 g g' u ts v) (hcl : g v = g u)
  (hin : forall t, u ≤ t -> t ≤ v -> Cdisc c R0 (g t))
  (hoff : forall t, u ≤ t -> t ≤ v -> g t <> c)
  (hW : has_path_integral (fun z => / (z - c)) g g' u v (C_of_R (2 * pi) * Ci))
  (a : nat -> C)
  (ha : forall k, has_path_integral (fun z => f z / npow (z - c) (S k)) g g' u v
                    (C_of_R (2 * pi) * Ci * a k))
  (z : C) (hz : Cmod (z - c) < R0)
  : C_infinite_sum (C_ps_term a (z - c)) (f z).
```

L9, L10. F4.

```coq
Lemma C_ps_sum_deriv (a : nat -> C) (c : C) (R0 : R) (f f' : C -> C)
  (ha : forall z, Cmod (z - c) < R0 -> C_infinite_sum (C_ps_term a (z - c)) (f z))
  (hf : holomorphic_on (Cdisc c R0) f f')
  (z : C) (hz : Cmod (z - c) < R0)
  : C_infinite_sum (C_ps_term (C_ps_deriv_coef a) (z - c)) (f' z).

Theorem C_ps_taylor_coef (c : C) (R0 : R) (hR : 0 < R0) (k : nat)
  : forall (a : nat -> C) (F : nat -> C -> C),
    (forall j, holomorphic_on (Cdisc c R0) (F j) (F (S j)))
    -> (forall z, Cmod (z - c) < R0 -> C_infinite_sum (C_ps_term a (z - c)) (F 0%nat z))
    -> F k c = C_of_R (Rfact k) * a k.
```

L11 to L13. F5 and F6.

```coq
Lemma pow_bound_open (A M R0 : R) (k : nat) (A0 : 0 ≤ A) (hR : 0 < R0)
  (h : forall r, 0 < r -> r < R0 -> A * pow r k ≤ M)
  : A * pow R0 k ≤ M.

Theorem C_ps_coef_estimate (a : nat -> C) (c : C) (R0 M : R) (hR : 0 < R0) (f : C -> C)
  (ha : forall z, Cmod (z - c) < R0 -> C_infinite_sum (C_ps_term a (z - c)) (f z))
  (hM : forall z, Cdisc c R0 z -> Cmod (f z) ≤ M) (k : nat)
  : Cmod (a k) ≤ M / pow R0 k.

Theorem cauchy_estimate_deriv (F : nat -> C -> C) (w : C) (R0 M : R) (hR : 0 < R0)
  (hF : forall j, holomorphic_on (Cdisc w R0) (F j) (F (S j)))
  (hM : forall z, Cdisc w R0 z -> Cmod (F 0%nat z) ≤ M) (k : nat)
  : Cmod (F k w) ≤ Rfact k * M / pow R0 k.
```

This example, which compiled, pins the factorial:

```coq
Example Rfact_2 : Rfact 2 = INR 2 := idpath.
```

Tested by hand. F6 at `f z = z²` on `D[0, R]`, `M = R²`, `k = 2`:
`|f''(0)| = 2 = 2! R² / R²`, so the bound is attained. F3 at `f = 1`,
`a = (1, 0, 0, …)`, `k = 0`: the integral of `1 / (z − c)` is `W · 1`;
at `k = 1` it is the integral of `1 / (z − c)²`, which is `0 = W · 0`.
F4 at `f z = z²`, `c = 0`: `F 2 0 = 2 = 2! a₂`.

**Already in Quince.**

- `Complex/CCoefficient.v`: `Ccircle_coef` (the coefficient integral
  exists for `f` continuous on the circle), `cauchy_estimate`
  (`|a| ≤ M / rᵏ` with `|f| ≤ M` on the circle), `two_pi_i_neq_0`,
  `Cinv_npow_sub_continuous`.
- `Complex/CAnalytic.v`: `holomorphic_analytic` (the series with the
  coefficients of one circle of radius `r < R₀` sums to `f` inside that
  circle). `Complex/CAnalyticDeriv.v`: `analytic_coef_bounded`,
  `C_disc_values`, `C_ps_deriv_sum`.
- `Complex/CCircleRadius.v`: `Ccircle_integral_radius`.
  `Complex/CAnnulus.v`: `Cannulus`. `Complex/CLaurent.v`:
  `Cannulus_div_npow`.
- `Complex/CDiscPrimitive.v`: `cauchy_disc`. `Complex/CPathPrimitive.v`:
  `path_integral_primitive_closed`. `Complex/CPathIntegral.v`:
  `path_integral_linear`. `Complex/CIntegral.v`:
  `C_has_integral_agree_open`, `C_has_integral_unique`.
  `Complex/CPath.v`: `IsPiecewiseC1_le`.
- `Complex/CPrincipalPart.v`: `Cinv_npow_primitive`, `Cinv_npow_closed`.
- `Complex/CPsIdentity.v`: `C_ps_center`, `C_ps_unique`, `Csum_ps_shift`,
  `C_ps_shift_bounded`. `Complex/CPowerDerivative.v`: `C_ps_derivable`,
  `C_ps_deriv_coef`. `Complex/CDerivative.v`:
  `C_derivable_pt_lim_unique`. `Complex/CSeriesAlgebra.v`: `C_cv_plus`,
  `C_cv_scal`, `C_cv_S`. `Analysis/ComplexPowerSeries.v`: `C_abel`,
  `C_ps_cv_bounded`.
- `Complex/CLiouville.v`: `entire_expansion` has F2's shape for an entire
  function, at `c = 0` and one radius `r`; `entire_coef_bound` is the
  bound `|a_{k+1}| r ≤ M` that Liouville's theorem uses. Both stay.
- `Analysis/TaylorPoly.v`: `Rfact`, `Rfact_S`, and the real tower
  `derivs_upto` as the model for `F`.

Quince lacks L1 to L13, and has no higher complex derivatives beyond
`holomorphic_deriv_holomorphic`'s one step.

**Obstacles.**

- A simple closed path, its inside and its orientation are not defined
  in Quince, and Beck takes them from two theorems of topology that the
  book assumes (p. 73). The row "Laurent series (b2)" names homotopy of
  paths as missing. F3 avoids all of it: its route is Cauchy's theorem
  on the disc for the shifted series, not a homotopy. A consumer must
  supply the integral of `1 / (z − c)` along its path; for a circle about
  any point with `c` inside it is `winding_circle`.
- `ExcludedMiddle`: through `cauchy_disc`, `holomorphic_analytic` and
  `Ccircle_integral_radius`. Step 3's series lemmas need none.
- L11 passes to the limit `r → R₀`. `Analysis/GammaNat.v` has
  `continuity_pt_pow`, the continuity of `y ↦ yᵏ`; decide `A R₀ᵏ ≤ M` by
  `Rle_lt_dec` and contradict a strict excess at some `r` close to `R₀`.
- `(... * ...)%type` reads `+` inside it as a sum of types; L5's
  equation is wrapped in `%hierarchy`, as `CLaurent.laurent`'s is
  (`pitfalls.md`, Notations, "Scopes and numerals").

**Split.**

- (c2a): the coefficients on every circle and one series on the disc;
  the estimate for coefficients. L1, L2, L3, L11, L12. Locators: Beck,
  Theorem 8.1.8 (p. 123), Corollary 8.1.13 (p. 124).
- (c2b): Taylor's coefficients and Cauchy's estimate for derivatives.
  L4, L9, L10, L13. Locators: Beck, Corollary 8.1.5 (p. 122), Corollary
  8.1.13 (p. 124). Needs (c2a).
- (c2c): the coefficients along a closed path. L5 to L8. Locators: Beck,
  Theorem 8.1.8 (p. 123), Definition 4.4.4 (p. 73), Corollary 8.1.12
  (p. 124). Needs (c2a) and L3, L4.

L3 and L4 are Holomorphic functions (b2)'s; whichever row lands first
states them, and the other imports them.

**Faults in the source.** None found. The last step of Beck's proof of
Theorem 8.1.8 (p. 123) moves the integral from the circle to `γ` by his
Theorem 4.3.4 (p. 68), which needs the homotopy the book assumes on
p. 73; that is an assumption the book states, not an error.

**Checked against.** Beck, edition 1.6, pp. 122–124 (rendered pages), pp.
68, 73–74 (page text). The Quince declarations named were found by `git
grep` at `2c4ebfcd`, and the statements typecheck there, with their proofs
`Admitted` unless the hint says a proof compiled, in a scratch file outside
the repository.

## Liouville (b): the identity theorem and the maximum modulus principle on a disc; the mean value (split 2026-11-06)

Liouville (a) landed as `Complex/CPsIdentity` and `CLiouville`: `C_ps_identity`,
`C_ps_unique`, `C_radial_seq`, `liouville`. It departs from this hint's step 2: no
case split and no `g_k`. The first coefficient is zero by continuity of the sum at the
centre, and the series is then divided by `z - c` once (`C_ps_shift_sum`), so
`C_ps_identity` decides nothing itself; on the cuts it takes
`ExcludedMiddle` through the lemmas it uses.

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
(* `{ExcludedMiddle} on each declaration that uses it *)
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

## Liouville (b2)

Each hint from here to "Laurent series (c3)" numbers its own forms (F1, F2, ...), route steps and lemmas (L1, L2, ...); "(b2) L5" names lemma L5 of the hint for the row (b2) of the same family. `C_open` is the same definition, under the same name, as in the hint for "Cauchy's theorem for a disc (a3)"; whichever row lands first declares it, and the other imports it.

Liouville (b) landed as `Complex/CIdentityDisc` and `CMaxModulus`. It has the
identity theorem on a disc (`identity_disc`), the maximum modulus principle
for a maximum at the centre of a disc, over the whole disc
(`max_modulus_disc`), and the mean value of `f` (`mean_value_circle`). This
row is what Beck's statements have beyond those: regions, a weak relative
maximum at any point, Beck's hypothesis of distinct points, the variant for
two functions, and the mean values of the real and imaginary parts.

**Statements.** Beck et al., edition 1.6.

- F1. Theorem 8.2.2 (p. 126): for a region `G`, `f : G → C` holomorphic and
  `f(aₙ) = 0` at a sequence of distinct numbers that converges in `G`, `f` is
  the zero function on `G`. A region is a connected open set (Definition
  1.4.8, p. 13). The proof is on pp. 126–127 and leaves the openness of its
  two sets to Exercise 8.4.11 (pp. 133–134).
- F2. Corollary 8.2.3 (p. 126): `f` and `g` holomorphic in a region `G` with
  `f(aₖ) = g(aₖ)` at a sequence converging to `w ∈ G` with `aₖ ≠ w` for all
  `k` are equal on `G`.
- F3. Theorem 8.2.4 (p. 127): for `f` holomorphic and nonconstant in a region
  `G`, `|f|` does not attain a weak relative maximum in `G`. A weak relative
  maximum of `u : G → R` is a `w` with a disc `D[w, r] ⊆ G` on which
  `u(z) ≤ u(w)` (p. 127, and p. 97). The proof is on pp. 127–128.
- F4. Corollary 4.4.2 (pp. 71–72), its second and third equations: for
  `f = u + iv` holomorphic in an open set containing the closed disc
  `D̄[w, R]`, `u(w) = (1/2π) ∫₀^{2π} u(w + R e^{it}) dt`, and the same for
  `v`.

The Rocq forms state F1–F3 twice. The first form (L6–L9) has no
connectedness: it reaches `z` from `p` along a chain of discs inside an open
set `U`. The second (L15, L16) is Beck's, on an open set that is preconnected
in Quince's sense. F3 is stated as its contrapositive, as `max_modulus_disc`
is: a weak relative maximum at `a` makes `f` constant.

**Route.**

1. F4 needs no route. `C_has_integral g a b I` is a pair of real integrals
   with values `Re I` and `Im I`, so `mean_value_circle` already holds both
   equations, once `Re (C_of_R x * w)` is rewritten as `x * Re w`, and `Im`
   likewise. This is the last line of Beck's proof on p. 72, and a session
   can follow it.
2. Call two points of an open set `U` linked when one disc inside `U` holds
   both (`Clink`), and chained when a finite sequence of links joins them
   (`Cchain`). If `f` vanishes on a ball about `p` and `p`, `z` are linked by
   the disc `D`, then `f` vanishes on `D`: `C_radial_seq` gives zeros
   converging to `p` inside the ball, and `identity_disc` on `D` does the
   rest (L4). By induction along a chain, `f` vanishes near its end (L5).
3. F1 along a chain (L6): zeros accumulating at `p ∈ U` give `f = 0` on a
   disc about `p` inside `U`, by `identity_disc` with `p` as the centre;
   step 2 carries this to `z`. F2 is F1 for `f - g` (L7, first statement).
   Beck's distinct points (L7, second statement): at most one term of an
   injective sequence is its limit, so a tail avoids the limit.
4. F3 along a chain (L8): `max_modulus_disc` on `D[a, r]` makes `f - f a`
   vanish on that disc, and step 2 carries it to `z`. In a disc every two
   points are linked, so this gives the weak relative maximum at any point of
   a disc (L9).
5. Regions (L12–L16). Give `C` the metric `Cdist z w = |w - z|`, whose
   balls are the discs, and its metric topology. For an open `G`, the points
   chained to `p` form an open set, and so do the points of `G` not chained
   to `p`, since a point linked to a chained point is chained. They cover `G`
   under `ExcludedMiddle` and are disjoint, so `IsPreconnected G` puts every
   point of `G` in the first (L14). This replaces Beck's sets `X` and `Y` of
   p. 126, whose openness he leaves to Exercise 8.4.11: the two sets here are
   open by the definition of a link.
6. Optional (L11): a segment inside an open set is a chain, so polygonally
   connected, convex and star-shaped open sets satisfy the chain hypothesis
   without the topology of step 5.

**Lemmas in build order.**

L1. An open subset of `C`, pointwise: every point has a disc inside.

```coq
Definition C_open (U : C -> Type) : Type
  := forall z, U z -> merely {rho : R & ((0 < rho) * (forall w, Cdisc z rho w -> U w))%type}.

Example C_open_disc (c : C) (r : R) : C_open (Cdisc c r).
```

L2. Two points are linked when a disc inside `U` holds both; a chain is a
finite sequence of links. In a disc every two points are linked.

```coq
Definition Clink (U : C -> Type) (p z : C) : Type
  := {c : C & {r : R & ((forall w, Cdisc c r w -> U w) * Cdisc c r p * Cdisc c r z)%type}}.

Inductive Cchain (U : C -> Type) (p : C) : C -> Type :=
| Cchain_refl : Cchain U p p
| Cchain_step (w z : C) : Cchain U p w -> Clink U w z -> Cchain U p z.

Example Clink_Cdisc (c : C) (r : R) (p z : C) (hp : Cdisc c r p) (hz : Cdisc c r z)
  : Clink (Cdisc c r) p z
  := (c; (r; (fun _ h => h, hp, hz))).

Example Cchain_Cdisc (c : C) (r : R) (p z : C) (hp : Cdisc c r p) (hz : Cdisc c r z)
  : Cchain (Cdisc c r) p z
  := Cchain_step _ p p z (Cchain_refl _ p) (Clink_Cdisc c r p z hp hz).

Definition Clink_symm (U : C -> Type) (p z : C) (l : Clink U p z) : Clink U z p
  := (l.1; (l.2.1; (fst (fst l.2.2), snd l.2.2, snd (fst l.2.2)))).
```

L3. Chains compose, reverse, and pass to a larger set.

```coq
Lemma Cchain_trans (U : C -> Type) (p w z : C) (c1 : Cchain U p w) (c2 : Cchain U w z)
  : Cchain U p z.

Lemma Cchain_symm (U : C -> Type) (p z : C) (c : Cchain U p z) : Cchain U z p.

Lemma Cchain_mono (U V : C -> Type) (h : forall z, U z -> V z) (p z : C) (c : Cchain U p z)
  : Cchain V p z.
```

L4. If `f = 0` on a ball about `p`, then `f = 0` on the disc of a link from
`p`. With `` `{ExcludedMiddle} `` on each lemma that uses it, as are L5–L11.

```coq
Lemma Clink_vanish (U : C -> Type) (f f' : C -> C) (hf : holomorphic_on U f f') (p z : C)
  (l : Clink U p z) (e : R) (he : 0 < e) (B : forall w, Cdisc p e w -> f w = 0)
  (w : C) (hw : Cdisc l.1 l.2.1 w)
  : f w = 0.
```

L5. If `f = 0` on a ball about `p`, then `f = 0` on a ball about the end of
a chain from `p`.

```coq
Lemma Cchain_vanish (U : C -> Type) (f f' : C -> C) (hf : holomorphic_on U f f') (p z : C)
  (ch : Cchain U p z) (e : R) (he : 0 < e) (B : forall w, Cdisc p e w -> f w = 0)
  : {d : R & ((0 < d) * (forall w, Cdisc z d w -> f w = 0))%type}.
```

L6. F1 along a chain: zeros `uₙ ≠ p` converging to `p ∈ U` give `f z = 0`
at every `z` chained to `p`.

```coq
Theorem identity_cchain (U : C -> Type) (hU : C_open U) (f f' : C -> C)
  (hf : holomorphic_on U f f') (p : C) (hp : U p) (u : nat -> C) (hu : C_cv u p)
  (hne : forall n, u n <> p) (hz : forall n, f (u n) = 0) (z : C) (ch : Cchain U p z)
  : f z = 0.
```

L7. F2 along a chain, and F1 with Beck's hypothesis of distinct points.

```coq
Corollary identity_cchain_eq (U : C -> Type) (hU : C_open U) (f f' g g' : C -> C)
  (hf : holomorphic_on U f f') (hg : holomorphic_on U g g') (p : C) (hp : U p)
  (u : nat -> C) (hu : C_cv u p) (hne : forall n, u n <> p)
  (he : forall n, f (u n) = g (u n)) (z : C) (ch : Cchain U p z)
  : f z = g z.

Corollary identity_cchain_distinct (U : C -> Type) (hU : C_open U) (f f' : C -> C)
  (hf : holomorphic_on U f f') (p : C) (hp : U p) (u : nat -> C) (hu : C_cv u p)
  (hd : forall m n, u m = u n -> m = n) (hz : forall n, f (u n) = 0) (z : C)
  (ch : Cchain U p z)
  : f z = 0.
```

L8. F3 along a chain: `|f| ≤ |f a|` on a disc about `a` inside `U` gives
`f z = f a` at every `z` chained to `a`.

```coq
Theorem max_modulus_cchain (U : C -> Type) (f f' : C -> C)
  (hf : holomorphic_on U f f') (a : C) (r : R) (hr : 0 < r)
  (hD : forall w, Cdisc a r w -> U w)
  (hmax : forall w, Cdisc a r w -> Cmod (f w) ≤ Cmod (f a)) (z : C) (ch : Cchain U a z)
  : f z = f a.
```

L9. F3 in a disc, for a weak relative maximum at any point `a` of it.

```coq
Corollary max_modulus_disc_weak (f f' : C -> C) (c : C) (R0 : R)
  (hf : holomorphic_on (Cdisc c R0) f f') (a : C) (r : R) (hr : 0 < r)
  (hD : forall w, Cdisc a r w -> Cdisc c R0 w)
  (hmax : forall w, Cdisc a r w -> Cmod (f w) ≤ Cmod (f a)) (z : C) (hz : Cdisc c R0 z)
  : f z = f a.
```

L10. F4: `∫₀^{2π} Re f(c + r e^{it}) dt = 2π Re f(c)`, and the same for
`Im`.

```coq
Corollary mean_value_circle_re (f f' : C -> C) (c : C) (R0 r : R) (hr : 0 < r) (hrR : r < R0)
  (hf : holomorphic_on (Cdisc c R0) f f')
  : {pr : Riemann_integrable (fun t => Re (f (Ccircle c r t))) 0 (2 * pi)
     & RiemannInt _ 0 (2 * pi) pr = 2 * pi * Re (f c)}.

Corollary mean_value_circle_im (f f' : C -> C) (c : C) (R0 r : R) (hr : 0 < r) (hrR : r < R0)
  (hf : holomorphic_on (Cdisc c R0) f f')
  : {pr : Riemann_integrable (fun t => Im (f (Ccircle c r t))) 0 (2 * pi)
     & RiemannInt _ 0 (2 * pi) pr = 2 * pi * Im (f c)}.
```

L11. A segment inside an open set is a chain (optional; `star_tube`, in the hint
for "Cauchy's theorem for a disc (a3)", gives a uniform radius along a
segment).

```coq
Lemma Cchain_segment (U : C -> Type) (hU : C_open U) (p z : C)
  (hs : forall t, 0 ≤ t -> t ≤ 1 -> U (Csegment p z t))
  : merely (Cchain U p z).
```

L12. The metric of `C`, with the discs as its balls, and its topology.

```coq
Definition Cdist (z w : C) : R := Cmod (w - z).
Example ball_Cdist (c : C) (r : R) (z : C) : ball Cdist c r z = Build_HProp (Cdisc c r z) := idpath.
Global Instance ismetric_Cdist : IsMetric Cdist.
(* `{ExcludedMiddle} on each declaration that uses it, as for L13-L16 *)
#[local] Instance open_C : Open C := open_metric Cdist.
```

L13. An open set of that topology is open pointwise.

```coq
Lemma C_open_of_open (G : C -> HProp) (oG : is_open G) : C_open G.
```

L14. In a preconnected open set every two points are chained.

```coq
Lemma preconnected_chain (G : C -> HProp) (oG : is_open G) (cG : IsPreconnected G) (p z : C)
  (hp : G p) (hz : G z)
  : merely (Cchain G p z).
```

L15. F1 as Beck states it, on a region.

```coq
Theorem identity_region (G : C -> HProp) (oG : is_open G) (cG : IsPreconnected G)
  (f f' : C -> C) (hf : holomorphic_on G f f') (p : C) (hp : G p) (u : nat -> C)
  (hu : C_cv u p) (hne : forall n, u n <> p) (hz : forall n, f (u n) = 0) (z : C) (hzG : G z)
  : f z = 0.
```

L16. F3 on a region.

```coq
Theorem max_modulus_region (G : C -> HProp) (oG : is_open G) (cG : IsPreconnected G)
  (f f' : C -> C) (hf : holomorphic_on G f f') (a : C) (r : R) (hr : 0 < r)
  (hD : forall w, Cdisc a r w -> G w)
  (hmax : forall w, Cdisc a r w -> Cmod (f w) ≤ Cmod (f a)) (z : C) (hzG : G z)
  : f z = f a.
```

Tests done by hand. L6 with `U` a disc is `identity_disc`. L8 fails without
the chain: on the union of two disjoint discs, `f = 1` on one and `f = z` on
the other has a weak relative maximum at every point of the first and is not
constant; no chain joins the two discs, so L8 says nothing there. L16 needs
`IsPreconnected` for the same reason.

**Already in Quince.**

- `Complex/CIdentityDisc`: `identity_disc` takes the limit `p` anywhere in
  the disc and does not ask the zeros to lie in the disc. Its lemma
  `identity_chain` is a chain of balls of one radius along a segment in a
  disc; the name is taken, so the lemmas here are `..._cchain`.
- `Complex/CMaxModulus`: `max_modulus_disc`, `mean_value_circle`.
- `Complex/CPsIdentity`: `C_radial_seq`, `Cmod_radial`, `C_radial_neq`, the
  zeros near `p` for L4.
- `Complex/CDerivative`: `Cdisc`, `holomorphic_on`, `Cdisc_center`;
  `Complex/CZeroOrder`: `Cdisc_ball`; `Complex/CSegment`: `Csegment`,
  `Cdisc_convex`.
- `Complex/CIntegral`: `C_has_integral`, `C_RiemannInt`, for L10.
- `Topology/Connected`: `IsPreconnected`, `IsConnectedSubset`,
  `preconnected_in`. They are stated for any type with an `Open` instance and
  for subsets `X -> HProp`. `Topology/IntervalConnected` has
  `IsPathConnected` and `path_connected_connected`, and
  `Topology/Components` the connected components.
- `Topology/Metric`: `IsMetric`, `ball`, `open_metric`, `open_metric_iff`.
- What Quince lacks: an `Open C` instance. No file under `Complex/`,
  `Analysis/` or `Topology/` gives `C` a topology. `Complex/CDiscCompact`
  reads `C` through `R * R` with the max metric, locally, and
  `Functional/NormedInstances` has `isnormed_C`, in a layer above
  `Complex/`. So the row's clause "connectedness for subsets of `C`, which no
  row defines" is half right: the notion exists, for any topological space,
  and what is missing is the topology of `C` to apply it to (L12).

**Obstacles.**

- `ExcludedMiddle` enters through `identity_disc` and `max_modulus_disc`, and
  again in L14 to cover `G` by the chained and the unchained points.
  L1–L3 need none.
- `Clink` and `Cchain` are data, not propositions: a link carries its disc.
  Statements that produce a chain give `merely (Cchain U p z)` (L11, L14);
  statements that use one conclude `f z = 0`, a proposition since `C` is a
  set (`C_ishset`), so a truncated chain can be opened there.
- `IsPreconnected` takes `C -> HProp`. L14's two opens are
  `fun z => Build_HProp (G z * merely (Cchain G p z))` and the same with
  the chain negated.
- Beck's "connected" (Definition 1.4.8, p. 13) separates by disjoint open
  sets; `IsPreconnected` asks only that no point of `S` lies in both. For an
  open `S` the two agree, since the traces of the two opens on `S` are
  disjoint open sets. A region may be empty in both; no statement here needs
  a point of `G` beyond the given `p`.
- `Cdist z w` is `Cmod (w - z)`, so that `ball Cdist c r z` is
  `Cdisc c r z` by `idpath`. `CPoleRemoved`'s lemma `Cdist_pos z p` is about
  `Cmod (z - p)`, the other order.
- The statements' `%type` products need care with `+` in `C`
  (`docs/process/pitfalls/notations.md`, the entry on `%type` or `%nat`
  around a term reaching into its arguments).

**Split.**

- (b2.1) Chains: L1–L7, in a new file. F1 and F2 along a chain.
  Beck, Theorem 8.2.2 and Corollary 8.2.3 (p. 126). Needs only (b).
- (b2.2) The maximum and the mean values: L8–L10. Beck, Theorem 8.2.4
  (p. 127), Corollary 4.4.2 (pp. 71–72). Needs (b2.1).
- (b2.3) Regions: L12–L16, and L11 if wanted. Beck, Definition 1.4.8
  (p. 13), Theorems 8.2.2 and 8.2.4 (pp. 126–127). Needs (b2.1), (b2.2).

**Faults in the source.** None in the statements. Two gaps in the proofs:
the openness of `X` and `Y` is Exercise 8.4.11 (pp. 133–134), and the proof
of Theorem 8.2.4 (pp. 127–128) uses `Log` and Exercise 8.4.35 (p. 136);
`max_modulus_disc` already replaced the second.

**Checked against.** Beck, edition 1.6, pp. 72, 126–128 (rendered pages),
pp. 13, 71–72, 97, 133–134, 136 (page text). The Quince declarations named
were found by `git grep` at `2c4ebfcd`, and the statements typecheck there,
with their proofs `Admitted` unless a proof is shown, in a scratch file
outside the repository.

## Liouville (b2b)

**Statements.** Beck et al., edition 1.6.

- F1. Corollary 8.2.5 (p. 127): for `f` holomorphic in a bounded region `G`
  and continuous on its closure, `sup_{z∈G} |f(z)| = max_{z∈∂G} |f(z)|`. The
  boundary and the closure are Definitions 1.4.2 (b) (p. 12) and 1.4.5
  (p. 13); bounded is Definition 1.4.7 (p. 13). The proof (p. 127) takes a
  maximum point `z₀` of `|f|` on the closure by the Extreme Value Theorem
  A.0.1 (p. 157) and excludes `z₀ ∈ G` by Theorem 8.2.4.
- F2. Corollary 8.2.6 (p. 127), the minimum modulus theorem: for `f`
  holomorphic and nonconstant in a region `G`, `|f|` does not attain a weak
  relative minimum at a point `a` of `G` unless `f(a) = 0`. Its proof is
  Exercise 8.4.12 (p. 134), with no hint.

F1 is given in three Rocq forms: a maximum over the closure is attained on
the boundary (L5), a bound on the boundary holds inside (L6), and Beck's
equality of the supremum over `G` with a maximum over `∂G` (L7). They hold
for every bounded open set: connectedness is not used (steps 2 and 3). L5
and L7
take a point of `G`, since an empty `G` has no boundary point to attain
anything. F2 is stated as its contrapositive, on a disc (L8) and along a
chain (L9).

**Route.**

1. F2 on a disc (L8). If `f c ≠ 0` and `|f c| ≤ |f z|` on the disc, then
   `f` has no zero there, `1 / f` is holomorphic on it with `|1 / f|`
   largest at the centre, and `max_modulus_disc` makes `1 / f`, so `f`,
   constant. Along a chain (L9): `f - f a` vanishes on the disc about `a`,
   and (b2) L5 carries that to `z`, as in (b2) L8.
2. The exit point (L2). For `z₀` in a bounded open `G`, the set of `t ≥ 0`
   with `z₀ + s ∈ G` for all `s ∈ [0, t]` is inhabited and bounded;
   `completeness` gives its least upper bound `t*`. The point `z₀ + t*` is a
   limit of points of `G` and is not in `G`, since a disc about it inside `G`
   would pass `t*`. So it is a boundary point.
3. A maximum inside repeats on the boundary (L3). If `|f| ≤ |f z₀|` on `G`,
   then along the ray of step 2 the set of `t < t*` with `f = f z₀` on
   `[z₀, z₀ + t]` has least upper bound `t*`: at a smaller bound `τ` the
   point `z₀ + τ` is in `G`, `f` there is `f z₀` by continuity, so `|f|` is
   largest there and `max_modulus_disc` on a disc about it passes `τ`.
   Continuity on the closure at `z₀ + t*` then gives `f (z₀ + t*) = f z₀`.
   This is the step that Beck does with Theorem 8.2.4 on a region; here it
   needs only (b).
4. The maximum exists (L4). The closure of a bounded set lies in a closed
   disc, which is compact (`Cdisc_cover`). If no point of the closure were a
   maximum of `|f|`, each `x` in it would have a `y` in it with
   `|f x| < |f y|` and, by continuity within the closure, a ball about `x`
   on which `|f| < |f y|` in the closure; each point outside the closure has
   a ball missing it. A finite subcover and the largest of its finitely many
   `|f y|` give a contradiction. `Topology/CompactMin`'s
   `compact_attains_min` is the same argument for a function continuous on
   the whole space, which `|f|` here is not.
5. F1 (L5–L7). Take the maximum point `m` of step 4. If `m ∈ G`, step 3
   gives a boundary point with the same value; otherwise `m` is one. L6 and
   L7 follow, L7's least upper bound by continuity within the closure at the
   boundary point.

**Lemmas in build order.**

L1. The closure, the boundary (Beck's Definition 1.4.2 (b): every disc
about the point meets `G` and its complement), bounded sets, and continuity
of the restriction of `f` to a set. Two departures from Beck: the closure is
the set of points every disc about which meets `G`, which under
`ExcludedMiddle` is his `G ∪ ∂G` (Definition 1.4.5); and a bounded set lies
in a closed disc `|z| ≤ B`, where his Definition 1.4.7 has an open one.

```coq
Definition Cclosure (G : C -> Type) (z : C) : Type
  := forall e, 0 < e -> merely {w : C & (G w * (Cmod (w - z) < e))%type}.

Definition Cboundary (G : C -> Type) (z : C) : Type
  := (Cclosure G z * Cclosure (fun w => G w -> Empty) z)%type.

Definition Cbounded (G : C -> Type) : Type := merely {B : R & forall z, G z -> Cmod z ≤ B}.

Definition C_continuous_within (K : C -> Type) (f : C -> C) (z : C) : Type
  := forall e, 0 < e
     -> merely {d : R & ((0 < d)
          * (forall w, K w -> Cmod (w - z) < d -> Cmod (f w - f z) < e))%type}.

Example Cclosure_in (G : C -> Type) (z : C) (hz : G z) : Cclosure G z.
Proof.
  intros e he. refine (tr (z; (hz, _))).
  refine (transport (fun x => x < e) _ he).
  refine (_ @ ap Cmod (_ : 0 = z - z)).
  - exact Cmod_0^.
  - symmetry. apply path_C; cbn; apply Rplus_opp_r.
Qed.

Lemma Cboundary_out (G : C -> Type) (hG : C_open G) (z : C) (b : Cboundary G z) : G z -> Empty.

Lemma Cboundary_of_closure (G : C -> Type) (z : C) (c : Cclosure G z) (n : G z -> Empty)
  : Cboundary G z.
```

L2. From a point of a bounded open set, the ray to the right first leaves
the set at a boundary point. With `` `{ExcludedMiddle} `` on each lemma that uses it, as
are L3–L9.

```coq
Lemma Cboundary_ray (G : C -> Type) (hG : C_open G) (hB : Cbounded G) (z0 : C) (h0 : G z0)
  : merely {t : R & ((0 < t) * Cboundary G (z0 + C_of_R t)%hierarchy
                     * (forall s, 0 ≤ s -> s < t -> G (z0 + C_of_R s)%hierarchy))%type}.
```

L3. A maximum of `|f|` over `G` at a point of `G` is repeated at a boundary
point.

```coq
Lemma max_modulus_exit (G : C -> Type) (hG : C_open G) (hB : Cbounded G) (f f' : C -> C)
  (hf : holomorphic_on G f f')
  (cf : forall z, Cclosure G z -> C_continuous_within (Cclosure G) f z)
  (z0 : C) (h0 : G z0) (hmax : forall z, G z -> Cmod (f z) ≤ Cmod (f z0))
  : merely {b : C & (Cboundary G b * (f b = f z0))%type}.
```

L4. `|f|` attains a maximum on the closure of a bounded set.

```coq
Lemma Cclosure_attains_max (G : C -> Type) (hB : Cbounded G) (f : C -> C)
  (cf : forall z, Cclosure G z -> C_continuous_within (Cclosure G) f z)
  (z0 : C) (h0 : Cclosure G z0)
  : merely {m : C & (Cclosure G m * (forall z, Cclosure G z -> Cmod (f z) ≤ Cmod (f m)))%type}.
```

L5. F1: a maximum of `|f|` over the closure is attained on the boundary.

```coq
Theorem max_modulus_boundary (G : C -> Type) (hG : C_open G) (hB : Cbounded G) (f f' : C -> C)
  (hf : holomorphic_on G f f')
  (cf : forall z, Cclosure G z -> C_continuous_within (Cclosure G) f z)
  (z0 : C) (h0 : G z0)
  : merely {b : C & (Cboundary G b * (forall z, Cclosure G z -> Cmod (f z) ≤ Cmod (f b)))%type}.
```

L6. F1 as a bound: `|f| ≤ M` on `∂G` gives `|f| ≤ M` on `G`.

```coq
Corollary max_modulus_bound (G : C -> Type) (hG : C_open G) (hB : Cbounded G) (f f' : C -> C)
  (hf : holomorphic_on G f f')
  (cf : forall z, Cclosure G z -> C_continuous_within (Cclosure G) f z)
  (M : R) (hM : forall b, Cboundary G b -> Cmod (f b) ≤ M) (z : C) (hz : G z)
  : Cmod (f z) ≤ M.
```

L7. F1 as Beck states it: a boundary point where `|f|` is largest on `∂G`
and is the least upper bound of `|f|` on `G`.

```coq
Corollary max_modulus_sup (G : C -> Type) (hG : C_open G) (hB : Cbounded G) (f f' : C -> C)
  (hf : holomorphic_on G f f')
  (cf : forall z, Cclosure G z -> C_continuous_within (Cclosure G) f z)
  (z0 : C) (h0 : G z0)
  : merely {b : C & (Cboundary G b * (forall w, Cboundary G w -> Cmod (f w) ≤ Cmod (f b))
       * is_lub (fun x => Build_HProp (merely {z : C & (G z * (x = Cmod (f z)))%type}))
           (Cmod (f b)))%type}.
```

L8. F2 on a disc: `f c ≠ 0` and `|f c| ≤ |f|` on the disc give `f = f c`.

```coq
Theorem min_modulus_disc (f f' : C -> C) (c : C) (R0 : R)
  (hf : holomorphic_on (Cdisc c R0) f f') (h0 : f c <> 0)
  (hmin : forall z, Cdisc c R0 z -> Cmod (f c) ≤ Cmod (f z)) (z : C) (hz : Cdisc c R0 z)
  : f z = f c.
```

L9. F2 along a chain.

```coq
Theorem min_modulus_cchain (U : C -> Type) (f f' : C -> C)
  (hf : holomorphic_on U f f') (a : C) (r : R) (hr : 0 < r)
  (hD : forall w, Cdisc a r w -> U w) (h0 : f a <> 0)
  (hmin : forall w, Cdisc a r w -> Cmod (f a) ≤ Cmod (f w)) (z : C) (ch : Cchain U a z)
  : f z = f a.
```

Tests done by hand. `f z = z` on the unit disc: the supremum of `|f|` is
`1`, attained at every boundary point; `|f|` has a weak relative minimum at
`0`, where `f 0 = 0`, so L8's `h0` is needed. Two discs with disjoint
closures, `f = 1` on one and `f = 2` on the other: L5–L7 hold, with the
maximum `2` on the second circle, so connectedness is not needed. L5 without
`h0` is false for the empty set.

**Already in Quince.**

- `Complex/CMaxModulus.max_modulus_disc`; `Complex/CDerivativeRational`:
  `C_derivable_pt_lim_inv`, for `1 / f` in L8.
- `Complex/CDiscCompact.Cdisc_cover`: a cover of a closed disc by balls,
  indexed by any type, has a finite subcover. `Complex/CZerosFactor`'s
  `zeros_finite` is a model of its use.
- `Reals/Completeness`: `completeness`, `is_lub`, `bound`, for L2, L3 and
  L7.
- `Complex/CDerivative.C_derivable_continuous`; `Complex/CLimit`:
  `C_continuous_at`.
- (b2) L1, L2, L5 (`C_open`, `Cchain`, `Cchain_vanish`).
- What Quince lacks: closures and boundaries of subsets of `C` (L1), and a
  maximum of a function continuous only on a compact subset (L4).
  `Topology/Compact` has `closed` for subsets of a topological space, not a
  closure.

**Obstacles.**

- The row says "over (b2)". F1 does not need (b2): steps 2 and 3 replace the
  region form of the maximum modulus theorem by the disc form and a ray.
  Only L9 needs (b2), and only its part (b2.1).
- `ExcludedMiddle` throughout: `max_modulus_disc`, the case `m ∈ G` or not in
  step 5, and the contradiction in step 4.
- L3 and L4 take continuity within the closure at every point of the
  closure, which is Beck's "continuous on its closure". At points of `G` it
  follows from `hf`; the hypothesis `cf` is kept for all points so that the
  statement reads as Beck's.
- Beck's proof calls the constant case trivial. It still needs a boundary
  point, which is step 2.
- `%type` reaches into `z0 + C_of_R t` in L2's statement, where `z0 + ...`
  is then read as a sum of types; it is written `(z0 + C_of_R t)%hierarchy`
  (`docs/process/pitfalls/notations.md`, the same entry).

**Split.**

- (b2b.1) The minimum: L8, L9. Beck, Corollary 8.2.6 (p. 127), Exercise
  8.4.12 (p. 134). L8 needs only (b); L9 needs (b2.1).
- (b2b.2) Boundary points: L1–L3. Beck, Definitions 1.4.2, 1.4.5, 1.4.7
  (pp. 12–13). Needs (b) and (b2) L1.
- (b2b.3) The maximum on the boundary: L4–L7. Beck, Corollary 8.2.5
  (p. 127). Needs (b2b.2).

**Faults in the source.** None. A gap: the proof of Corollary 8.2.5 says the
constant case is trivial and uses that `∂G` has a point, which holds for an
inhabited bounded open set by step 2 and fails for the empty set. Checked by
reading p. 127 on the rendered page.

**Checked against.** Beck, edition 1.6, pp. 127, 134 (rendered pages), pp.
12–13, 157 (page text). The Quince declarations named were found by `git
grep` at `2c4ebfcd`, and the statements typecheck there, with their proofs
`Admitted` unless a proof is shown, in a scratch file outside the
repository.

## Liouville (b2c)

**Statements.** Beck et al., edition 1.6.

- F1. Definition 6.1.1 (p. 92): for a region `G ⊆ C`, `u : G → R` is
  harmonic in `G` if it has continuous second partials in `G` and satisfies
  `u_xx + u_yy = 0`.
- F2. Corollary 8.2.7 (p. 127): if `u` is harmonic and nonconstant in a
  region `G`, it does not have a weak relative maximum or minimum in `G`. Its
  proof is Exercise 8.4.13 (p. 134), in two parts: (a) on a simply connected
  `G`, apply Theorem 8.2.4 to `exp(u + iv)` with `v` a harmonic conjugate;
  (b) otherwise do so on a disc, conclude that `u_x` and `u_y` vanish on `G`,
  and adapt Theorem 2.4.2 (p. 33).
- Used on the way: Proposition 6.1.4 (p. 92), the real and imaginary parts
  of a holomorphic function are harmonic; Theorem 6.1.7 (p. 93), a harmonic
  function on a simply connected region has a harmonic conjugate, proved
  through `g = u_x - i u_y` (pp. 93–94); the remark on p. 94 that `g` is
  holomorphic in `G` whether or not `G` is simply connected.

**Route.**

1. The definition (L1). `u` is a total `R -> R -> R`, and its partials are
   functions passed in, as in `cauchy_riemann_converse`: `ux`, `uy`, `uxx`,
   `uxy`, `uyy`. The mixed partial is given once: `uxy` is both `∂_y ux` and
   `∂_x uy`. Beck's definition has both mixed partials continuous, which
   makes them equal; taking one function states that equality instead of
   proving it (see Obstacles).
2. `g = ux - i uy` is holomorphic on an open `U` with derivative
   `uxx - i uxy` (L4), by `cauchy_riemann_converse`: its Cauchy–Riemann
   equations are `uxx = -uyy` and `uxy = uxy`. This is Beck's proof of
   Theorem 6.1.7, first half.
3. A function on a disc with both partials zero is constant (L5): from the
   centre go horizontally, then vertically; both segments stay in the disc,
   and the mean value theorem applies on each.
4. A conjugate on a disc (L6): `disc_primitive` gives `h` with `h' = g`;
   by `cauchy_riemann`, `Re h` has partials `ux` and `uy`, so `u - Re h` is
   a constant `k` by step 3, and `f = h + k` has `Re f = u`. Beck's second
   half.
5. The maximum on a disc (L7), Exercise 8.4.13 (a): `Cexp ∘ f` is
   holomorphic on the disc with modulus `exp u`, largest at the centre, so
   `max_modulus_disc` makes it constant; `exp` is injective on `R`. The
   minimum is the maximum of `-u`.
6. Along a chain (L8), Exercise 8.4.13 (b), with its missing step: `u` is
   constant on the disc about `a`, so `g` vanishes there; (b2) L4 makes `g`
   vanish on the disc of each link in turn, and step 3 makes `u` constant on
   that disc.

**Lemmas in build order.**

L1. Harmonic at a point, with the partials given, and on a set.

```coq
Record IsHarmonicAt (u ux uy uxx uxy uyy : R -> R -> R) (x y : R) : Type := {
  harmonic_dx : derivable_pt_lim (fun s => u s y) x (ux x y) ;
  harmonic_dy : derivable_pt_lim (fun s => u x s) y (uy x y) ;
  harmonic_dxx : derivable_pt_lim (fun s => ux s y) x (uxx x y) ;
  harmonic_dxy : derivable_pt_lim (fun s => ux x s) y (uxy x y) ;
  harmonic_dyx : derivable_pt_lim (fun s => uy s y) x (uxy x y) ;
  harmonic_dyy : derivable_pt_lim (fun s => uy x s) y (uyy x y) ;
  harmonic_cxx : cont2_at uxx x y ;
  harmonic_cxy : cont2_at uxy x y ;
  harmonic_cyy : cont2_at uyy x y ;
  harmonic_laplace : uxx x y + uyy x y = 0 }.

Definition IsHarmonicOn (U : C -> Type) (u ux uy uxx uxy uyy : R -> R -> R) : Type
  := forall x y, U (Build_C x y) -> IsHarmonicAt u ux uy uxx uxy uyy x y.
```

L2. Beck's `g = u_x - i u_y`; for `u = x y` it is `y - i x` (Example 6.1.8,
p. 94).

```coq
Definition harmonic_grad (ux uy : R -> R -> R) (z : C) : C
  := Build_C (ux (Re z) (Im z)) (- uy (Re z) (Im z)).

Example harmonic_grad_xy (a b : R)
  : harmonic_grad (fun _ y => y) (fun x _ => x) (Build_C a b) = Build_C b (- a)
  := idpath.
```

L3. `x y` is harmonic (Beck, Example 6.1.2, p. 92).

```coq
Example isharmonicat_xy (x y : R)
  : IsHarmonicAt (fun x y => x * y) (fun _ y => y) (fun x _ => x) (fun _ _ => 0) (fun _ _ => 1)
      (fun _ _ => 0) x y.
```

L4. `g` is holomorphic on an open set where `u` is harmonic, with
derivative `u_xx - i u_xy`. With `` `{ExcludedMiddle} `` on each lemma that uses it, as
are L5–L9.

```coq
Lemma harmonic_grad_holomorphic (U : C -> Type) (hU : C_open U)
  (u ux uy uxx uxy uyy : R -> R -> R) (h : IsHarmonicOn U u ux uy uxx uxy uyy)
  : holomorphic_on U (harmonic_grad ux uy) (harmonic_grad uxx uxy).
```

L5. Both partials zero on a disc make a function constant there.

```coq
Lemma zero_gradient_disc (c : C) (R0 : R) (w wx wy : R -> R -> R)
  (hx : forall x y, Cdisc c R0 (Build_C x y) -> derivable_pt_lim (fun s => w s y) x (wx x y))
  (hy : forall x y, Cdisc c R0 (Build_C x y) -> derivable_pt_lim (fun s => w x s) y (wy x y))
  (zx : forall x y, Cdisc c R0 (Build_C x y) -> wx x y = 0)
  (zy : forall x y, Cdisc c R0 (Build_C x y) -> wy x y = 0)
  (z : C) (hz : Cdisc c R0 z)
  : w (Re z) (Im z) = w (Re c) (Im c).
```

L6. Beck's Theorem 6.1.7 on a disc: `u` is the real part of a holomorphic
`f` with `f' = g`.

```coq
Theorem harmonic_conjugate_disc (c : C) (R0 : R) (u ux uy uxx uxy uyy : R -> R -> R)
  (h : IsHarmonicOn (Cdisc c R0) u ux uy uxx uxy uyy)
  : {f : C -> C & (holomorphic_on (Cdisc c R0) f (harmonic_grad ux uy)
       * (forall z, Cdisc c R0 z -> Re (f z) = u (Re z) (Im z)))%type}.
```

L7. F2 on a disc: `u` largest, or smallest, at the centre is constant.

```coq
Theorem harmonic_max_disc (c : C) (R0 : R) (u ux uy uxx uxy uyy : R -> R -> R)
  (h : IsHarmonicOn (Cdisc c R0) u ux uy uxx uxy uyy)
  (hmax : forall z, Cdisc c R0 z -> u (Re z) (Im z) ≤ u (Re c) (Im c))
  (z : C) (hz : Cdisc c R0 z)
  : u (Re z) (Im z) = u (Re c) (Im c).

Theorem harmonic_min_disc (c : C) (R0 : R) (u ux uy uxx uxy uyy : R -> R -> R)
  (h : IsHarmonicOn (Cdisc c R0) u ux uy uxx uxy uyy)
  (hmin : forall z, Cdisc c R0 z -> u (Re c) (Im c) ≤ u (Re z) (Im z))
  (z : C) (hz : Cdisc c R0 z)
  : u (Re z) (Im z) = u (Re c) (Im c).
```

L8. F2 along a chain.

```coq
Theorem harmonic_max_cchain (U : C -> Type) (hU : C_open U) (u ux uy uxx uxy uyy : R -> R -> R)
  (h : IsHarmonicOn U u ux uy uxx uxy uyy) (a : C) (r : R) (hr : 0 < r)
  (hD : forall w, Cdisc a r w -> U w)
  (hmax : forall w, Cdisc a r w -> u (Re w) (Im w) ≤ u (Re a) (Im a))
  (z : C) (ch : Cchain U a z)
  : u (Re z) (Im z) = u (Re a) (Im a).

Theorem harmonic_min_cchain (U : C -> Type) (hU : C_open U) (u ux uy uxx uxy uyy : R -> R -> R)
  (h : IsHarmonicOn U u ux uy uxx uxy uyy) (a : C) (r : R) (hr : 0 < r)
  (hD : forall w, Cdisc a r w -> U w)
  (hmin : forall w, Cdisc a r w -> u (Re a) (Im a) ≤ u (Re w) (Im w))
  (z : C) (ch : Cchain U a z)
  : u (Re z) (Im z) = u (Re a) (Im a).
```

L9. Beck's Proposition 6.1.4 for the real part, with the second derivative
passed in.

```coq
Lemma harmonic_of_holomorphic (U : C -> Type) (hU : C_open U) (f f' f'' : C -> C)
  (hf : holomorphic_on U f f') (hf' : holomorphic_on U f' f'')
  : IsHarmonicOn U (fun x y => Re (f (Build_C x y)))
      (fun x y => Re (f' (Build_C x y))) (fun x y => - Im (f' (Build_C x y)))
      (fun x y => Re (f'' (Build_C x y))) (fun x y => - Im (f'' (Build_C x y)))
      (fun x y => - Re (f'' (Build_C x y))).
```

Tests. `harmonic_grad_xy` is by `idpath`. By hand, for `u = x y`: `ux = y`,
`uy = x`, `uxx = uyy = 0`, `uxy = 1`, which is L3's instance. L4 then gives
`g z = y - i x = -i z` with derivative `-i`, and
`harmonic_grad (fun _ _ => 0) (fun _ _ => 1) z` is `Build_C 0 (- 1)`, which
is `-i`. L9 for Beck's `h z = -(i/2) z²` of Example 6.1.8, with `h' = -i z`
and `h'' = -i`, gives the six functions `x y`, `y`, `x`, `0`, `1`, `0`: L3's
instance again. L9 for `f z = z²`: `x² - y²`, `2x`, `-2y`, `2`, `0`, `-2`.

**Already in Quince.**

- `Complex/CauchyRiemann`: `cauchy_riemann` (four partials from a complex
  derivative) and `cauchy_riemann_converse` (partials on an open square,
  continuous at the point, give a complex derivative; under
  `ExcludedMiddle`). `Analysis/ParamContinuity.cont2_at`.
- `Complex/CDiscPrimitive.disc_primitive`; `Complex/CAnalyticDeriv`:
  `holomorphic_deriv_holomorphic`, for L9's continuity of `f''`.
- `Analysis/ComplexExp` and `Complex/CExpAdd`: `Cexp`, `Cexp_x_iy`
  (`exp(x + iy) = exp x (cos y + i sin y)`), `Cexp_add`;
  `Complex/CPowerDerivative.C_derivable_pt_lim_Cexp`;
  `Analysis/Exp.exp_le_inv`.
- `Analysis/MeanValue` and `CauchyRiemann.increment_mvt`, for L5.
- `Analysis/SecondPartials.hessian_symmetric` (Schwarz's theorem on
  `fvec n`, under `ExcludedMiddle`).
- (b2) L1, L2, L4 (`C_open`, `Cchain`, `Clink_vanish`).
- What Quince lacks: any definition of a harmonic function
  (`git grep -i harmonic` over `theories/` finds the harmonic series and
  harmonic sums only), `|Cexp z| = exp (Re z)`, and L5.

**Obstacles.**

- The mixed partial. Beck's definition gives two continuous mixed partials;
  `IsHarmonicAt` has one function for both. Passing from Beck's form to this
  one is Schwarz's theorem, which Quince has for `fvec n`
  (`hessian_symmetric`), not for `R -> R -> R`; the bridge is not part of
  this row. `Differential/SecondVariation` takes the mixed partial `Lyz` of
  a Lagrangian once in the same way.
- The row says "over (b2b)". Nothing here uses (b2b). The row is over (b)
  for L7, and over (b2.1) for L8.
- `ExcludedMiddle`: `cauchy_riemann_converse`, `disc_primitive`,
  `max_modulus_disc`.
- L4 needs `U` open, since `cauchy_riemann_converse` asks for the partials
  on a square about the point; a square of half-side `rho / 2` lies in the
  disc of radius `rho`, by `Cmod_le_parts`.
- `Cexp_C_of_R` and `Cexp_x_iy` write the real exponential as `exps`, and
  `exp_le_inv` as `exp`; the two are equal by `idpath`
  (`Analysis/Exp.exp_is_series`).
- Beck's equation (6.1) (p. 97), the supremum and infimum of a harmonic
  function over a bounded region, is not in the row. It follows from L7 as
  (b2b) L5–L7 follow from `max_modulus_disc`.

**Split.**

- (b2c.1) Harmonic functions and the gradient: L1–L4, L9. Beck, Definition
  6.1.1 and Proposition 6.1.4 (p. 92), the proof of Theorem 6.1.7 (p. 93)
  and the remark on p. 94. Needs (b2) L1.
- (b2c.2) The conjugate on a disc: L5, L6. Beck, Theorem 6.1.7 (p. 93).
- (b2c.3) The maximum and the minimum: L7, L8. Beck, Corollary 8.2.7
  (p. 127), Exercise 8.4.13 (p. 134). L8 needs (b2.1).

**Faults in the source.** None in the statements. A gap in Exercise 8.4.13
(b): from `u` constant on one disc it concludes that `u_x` and `u_y` are
zero on `G`. That needs the identity theorem for `u_x - i u_y`, which the
exercise does not name; step 6 supplies it. Checked on the rendered p. 134.

**Checked against.** Beck, edition 1.6, pp. 92, 94, 127, 134 (rendered
pages), pp. 33, 93–94, 97 (page text). The Quince declarations named were
found by `git grep` at `2c4ebfcd`, and the statements typecheck there, with
their proofs `Admitted` unless a proof is shown, in a scratch file outside
the repository.

## The fundamental theorem of algebra (a2)

Unlike the hints above, this one was not typechecked. No built tree was
available when it was written (2026-11-16), so every lemma is a
mathematical statement with a proposed name; the first batch on the node
turns its lemmas into Rocq. Notation: `x − a` is the polynomial
`linear_factor a`, `F(a)` is `eval F a`, and `deg F < d` is
`deg_lt F d`. "Tested" means checked on small cases in exact arithmetic
by a script kept outside this repository. "Beck" is Beck et al.,
edition 1.6, cited by printed page.

Landed 2026-11-20 in `Algebra/PolyLinearProduct` (lemmas 1 to 4) and
`Complex/CFactor` (lemmas 5 and 6). Where the files depart from this hint:
`linear_prod` is a `Fixpoint` with the factor on the left, not `list_prod` of a
mapped list; lemma 4 is the type `poly_top F` with `ishprop_poly_top`,
`poly_top_search` (down from a bound as a value) and `poly_top_nonzero`;
`linear_factorization` takes the root supplier as an argument; F3,
`C_factorization_roots`, is a pair of implications; `eval_linear_prod_cons` and
`eval_linear_prod_root` were added.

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
under `ExcludedMiddle`, which `KneserFta`'s decisions in `R` take; the leading coefficient is `pcoeff P n`. The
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

- `Complex/KneserFta.v`, under `Funext` and `ExcludedMiddle` (its
  decisions in `R` take it): `fta`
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

Landed 2026-11-20 in `Algebra/PolyRootGroup` (lemmas 1–3 and the
general half of lemma 6) and `Complex/CPartialFractions` (lemmas 4, 5, 7
and the complex half of lemma 6); lemma 8 waits. Where the files depart
from this hint: G1 and G2 are under `ExcludedMiddle`, since `fta` and
`C_decpaths` are; G1 takes a degree `n` with `pcoeff q n ≠ 0`, and
`C_factor_powers_nonzero` gives it for `q ≠ 0`; G2 and G3 take a
factorization `q = const a · pfrac_den l` with `a ≠ 0`, distinct roots and
every root of `l` a root of `q`, not G1's own output; positivity is a
`for_all` over `l`; lemma 6 uses `list_map e (seq_rev n)`, not
`fin_list`. `eval` and `pfrac_den` take the ring proof, and
`C_decfield`'s is not `C_cring` by conversion: rewrite the lemmas over a
decidable field with `C_decfield_cring` before using them at `C`.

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

## Laurent series (a2)

Each hint from here to "Laurent series (c3)" numbers its own forms (F1, F2, ...), route steps and lemmas (L1, L2, ...); "(b2) L5" names lemma L5 of the hint for the row (b2) of the same family.

Laurent series (a) landed as `Complex/CLaurent`: `laurent` gives, for `f`
holomorphic on an annulus, the two power series whose coefficients are the
integrals of `f w / (w - c)ᵏ⁺¹` and of `f w (w - c)ᵏ` around one circle. The
series `b` is indexed from `0`, so `b k` is Beck's `c₋ₖ₋₁`. This row is the
converse: any Laurent series with sum `f` has those integrals as its
coefficients.

**Statements.** Beck et al., edition 1.6.

- F1. Corollary 8.3.7 (p. 131): if `Σ_{k∈Z} cₖ (z - z₀)ᵏ` and
  `Σ_{k∈Z} dₖ (z - z₀)ᵏ` are two Laurent series that both converge, for
  `R₁ < |z - z₀| < R₂`, to the same function, then `cₖ = dₖ` for all `k ∈ Z`.
  Beck gives no proof; he lists it as a corollary of Theorem 8.3.5
  (pp. 129–131).
- F2. Corollary 8.3.9 (p. 131), on a circle: for `f` holomorphic in the
  annulus with Laurent series `Σ cₖ (z - z₀)ᵏ`, `∫_γ f = 2πi c₋₁`. Beck's
  `γ` is any simple closed piecewise smooth path in the annulus with `z₀`
  inside; the circle is the case this row proves and uses, and the general
  path is Laurent series (b2).
- F3. The formula of Theorem 8.3.5 (p. 130) read for a given series:
  `cₖ = (1/2πi) ∫_{C[z₀, r]} f(w) / (w - z₀)ᵏ⁺¹ dw` for `R₁ < r < R₂`.

F1 follows from F3, and F3 from F2 by shifting the series. None of them
asks that `f` be holomorphic: the hypothesis is only that the two halves
converge at each point of the annulus and add up to `f`.

**Route.**

1. The shape (L1). `IsLaurentSum a b c z v` says that the series of `a` at
   `z - c` and of `b` at `1 / (z - c)` converge, to `s1` and `s2`, and that
   `s2 / (z - c) + s1 = v`. It is the conclusion of `laurent`, word for
   word (`islaurentsum_laurent`).
2. Shifts (L2). Multiplying by `z - c` moves `b 0` to the front of `a` and
   drops it from `b`; dividing moves `a 0` to the front of `b`. Each is one
   use of `Csum_ps_shift` or `C_ps_first_term`.
3. Bounds (L4). Convergence at a point of modulus `rho` bounds the terms
   there (`C_ps_cv_bounded`): `a` is bounded at every `rho < R₂`, and `b` at
   `1 / sigma` for every `sigma > R₁`.
4. The outer half is holomorphic on the whole disc of radius `rho` (L3), by
   `C_ps_sum`, `C_ps_deriv_sum` and `C_ps_derivable`; its integral around
   the circle is `0` (`Ccircle_integral_disc`).
5. The inner half past its first term has a primitive outside the circle of
   radius `sigma` (L5): `-Σ_{j≥1} (b j / j) uʲ` with `u = 1 / (z - c)`,
   whose coefficients are `ps_antideriv_coef b`. So its integral around the
   circle is `0` (`path_integral_primitive_closed`). This is
   `principal_series`' argument with a series bounded at one radius in place
   of an entire one.
6. F2 (L6): on the circle `f` is the outer half, plus `b 0 / (z - c)`, plus
   the derivative of step 5; the middle term integrates to `2πi b 0`
   (`Ccircle_integral_inv`).
7. F3 (L7): `f w (w - c)ᵏ` has the Laurent sum shifted up `k` times, whose
   `b 0` is `b k`; `f w / (w - c)ᵏ⁺¹` has the sum shifted down `k + 1`
   times, whose `b 0` is `a k`. Apply step 6.
8. F1 (L8): two series with the same sum have the same integrals;
   `C_has_integral_unique` and `two_pi_i_neq_0` give equal coefficients.

**Lemmas in build order.**

L1. A Laurent series `(a, b)` about `c` has the sum `v` at `z`. `laurent`
concludes it.

```coq
Definition IsLaurentSum (a b : nat -> C) (c z v : C) : Type
  := {s1 : C & {s2 : C & (C_infinite_sum (C_ps_term a (z - c)) s1
       * C_infinite_sum (C_ps_term b (/ (z - c))) s2
       * (/ (z - c) * s2 + s1 = v)%hierarchy)%type}}.

Example islaurentsum_laurent `{ExcludedMiddle} (f f' : C -> C) (c : C) (R1 R2 r : R) (h0 : 0 ≤ R1)
  (h1 : R1 < r) (h2 : r < R2) (hf : holomorphic_on (Cannulus c R1 R2) f f') (a b : nat -> C)
  (ha : forall k, has_path_integral (fun w => f w / npow (w - c) (S k)) (Ccircle c r)
          (Ccircle' r) 0 (2 * pi) (C_of_R (2 * pi) * Ci * a k))
  (hb : forall k, has_path_integral (fun w => f w * npow (w - c) k) (Ccircle c r)
          (Ccircle' r) 0 (2 * pi) (C_of_R (2 * pi) * Ci * b k))
  (z : C) (hz : Cannulus c R1 R2 z)
  : IsLaurentSum a b c z (f z)
  := laurent f f' c R1 R2 r h0 h1 h2 hf a b ha hb z hz.
```

L2. The coefficients of `(z - c) f` and of `f / (z - c)`.

```coq
Definition laurent_up_a (a b : nat -> C) (k : nat) : C
  := match k with
     | O => b 0%nat
     | S j => a j
     end.

Definition laurent_up_b (b : nat -> C) (k : nat) : C := b (S k).
Definition laurent_down_a (a : nat -> C) (k : nat) : C := a (S k).

Definition laurent_down_b (a b : nat -> C) (k : nat) : C
  := match k with
     | O => a 0%nat
     | S j => b j
     end.

Example laurent_up_a_0 (a b : nat -> C) : laurent_up_a a b 0 = b 0%nat := idpath.
Example laurent_down_b_0 (a b : nat -> C) : laurent_down_b a b 0 = a 0%nat := idpath.

Example laurent_down_up_a (a b : nat -> C) (k : nat)
  : laurent_down_a (laurent_up_a a b) k = a k := idpath.

Example laurent_up_down_b (a b : nat -> C) (k : nat)
  : laurent_up_b (laurent_down_b a b) k = b k := idpath.

Lemma islaurentsum_up (a b : nat -> C) (c z v : C) (n : z - c <> 0) (h : IsLaurentSum a b c z v)
  : IsLaurentSum (laurent_up_a a b) (laurent_up_b b) c z ((z - c) * v).

Lemma islaurentsum_down (a b : nat -> C) (c z v : C) (n : z - c <> 0)
  (h : IsLaurentSum a b c z v)
  : IsLaurentSum (laurent_down_a a) (laurent_down_b a b) c z (v / (z - c)).
```

L3. A power series bounded at `r` has a sum on the disc of radius `r` that
is holomorphic there.

```coq
Lemma C_ps_holomorphic (a : nat -> C) (r : R) (hb : ps_bounded (fun k => Cmod (a k)) r) (c : C)
  : {S : C -> C & {S' : C -> C & (holomorphic_on (Cdisc c r) S S'
       * (forall z, Cmod (z - c) < r -> C_infinite_sum (C_ps_term a (z - c)) (S z)))%type}}.
```

L4. The two halves are bounded: `a` at every `rho < R₂`, `b` at `1 / sigma`
for every `sigma > R₁`. With `` `{ExcludedMiddle} `` on each lemma that uses it, as are
L5–L8.

```coq
Lemma laurent_outer_bounded (a b : nat -> C) (c : C) (R1 R2 rho : R) (h0 : 0 ≤ R1)
  (h1 : R1 < rho) (h2 : rho < R2) (f : C -> C)
  (hs : forall z, Cannulus c R1 R2 z -> IsLaurentSum a b c z (f z))
  : ps_bounded (fun k => Cmod (a k)) rho.

Lemma laurent_inner_bounded (a b : nat -> C) (c : C) (R1 R2 sigma : R) (h0 : 0 ≤ R1)
  (h1 : R1 < sigma) (h2 : sigma < R2) (f : C -> C)
  (hs : forall z, Cannulus c R1 R2 z -> IsLaurentSum a b c z (f z))
  : ps_bounded (fun k => Cmod (b k)) (/ sigma).
```

L5. Outside the circle of radius `sigma`, the inner half less its first
term, `s / (z - c) - b 0 / (z - c)`, is a derivative.

```coq
Lemma laurent_tail_primitive (b : nat -> C) (sigma : R) (hs : 0 < sigma)
  (hb : ps_bounded (fun k => Cmod (b k)) (/ sigma)) (c : C)
  : {Q : C -> C & forall z s, sigma < Cmod (z - c)
      -> C_infinite_sum (C_ps_term b (/ (z - c))) s
      -> C_derivable_pt_lim Q z (/ (z - c) * s - b 0%nat / (z - c))}.
```

L6. F2: the integral of the sum around a circle of the annulus is
`2πi b 0`.

```coq
Theorem laurent_integral (a b : nat -> C) (c : C) (R1 R2 r : R) (h0 : 0 ≤ R1) (h1 : R1 < r)
  (h2 : r < R2) (f : C -> C)
  (hs : forall z, Cannulus c R1 R2 z -> IsLaurentSum a b c z (f z))
  : has_path_integral f (Ccircle c r) (Ccircle' r) 0 (2 * pi)
      (C_of_R (2 * pi) * Ci * b 0%nat).
```

L7. F3: the coefficients are the integrals of Theorem 8.3.5.

```coq
Theorem laurent_coef_inner (a b : nat -> C) (c : C) (R1 R2 r : R) (h0 : 0 ≤ R1) (h1 : R1 < r)
  (h2 : r < R2) (f : C -> C)
  (hs : forall z, Cannulus c R1 R2 z -> IsLaurentSum a b c z (f z)) (k : nat)
  : has_path_integral (fun w => f w * npow (w - c) k) (Ccircle c r) (Ccircle' r) 0 (2 * pi)
      (C_of_R (2 * pi) * Ci * b k).

Theorem laurent_coef_outer (a b : nat -> C) (c : C) (R1 R2 r : R) (h0 : 0 ≤ R1) (h1 : R1 < r)
  (h2 : r < R2) (f : C -> C)
  (hs : forall z, Cannulus c R1 R2 z -> IsLaurentSum a b c z (f z)) (k : nat)
  : has_path_integral (fun w => f w / npow (w - c) (S k)) (Ccircle c r) (Ccircle' r)
      0 (2 * pi) (C_of_R (2 * pi) * Ci * a k).
```

L8. F1: two Laurent series with the same sum on an annulus have the same
coefficients.

```coq
Theorem laurent_unique (a b a2 b2 : nat -> C) (c : C) (R1 R2 : R) (h0 : 0 ≤ R1)
  (h12 : R1 < R2) (f : C -> C)
  (hs : forall z, Cannulus c R1 R2 z -> IsLaurentSum a b c z (f z))
  (hs2 : forall z, Cannulus c R1 R2 z -> IsLaurentSum a2 b2 c z (f z))
  : ((forall k, a k = a2 k) * (forall k, b k = b2 k))%type.
```

Tests. The four shift examples are by `idpath`. By hand, for
`f z = 1 / (z - c)`, with `a = 0` and `b = (1, 0, 0, ...)`: L6 gives `2πi`,
which is `Ccircle_integral_inv`; L7 gives `∫ (w - c)ᵏ⁻¹ dw = 2πi b k`, which
is `2πi` for `k = 0` and `0` after, and `∫ (w - c)⁻ᵏ⁻² dw = 0 = 2πi a k`.
The shift down was checked on the sums: with `x = z - c` and `u = 1 / x`,
`u (a₀ + u s2) + (s1 - a₀) u = u (u s2 + s1)`.

**Already in Quince.**

- `Complex/CLaurent`: `laurent`, `Cannulus_sub_neq`, `npow_sub_deriv`;
  `Complex/CAnnulus`: `Cannulus`, `Cannulus_circle`, `Cannulus_ball`.
- `Analysis/ComplexPowerSeries`: `C_ps_term`, `C_ps_cv_bounded`;
  `Analysis/ComplexSeries.C_infinite_sum_unique`;
  `Analysis/ComplexModulus.Cmod_inv`; `Complex/CPsIdentity`: `Csum_ps_shift`,
  `C_ps_sum`, `Cmod_radial`.
- `Complex/CAnalyticDeriv.C_ps_deriv_sum` and
  `Complex/CPowerDerivative.C_ps_derivable`, for L3.
- `Complex/CPrincipalSeries`: `ps_antideriv_coef`, `ps_antideriv_deriv`,
  `Cmod_antideriv_le`, `C_ps_first_term`, `C_derivable_inv_comp` (stated for
  an entire outer map; L5 needs it on a disc), and `principal_series`, the
  model for L5.
- `Complex/CResidue.Ccircle_integral_disc`;
  `Complex/CCircle.Ccircle_integral_inv`;
  `Complex/CPathPrimitive.path_integral_primitive_closed`;
  `Complex/CPathIntegral.path_integral_linear`;
  `Complex/CArgument.Ccircle_integral_ext`;
  `Complex/CIntegral.C_has_integral_unique`;
  `Complex/CCoefficient.two_pi_i_neq_0`.
- What Quince lacks: a name for the sum of a Laurent series (L1), and every
  statement about a series that is given, not built from integrals.

**Obstacles.**

- The row says "over (a) and Liouville (a)". The route above does not use
  Liouville; it uses `C_ps_derivable` and `CPrincipalSeries`, which are
  present. A route through Liouville is possible (for the difference of the
  two series, glue the outer half and minus the inner half into a bounded
  entire function), but it needs L3, L4 and the holomorphy of the inner
  half, and it gives only F1, not F3.
- `ExcludedMiddle` enters through the integrals along the circle and
  `Ccircle_integral_disc`. L1–L3 need none.
- `h0 : 0 ≤ R1` keeps `c` out of the annulus, as in `laurent`.
- L3 is close to `C_ps_disc_holomorphic` in the hint for "Holomorphic
  functions (b2)", which takes the sum on the disc
  as given. L3 builds the sum from the bound, since here the series is known
  to converge only on the annulus. If that lemma lands first, L3 is its
  corollary through `C_ps_sum`.
- `IsLaurentSum` is data: `s1` and `s2` are determined
  (`C_infinite_sum_unique`), so nothing is chosen.

**Split.**

- (a2.1) Laurent sums and the two halves: L1–L5. Beck, Theorem 8.3.5
  (pp. 129–130) for the shape.
- (a2.2) The integral, the coefficients and uniqueness: L6–L8. Beck,
  Corollaries 8.3.7 and 8.3.9 (p. 131), Theorem 8.3.5 (p. 130).

**Faults in the source.** Corollary 8.3.9 (p. 131) omits "positively
oriented": for the unit circle traversed clockwise and `f = 1 / z` the
integral is `-2πi`, not `2πi c₋₁`. Section 9.2 restates the corollary with
the hypothesis (pp. 143–144). Checked on the rendered p. 131 and in the text
of pp. 143–144; the counterexample by hand.

**Checked against.** Beck, edition 1.6, pp. 130–131 (rendered pages), pp.
129–130, 143–144 (page text). The Quince declarations named were found by
`git grep` at `2c4ebfcd`, and the statements typecheck there, with their
proofs `Admitted` unless a proof is shown, in a scratch file outside the
repository.

## Laurent series (b2)

Beck states this row and "Laurent series (c3)" along a positively oriented simple closed path that is homotopic to `0` in a region. Quince has no homotopy of paths, no inside of a closed path and no orientation (see Obstacles). Both rows get two forms that need none of them: on a circle, and along any closed piecewise C¹ path in a disc, with the integral of `1 / (z - p)` along the path written into the statement in place of "`p` is inside the positively oriented path".

Blocked in the form the row states; two smaller forms are ready. Laurent
series (b) and (d) landed as `Complex/CResidueTheorem`:
`residue_theorem_circle` is the residue theorem on a circle, for a given
list of distinct singularities inside it and none elsewhere in a larger
disc.

**Statements.** Beck et al., edition 1.6.

- F1. Theorem 9.2.2 (p. 144): for `f` holomorphic in a region `G` except for
  isolated singularities, and `γ` a positively oriented, simple, closed,
  piecewise smooth path that avoids the singularities, with `γ ∼_G 0`, there
  are only finitely many singularities inside `γ`, and
  `∫_γ f = 2πi Σₖ Res_{z=zₖ}(f(z))`, the sum over the singularities inside
  `γ`. The proof (p. 144) gets finiteness from Exercise 9.4.22 (p. 152) and
  the formula from a subdivision of `γ` shown in Figure 9.2.3.
- F2. Corollary 8.3.9 (p. 131): for `f` holomorphic in an annulus with
  Laurent series `Σ cₖ (z - z₀)ᵏ`, and `γ` a simple closed piecewise smooth
  path in the annulus with `z₀` inside, `∫_γ f = 2πi c₋₁`.
- The notions these use: `γ₀ ∼_G γ₁`, a continuous `h : [0, 1]² → G` with
  `h(t, 0) = γ₀(t)`, `h(t, 1) = γ₁(t)`, `h(0, s) = h(1, s)` (Definition
  4.3.1, p. 67); `γ ∼_G 0` (Definition 4.3.6, p. 70); Cauchy's theorem for
  homotopic paths (Theorem 4.3.4, p. 68), of which Beck says on p. 69 that
  the full proof is beyond the book and proves a case with extra smoothness;
  the inside of a simple closed path, by the Jordan curve theorem, which the
  book assumes (p. 73); positive orientation (Definition 4.4.4, p. 73).

**What is missing.** Three notions, none in Quince and none in a row:

1. Homotopy of closed paths in a subset of `C`, and Cauchy's theorem for it.
   `git grep -i homotop` over `theories/Complex`, `Topology` and `Analysis`
   finds only file headers: six under `Complex/` that say Beck uses homotopic
   paths and the file does not, and one in `Analysis/RadialIntegral` about
   the homotopy operator of the Poincaré lemma, which is a different thing.
   `CCircleRadius` proves the one case used so far, two circles in an
   annulus, by differentiating under the integral.
2. The inside of a simple closed path. Beck assumes the Jordan curve theorem.
3. Positive orientation, which Beck defines by "its inside is on the left".

This hint does not propose homotopy. The forms below avoid all three.

- F3. On a circle, with the singularities a set and not a list: if the
  singular set has no accumulation point in the disc of radius `R0` and
  misses the circle of radius `r < R0`, then finitely many of its points are
  inside the circle and the integral is `2πi` times the sum of their
  residues. Singularities between the circle and the edge of the disc are
  allowed. This is F1 for `γ` a circle, finiteness included.
- F4. Along any closed piecewise C¹ path in a disc that avoids a list of
  distinct singularities: `∫_γ f = Σ_p res(p) · ∫_γ dz / (z - p)`. For a
  positively oriented simple closed path, `∫_γ dz / (z - p)` is `2πi` for
  `p` inside and `0` for `p` outside, which is F1's formula; F4 states the
  integral instead of assuming those two facts. Singularities the path does
  not wind around are allowed and contribute `0`.
- F2 on a circle is Laurent series (a2) L6, `laurent_integral`. With
  `IsResidue`, which is the integral around small circles, it says the
  residue at `c` is the coefficient `b 0` of any Laurent series on a
  punctured disc about `c`.

**Route.**

1. F3 (L1, L2). The points of the set in a closed disc of radius between
   `r` and `R0` lie in a finite list, by `Cdisc_cover` with one ball about
   each point of the closed disc that holds at most that point of the set;
   this is `zeros_finite`'s argument. `radius_gap` gives a radius `r' > r`
   with no listed point of modulus in `(r, r')`, and the hypothesis `hcirc`
   excludes the circle itself. Filter the list by membership and modulus
   (`ExcludedMiddle`), remove repetitions, and apply
   `residue_theorem_circle` on the disc of radius `r'`.
2. F4 (L3–L5). `IsPrincipalPart p P a` records the integrals of `P` around
   circles only. Add what `principal_series` proves on the way and does not
   export: `P z - a / (z - p)` is a derivative off `p` (L3, L4). Then
   `∫_γ P = a · ∫_γ dz / (z - p)` for any closed path off `p`, by
   `path_integral_primitive_closed`. The induction of `residue_aux` goes
   through with circles replaced by `γ`: take the singularities away one at
   a time with `pole_removed`, and finish with `cauchy_disc`.

**Lemmas in build order.**

L1. A set with no accumulation point in a disc has finitely many points in
a smaller closed disc. In a section with `` `{Funext} ``, and
`` `{ExcludedMiddle} `` on each lemma that uses it, as are L2–L5.

```coq
Definition Cdiscrete_in (c : C) (R0 : R) (S : C -> HProp) : Type
  := forall z, Cdisc c R0 z
     -> merely {rho : R & ((0 < rho) * (forall w, S w -> Cmod (w - z) < rho -> w = z))%type}.

Theorem singularities_finite (c : C) (R0 r : R) (hrR : r < R0) (S : C -> HProp)
  (hS : Cdiscrete_in c R0 S)
  : merely {L : list C & forall z, Cmod (z - c) ≤ r -> S z -> merely (InList z L)}.
```

L2. F3.

```coq
Theorem residue_theorem_circle_isolated (f f' : C -> C) (c : C) (R0 r : R) (hr : 0 < r)
  (hrR : r < R0) (S : C -> HProp) (hS : Cdiscrete_in c R0 S)
  (hf : forall z, Cdisc c R0 z -> (S z -> Empty) -> C_derivable_pt_lim f z (f' z))
  (hcirc : forall z, Cmod (z - c) = r -> S z -> Empty)
  (res : C -> C) (hres : forall p, S p -> Cmod (p - c) < r -> IsResidue f p (res p))
  : merely {ps : list C & (list_nodup ps
       * (forall p, InList p ps -> S p * (Cmod (p - c) < r))
       * (forall p, S p -> Cmod (p - c) < r -> InList p ps)
       * has_path_integral f (Ccircle c r) (Ccircle' r) 0 (2 * pi)
           (C_of_R (2 * pi) * Ci * fold_right (fun p s => res p + s) 0 ps)%hierarchy)%type}.
```

L3. Past its first term a principal part is a derivative off its point.

```coq
Definition IsPrincipalPrimitive (p : C) (P : C -> C) (a : C) : Type
  := {Q : C -> C & forall z, z <> p -> C_derivable_pt_lim Q z (P z - a / (z - p))}.

Example isprincipalprimitive_inv (p : C) : IsPrincipalPrimitive p (fun z => / (z - p)) 1.
```

L4. `isolated_split` with that added.

```coq
Theorem isolated_split_primitive (f : C -> C) (p : C) (rho : R) (prho : 0 < rho)
  (hf : forall z, Cdisc p rho z -> z <> p -> {l : C & C_derivable_pt_lim f z l})
  : {P : C -> C & {a : C & {h : C -> C & {s : R & ((0 < s)
      * IsPrincipalPart p P a * IsPrincipalPrimitive p P a
      * (forall z, Cdisc p s z -> {l : C & C_derivable_pt_lim h z l})
      * (forall z, Cdisc p s z -> z <> p -> (f z = P z + h z)%hierarchy))%type}}}}.
```

L5. F4.

```coq
Theorem residue_theorem_path (f f' : C -> C) (c : C) (R0 : R) (ps : list C) (res wind : C -> C)
  (hd : list_nodup ps) (hin : forall p, InList p ps -> Cdisc c R0 p)
  (hf : forall z, Cdisc c R0 z -> (forall p, InList p ps -> z <> p)
        -> C_derivable_pt_lim f z (f' z))
  (hres : forall p, InList p ps -> IsResidue f p (res p))
  (g g' : R -> C) (a b : R) (ts : list R) (hg : IsPiecewiseC1 g g' a ts b) (hcl : g b = g a)
  (hgin : forall t, a ≤ t -> t ≤ b -> Cdisc c R0 (g t))
  (hoff : forall t p, a ≤ t -> t ≤ b -> InList p ps -> g t <> p)
  (hw : forall p, InList p ps -> has_path_integral (fun z => / (z - p)) g g' a b (wind p))
  : has_path_integral f g g' a b (fold_right (fun p s => res p * wind p + s) 0 ps).
```

Tests done by hand. L5 with `γ` the circle `Ccircle c r` and every `p`
inside: `wind p = 2πi` by `winding_circle`, and the value is
`residue_theorem_circle`'s with the factor moved inside the sum. With a `p`
outside the circle, `Ccircle_inv_outside` gives `wind p = 0`. L3's example:
`P z = 1 / (z - p)` and `a = 1` leave `0`, with primitive the zero map.
`residue_theorem_circle` needs distinct singularities, since a repeated one
counts twice; L2 and L5 keep `list_nodup`.

**Already in Quince.**

- `Complex/CResidueTheorem`: `residue_theorem_circle`, `residue_aux`,
  `list_isolated`.
- `Complex/CResidue`: `IsResidue`, `IsPole`, `residue_coefficient`,
  `Ccircle_integral_disc`.
- `Complex/CPrincipalPart`: `IsPrincipalPart`, `isprincipalpart_power`,
  `Cinv_npow_primitive`, `pole_split`; `Complex/CPrincipalSeries`:
  `principal_series`; `Complex/CIsolatedSplit`: `isolated_split`,
  `split_residue`, `isolated_has_residue`; `Complex/CPoleRemoved`:
  `pole_removed`, `pole_removed_at_deriv`, `pole_removed_off_deriv`,
  `pole_removed_residue`.
- `Complex/CDiscPrimitive.cauchy_disc`: the integral round every closed
  piecewise C¹ path in a disc is zero.
  `Complex/CPathPrimitive.path_integral_primitive_closed`.
- `Complex/CDiscCompact.Cdisc_cover`; `Complex/CZerosFactor`: `radius_gap`,
  `zeros_finite`; `Complex/CWinding`: `winding_circle`;
  `Complex/CLaurent.Ccircle_inv_outside`.
- `Complex/CPath.IsPiecewiseC1`; `Combinatorics/ListNoDup.list_nodup`.

**Obstacles.**

- The path form of F1 and F2 is blocked on homotopy of paths, the Jordan
  curve theorem and orientation. The first could be a row of section 25
  (Beck's own proof of Theorem 4.3.4 is partial); the second is a far
  target of topology. Neither is proposed here.
- F4 is on a disc because `cauchy_disc` is. When the star-shaped rows land,
  the same proof gives F4 on a star-shaped open set, from `cauchy_star` of
  the hint for "Cauchy's theorem for a disc (a3)".
- L2's set is `C -> HProp`, so that `ExcludedMiddle` decides membership when
  the list is filtered.
- `residue_theorem_circle`'s proof uses `IsPrincipalPart`'s two circle
  clauses; L4 keeps both and adds the primitive, so no present proof changes.
- `Funext` is in the section because `CDiscCompact`'s section, which holds
  `Cdisc_cover`, has it.

**Split.**

- (b2.1) F3: L1, L2. Beck, Theorem 9.2.2 (p. 144), Exercise 9.4.22
  (p. 152). Ready.
- (b2.2) F4: L3–L5. Beck, Theorem 9.2.2 (p. 144). Ready.
- (b2.3) F1 and F2 along a simple closed path homotopic to `0`. Beck,
  Definitions 4.3.1 (p. 67), 4.3.6 (p. 70), 4.4.4 (p. 73), Theorem 4.3.4
  (p. 68), Corollary 8.3.9 (p. 131), Theorem 9.2.2 (p. 144). Blocked: far
  target.

**Faults in the source.** Corollary 8.3.9 omits "positively oriented"; see
Laurent series (a2). A gap, not a fault: the proof of Theorem 9.2.2
describes Figure 9.2.3 and does not construct the subdivision of `γ` or the
homotopies to the small circles. Read on the rendered p. 144.

**Checked against.** Beck, edition 1.6, pp. 131, 144 (rendered pages), pp.
67–70, 73, 152 (page text). The Quince declarations named were found by `git
grep` at `2c4ebfcd`, and the statements typecheck there, with their proofs
`Admitted` unless a proof is shown, in a scratch file outside the
repository.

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
(* `{ExcludedMiddle} on each declaration that uses it *)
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

## Laurent series (c3)

Laurent series (c1) and (c2) landed as `Complex/CArgument`, `CRouche` and
`CZerosFactor`: the argument principle on a circle for a function with no
poles (`argument_principle_circle`, `zero_count_integral`), and Rouché's
theorem on a circle (`rouche_integral`, `rouche_circle`). This row is the
poles, and paths other than circles.

**Statements.** Beck et al., edition 1.6.

- F1. Theorem 9.3.2 (p. 148): for `f` meromorphic in a region `G`
  (holomorphic except for poles, Definition 9.3.1, p. 148) and `γ` a
  positively oriented, simple, closed, piecewise smooth path that does not
  pass through any zero or pole of `f`, with `γ ∼_G 0`,
  `(1/2πi) ∫_γ f'/f = Z(f, γ) - P(f, γ)`: the zeros inside `γ` counted
  according to multiplicity, less the poles inside `γ` counted according to
  order. The proof (p. 148) writes
  `f'/f = Σ nⱼ/(z - zⱼ) - Σ mₖ/(z - pₖ) + g'/g` by (9.1) and (9.2) (p. 147),
  with `g` holomorphic and never zero; (9.2) is Exercise 9.4.18 (p. 152).
- F2. Theorem 9.3.3 (p. 149), Rouché: for `f` and `g` holomorphic in a
  region `G` and `γ` as above with `|f(z)| > |g(z)|` for all `z ∈ γ`,
  `Z(f + g, γ) = Z(f, γ)`.

The path forms are blocked as Laurent series (b2) is, on homotopy, the
inside of a path and orientation. What is ready:

- F1 on a circle, with poles (L3–L5).
- F3. Rouché's equality of integrals along any closed piecewise C¹ path:
  `|g| < |f|` on the path gives `∫_γ (f + g)'/(f + g) = ∫_γ f'/f` (L6). No
  disc, no region and no homotopy enter.
- F4. The argument principle along a closed piecewise C¹ path in a disc:
  `∫_γ f'/f = Σ_{zeros} ∫_γ dz/(z - a) - Σ_{poles} ∫_γ dz/(z - p)`, zeros and
  poles listed with repetition (L7). For a positively oriented simple closed
  path each integral is `2πi` or `0`, which is F1.

**Route.**

1. F1 for a given factorization (L3). Beck's proof is complete for this
   step and a session can follow it: with `f = (Π (z - aⱼ)) / (Π (z - pₖ)) g`
   off the poles, `f'/f` on the circle is
   `zero_poly_deriv zs / zero_poly_fun zs - zero_poly_deriv ps /
   zero_poly_fun ps + g'/g`, by `log_deriv_mult` twice; `zero_poly_log`
   integrates the first two and `Ccircle_integral_disc` the third. It is
   `argument_principle_circle`'s proof with one more term.
2. The factorization exists (L4). Multiply `f` by `Π (z - p)^{ord p}` and
   fill in the values at the poles, as `pole_removed` fills in one value:
   the product `F` is holomorphic on the disc, and not zero at the poles,
   since each pole has exact order (L1). `zeros_factor` factors `F`, and
   its zeros are not poles. `zero_poly_npow` turns the powers into a list
   with repetition.
3. F3 (L6). `rouche_integral`'s proof integrates the derivative of
   `L (1 + g/f)` along the circle, with `L` the primitive of `1 / w` on the
   disc about `1` (`log_primitive`, `rouche_point`). It uses the circle only
   as a closed piecewise C¹ path, so the same proof runs along any such
   path, by `path_integral_primitive_closed`.
4. F4 (L7): step 1 with the circle replaced by `γ`; `cauchy_disc`
   integrates `g'/g`, and the integrals of `1 / (z - a)` are the
   hypotheses.

**Lemmas in build order.**

L1. A pole of exact order `m`: `IsPole` with `g p ≠ 0`.

```coq
Definition IsPoleOrder (f : C -> C) (p : C) (m : nat) : Type
  := {g : C -> C & {g' : C -> C & {rho : R & ((0 < rho) * holomorphic_on (Cdisc p rho) g g'
       * (g p <> 0)
       * (forall z, Cdisc p rho z -> z <> p -> f z = g z / npow (z - p) m))%type}}}.
```

L2. `f` has `n` zeros and `m` poles inside the circle, counted by
repetition, and no zero that is a pole.

```coq
Definition IsZeroPoleCount (f : C -> C) (c : C) (r : R) (n m : nat) : Type
  := merely {zs : list C & {ps : list C & {r' : R & {g : C -> C & {g' : C -> C &
       ((r < r') * (length zs = n) * (length ps = m)
        * (forall a, InList a zs -> Cmod (a - c) < r)
        * (forall p, InList p ps -> Cmod (p - c) < r)
        * (forall a, InList a zs -> InList a ps -> Empty)
        * holomorphic_on (Cdisc c r') g g' * (forall z, Cdisc c r' z -> g z <> 0)
        * (forall z, Cdisc c r' z -> (forall p, InList p ps -> z <> p)
           -> f z = (zero_poly_fun zs z / zero_poly_fun ps z * g z)%hierarchy))%type}}}}}.
```

L3. F1 on a circle for a given factorization. In a section with
`` `{Funext} ``, and `` `{ExcludedMiddle} `` on each lemma that uses it, as are L4–L7.

```coq
Theorem argument_principle_poles (g g' : C -> C) (c : C) (R0 r : R) (hr : 0 < r) (hrR : r < R0)
  (hg : holomorphic_on (Cdisc c R0) g g') (hg0 : forall z, Cdisc c R0 z -> g z <> 0)
  (zs ps : list C) (hzs : forall a, InList a zs -> Cmod (a - c) < r)
  (hps : forall p, InList p ps -> Cmod (p - c) < r) (f f' : C -> C)
  (hf : forall z, Cdisc c R0 z -> (forall p, InList p ps -> z <> p)
        -> f z = zero_poly_fun zs z / zero_poly_fun ps z * g z)
  (hf' : forall z, Cdisc c R0 z -> (forall p, InList p ps -> z <> p)
         -> C_derivable_pt_lim f z (f' z))
  : has_path_integral (fun z => f' z / f z) (Ccircle c r) (Ccircle' r) 0 (2 * pi)
      (C_of_R (2 * pi) * Ci * (C_of_R (INR (length zs)) - C_of_R (INR (length ps)))).
```

L4. The factorization exists for a function with a list of poles of given
orders inside the circle and no zero on it.

```coq
Theorem zeros_poles_factor (f f' : C -> C) (c : C) (R0 r : R) (hr : 0 < r) (hrR : r < R0)
  (ps : list C) (ord : C -> nat) (hd : list_nodup ps)
  (hin : forall p, InList p ps -> Cmod (p - c) < r)
  (hf : forall z, Cdisc c R0 z -> (forall p, InList p ps -> z <> p)
        -> C_derivable_pt_lim f z (f' z))
  (hpole : forall p, InList p ps -> IsPoleOrder f p (ord p))
  (hcirc : forall z, Cmod (z - c) = r -> f z <> 0)
  : merely {n : nat
      & IsZeroPoleCount f c r n (fold_right (fun p s => nat_add (ord p) s) 0%nat ps)}.
```

L5. F1 on a circle: the integral of `f'/f` is `2πi (n - m)`.

```coq
Theorem zero_pole_count_integral (f f' : C -> C) (c : C) (R0 r : R) (hr : 0 < r)
  (hrR : r < R0) (ps : list C) (hps : forall p, InList p ps -> Cmod (p - c) < r)
  (hf : forall z, Cdisc c R0 z -> (forall p, InList p ps -> z <> p)
        -> C_derivable_pt_lim f z (f' z))
  (n m : nat) (hn : IsZeroPoleCount f c r n m)
  : merely (has_path_integral (fun z => f' z / f z) (Ccircle c r) (Ccircle' r) 0 (2 * pi)
              (C_of_R (2 * pi) * Ci * (C_of_R (INR n) - C_of_R (INR m)))).
```

L6. F3.

```coq
Theorem rouche_integral_path (f f' g g' : C -> C) (ga ga' : R -> C) (a b : R) (ts : list R)
  (hga : IsPiecewiseC1 ga ga' a ts b) (hcl : ga b = ga a)
  (hf : forall t, a ≤ t -> t ≤ b -> C_derivable_pt_lim f (ga t) (f' (ga t)))
  (hg : forall t, a ≤ t -> t ≤ b -> C_derivable_pt_lim g (ga t) (g' (ga t)))
  (cf : forall t, a ≤ t -> t ≤ b -> C_continuous_at f' (ga t))
  (cg : forall t, a ≤ t -> t ≤ b -> C_continuous_at g' (ga t))
  (hlt : forall t, a ≤ t -> t ≤ b -> Cmod (g (ga t)) < Cmod (f (ga t))) (I : C)
  (hI : has_path_integral (fun z => f' z / f z) ga ga' a b I)
  : has_path_integral (fun z => (f' z + g' z) / (f z + g z)) ga ga' a b I.
```

L7. F4.

```coq
Theorem argument_principle_path (g g' : C -> C) (c : C) (R0 : R)
  (hg : holomorphic_on (Cdisc c R0) g g') (hg0 : forall z, Cdisc c R0 z -> g z <> 0)
  (zs ps : list C) (f f' : C -> C)
  (hf : forall z, Cdisc c R0 z -> (forall p, InList p ps -> z <> p)
        -> f z = zero_poly_fun zs z / zero_poly_fun ps z * g z)
  (hf' : forall z, Cdisc c R0 z -> (forall p, InList p ps -> z <> p)
         -> C_derivable_pt_lim f z (f' z))
  (ga ga' : R -> C) (a b : R) (ts : list R) (hga : IsPiecewiseC1 ga ga' a ts b)
  (hcl : ga b = ga a) (hin : forall t, a ≤ t -> t ≤ b -> Cdisc c R0 (ga t))
  (hoffz : forall t q, a ≤ t -> t ≤ b -> InList q zs -> ga t <> q)
  (hoffp : forall t q, a ≤ t -> t ≤ b -> InList q ps -> ga t <> q)
  (wind : C -> C)
  (hwz : forall q, InList q zs -> has_path_integral (fun z => / (z - q)) ga ga' a b (wind q))
  (hwp : forall q, InList q ps -> has_path_integral (fun z => / (z - q)) ga ga' a b (wind q))
  : has_path_integral (fun z => f' z / f z) ga ga' a b
      (fold_right (fun q s => wind q + s) 0 zs - fold_right (fun q s => wind q + s) 0 ps).
```

L8. `1 / (z - c)` has no zero and one pole inside the unit circle about
`c`.

```coq
Example zero_pole_count_inv (c : C) : IsZeroPoleCount (fun z => / (z - c)) c 1 0 1.
```

Tests done by hand. L3 for `f = 1 / (z - c)`, with `zs = nil`,
`ps = c :: nil`, `g = 1`: `f'/f = -1 / (z - c)`, whose integral is `-2πi`,
which is `2πi (0 - 1)`. L8 is the same factorization with `r' = 2`. L7 with
`γ` a circle and all points inside gives L3's value. L6 with `γ` a circle is
`rouche_integral`.

**Already in Quince.**

- `Complex/CArgument`: `zero_poly_fun`, `zero_poly_deriv`,
  `zero_poly_derivable`, `zero_poly_neq`, `log_deriv_mult`, `zero_poly_log`,
  `argument_principle_circle`, `winding_count_inj`, `Ccircle_integral_ext`.
- `Complex/CRouche`: `log_primitive`, `rouche_ratio`, `rouche_nonzero`,
  `rouche_point`, `rouche_algebra`, `rouche_integral`.
- `Complex/CZerosFactor`: `IsZeroCount`, `zeros_factor`, `zero_poly_npow`,
  `zero_count_integral`, `rouche_circle`; `Complex/CZeroOrder.zero_order`.
- `Complex/CResidue`: `IsPole` (no condition `g p ≠ 0`, so no order),
  `Ccircle_integral_disc`; `Complex/CPoleRemoved.pole_removed`.
- `Complex/CDiscPrimitive.cauchy_disc`;
  `Complex/CPathPrimitive.path_integral_primitive_closed`;
  `Complex/CAnalyticDeriv.holomorphic_deriv_holomorphic`.

**Obstacles.**

- The row says "over (c1), (c2), (b2)". L1–L7 do not use (b2): the argument
  principle integrates `1 / (z - a)` and `g'/g` directly, with no residue.
  Only the blocked path form shares (b2)'s missing notions.
- `Z - P` is a difference of naturals, written
  `C_of_R (INR n) - C_of_R (INR m)`. `IsZeroPoleCount` asks that no zero be
  a pole, so that `n` and `m` are Beck's counts and not only their
  difference; L5 determines the difference, as `zero_count_unique`
  determines `n` when there are no poles. That `n` and `m` are each
  determined is not stated here.
- Beck's Rouché is for holomorphic `f` and `g`. L6 asks only derivatives at
  the path's points and continuity of `f'` and `g'` there, which
  `holomorphic_deriv_holomorphic` gives on an open set.
- L4's sum of orders is written with `nat_add`: under `hierarchy_scope`,
  `(ord p + s)%nat` failed here with `Could not find an instance for
  "Operations.Plus nat"` (`docs/process/pitfalls/notations.md`, the entry on
  `Plus nat`).
- L5 asks that the list `ps`, off which `f'` is the derivative of `f`, lie
  inside the circle (`hps`), so that `f'` is the derivative at every point
  of the circle.
- `ExcludedMiddle` throughout; `Funext` because `CZerosFactor`'s section,
  which holds `zeros_factor`, has it.

**Split.**

- (c3.1) Poles on a circle for a given factorization: L1–L3, L5, L8. Beck,
  Definition 9.3.1 and Theorem 9.3.2 (p. 148), equations (9.1), (9.2)
  (p. 147). Ready.
- (c3.2) The factorization: L4. Beck, the proof of Theorem 9.3.2 (p. 148),
  Exercise 9.4.18 (p. 152). Ready.
- (c3.3) Closed paths: L6, L7. Beck, Theorems 9.3.2 and 9.3.3
  (pp. 148–149). Ready.
- (c3.4) Both theorems along a simple closed path homotopic to `0`, with
  counts of the zeros inside. Blocked with Laurent series (b2.3): far
  target.

**Faults in the source.** None found. The proof of Theorem 9.3.2 leaves the
finiteness of the zeros and poles inside `γ` to the reader (p. 148), as
`CZerosFactor`'s header already records.

**Checked against.** Beck, edition 1.6, pp. 147–149 (rendered pages), p. 152
(page text). The Quince declarations named were found by `git grep` at
`2c4ebfcd`, and the statements typecheck there, with their proofs `Admitted`
unless a proof is shown, in a scratch file outside the repository.
