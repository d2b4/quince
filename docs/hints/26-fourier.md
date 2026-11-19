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

## Fourier series (a1b)

A short section: Axler's proof (p. 242) is complete and a
session can follow it. What follows is the statement, the reason the present
`bessel` cannot be reused, and the typechecked forms.

**Statements.**

- F1. Axler 8.57 (Bessel's inequality), p. 241: if `{e_k}_{k∈Γ}` is an
  orthonormal family in an inner product space `V` and `f ∈ V`, then
  `Σ_{k∈Γ} |⟨f, e_k⟩|² ≤ ‖f‖²`.
- The definitions F1 uses are on other pages. 8.50, p. 237: a family is
  orthonormal if `⟨e_j, e_k⟩` is `0` for `j ≠ k` and `1` for `j = k`. 8.53,
  p. 239: the unordered sum `Σ_{k∈Γ} f_k` converges to `g` if for every
  `ε > 0` there is a finite `Ω ⊆ Γ` with `‖g − Σ_{j∈Ω′} f_j‖ < ε` for all
  finite `Ω′` with `Ω ⊆ Ω′ ⊆ Γ`. The remark after 8.53, p. 239 (a list of
  exercise results, not proved there): for `a_k ≥ 0` the unordered sum
  converges if and only if the supremum of the finite sums `Σ_{j∈Ω} a_j` is
  finite, and then equals that supremum.

Departures from the source, all on purpose. (D1) Quince's `IsInnerProduct` is
a real, symmetric inner product over an ordered field, so `|⟨f, e_k⟩|²` is
the square `ip v (e k) * ip v (e k)`. (D2) F1 is stated twice: for every
finite subfamily (L7), over any ordered field; and over `R` as a least upper
bound of the finite sums (L10), which is the unordered sum by the remark
after 8.53. The `ε` form of 8.53 is not stated. (D3) A finite subset `Ω` of
`Γ` is an injection `i : Fin n -> I`, so `I` needs no decidable equality.

**Route.** Following Axler's proof of 8.57, p. 242, which takes a finite
`Ω ⊆ Γ`, splits `f` into `Σ_{j∈Ω} ⟨f, e_j⟩ e_j` and an orthogonal rest, and
applies the Pythagorean Theorem (his 8.9, p. 217) and 8.52 (p. 238).

1. Define an orthonormal family over any index type (L1), with the present
   sequence form as a case (L2) and reindexing along an injection (L3).
2. Prove the residual identity for a family indexed by `Fin n` (L4, L5), by
   induction on `n` through `sum_fin`, as `Orthonormal`'s
   `ortho_combo_residual` does for a prefix of a sequence. L6 follows from
   `inner_self_nonneg`.
3. L7 is L6 along L3. This is F1 on each finite subfamily.
4. Over `R`: the finite sums form an inhabited set (L8) bounded by `ip v v`
   (L9, from L7), so `completeness` gives the least upper bound, and it is at
   most `ip v v` because `ip v v` is an upper bound (L10).

**Lemmas in build order.** L1 to L7 sit in a section with
`{F : Type} `{IsOrderedField F} {V : Type} `{Plus V, Zero V, Neg V, Scalar F V} (ip : V -> V -> F) `{!IsInnerProduct V ip}`,
as `LinearAlgebra/Orthonormal` does.

L1. Orthonormal family over an index type; L2, the sequence form is a case;
L3, reindexing along an injection (both proved in a scratch file in a few
lines).

```coq
Definition orthonormal_family {I : Type} (e : I -> V) : Type
  := prod (forall k : I, ip (e k) (e k) = 1)
          (forall j k : I, j <> k -> ip (e j) (e k) = 0).

Lemma orthonormal_family_of_seq (e : nat -> V) (he : orthonormal ip e)
  : orthonormal_family e.

Lemma orthonormal_family_inj {I J : Type} (e : I -> V) (he : orthonormal_family e)
  (i : J -> I) (hi : forall a b : J, i a = i b -> a = b)
  : orthonormal_family (fun a => e (i a)).
```

L4. `⟨Σ_k a_k e_k, u⟩ = Σ_k a_k ⟨e_k, u⟩` over `Fin n`. L5.
`‖v − Σ_k ⟨v, e_k⟩ e_k‖² = ‖v‖² − Σ_k ⟨v, e_k⟩²`. L6. Bessel over `Fin n`.

```coq
Lemma inner_sum_fin_l (n : nat) (e : Fin n -> V) (a : Fin n -> F) (u : V)
  : ip (sum_fin n (fun k => scalar (a k) (e k))) u = sum_fin n (fun k => a k * ip (e k) u).

Lemma ortho_fin_residual (n : nat) (e : Fin n -> V) (he : orthonormal_family e) (v : V)
  : ip (v - sum_fin n (fun k => scalar (ip v (e k)) (e k)))
       (v - sum_fin n (fun k => scalar (ip v (e k)) (e k)))
    = ip v v - sum_fin n (fun k => ip v (e k) * ip v (e k)).

Theorem bessel_fin (n : nat) (e : Fin n -> V) (he : orthonormal_family e) (v : V)
  : sum_fin n (fun k => ip v (e k) * ip v (e k)) ≤ ip v v.
```

L7. F1 on a finite subfamily, with its proof, and a test: the present
sequence form is L7 at `fin_to_nat`.

```coq
Corollary bessel_family {I : Type} (e : I -> V) (he : orthonormal_family e)
  (n : nat) (i : Fin n -> I) (hi : forall a b : Fin n, i a = i b -> a = b) (v : V)
  : sum_fin n (fun a => ip v (e (i a)) * ip v (e (i a))) ≤ ip v v.
Proof. exact (bessel_fin n _ (orthonormal_family_inj e he i hi) v). Qed.

Example bessel_of_family (e : nat -> V) (he : orthonormal ip e) (v : V) (n : nat)
  (hi : forall a b : Fin n, fin_to_nat a = fin_to_nat b -> a = b)
  : sum_range (fun k => ip v (e k) * ip v (e k)) n ≤ ip v v.
Proof.
  refine (transport (fun w => w ≤ ip v v) (sum_fin_range _ n) _).
  exact (bessel_family e (orthonormal_family_of_seq e he) n fin_to_nat hi v).
Qed.
```

L8 to L10 are over `R`, in a section with
`{V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R) `{!IsInnerProduct V ip}`.

L8. The set of finite partial sums of a real family, and its inhabitant `0`
(the empty subfamily; proved in a scratch file).

```coq
Definition family_sums {I : Type} (a : I -> R) : R -> HProp
  := fun s => Build_HProp (merely {n : nat & {i : Fin n -> I
       & prod (forall j k : Fin n, i j = i k -> j = k)
              (s = sum_fin n (fun j => a (i j)))}}).

Lemma family_sums_inhabited {I : Type} (a : I -> R) : merely {s : R & family_sums a s}.
Proof.
  refine (tr (0; tr (0%nat; (Empty_rec; (fun j => Empty_rec j, idpath))))).
Qed.
```

L9. `‖v‖²` bounds every finite sum. L10. F1: the least upper bound exists
and is at most `‖v‖²`.

```coq
Lemma bessel_family_bound {I : Type} (e : I -> V) (he : orthonormal_family ip e) (v : V)
  : is_upper_bound (family_sums (fun k => ip v (e k) * ip v (e k))) (ip v v).

Theorem bessel_family_sum {I : Type} (e : I -> V) (he : orthonormal_family ip e) (v : V)
  : {s : R & prod (is_lub (family_sums (fun k => ip v (e k) * ip v (e k))) s) (s ≤ ip v v)}.
```

**Already in Quince.** `LinearAlgebra/Orthonormal`: `orthonormal` (a sequence
`e : nat -> V` with `ip (e m) (e n) = if dec (m = n) then 1 else 0`),
`ortho_combo`, `inner_combo_r`, `inner_combo_self`, `ortho_combo_residual`,
`ortho_partial_residual` and `bessel`, which sums the first `n` terms of a
sequence. They cannot be applied to a finite subfamily of an `I`-indexed
family, since a subfamily is not a prefix of a total orthonormal sequence;
the proofs are the model for L4 and L5. `LinearAlgebra/InnerProduct`:
`IsInnerProduct` with fields `inner_sym`, `inner_plus_l`, `inner_scalar_l`,
`inner_self_nonneg`, and `inner_plus_r`, `inner_scalar_r`, `inner_zero_l`,
`inner_neg_l`. `Combinatorics/ListSum`: `sum_fin`, `sum_fin_ext`,
`sum_fin_range`, `sum_fin_hom` (use it with `fun w => ip w u` for L4).
`Combinatorics/FiniteSum`: `sum_fin_plus`, `sum_fin_zero`, `sum_fin_single`
(a sum with one non-zero term, for `⟨Σ_j a_j e_j, e_k⟩ = a_k`).
`Algebra/PairSums`: `fin_to_nat_inj`, which discharges the hypothesis of the
test. `Reals/Completeness`: `completeness`, `bound`, `is_upper_bound`,
`is_lub`. Quince has no unordered sum and no sum over an arbitrary index
set; `git grep` finds neither in `theories/`. L8 is the least that F1 needs.

**Obstacles.** None classical: L1 to L9 need no excluded middle, and L10
uses only the `completeness` axiom of `Reals/Completeness`, which returns the
least upper bound untruncated. `family_sums` truncates the witness so that it
is an `HProp`-valued predicate, as `completeness` wants; `ip v v` being an
upper bound is a proposition, so the truncation is stripped in L9.
`LinearAlgebra/` may import `Combinatorics/` and `Reals/`
(`docs/standards/imports-and-layers.md`).

**Split.** One session.

- (a1b): L1 to L10, in `LinearAlgebra/OrthonormalFamily.v` (L1 to L7) and
  `LinearAlgebra/BesselFamily.v` (L8 to L10). Axler 8.50 (p. 237), 8.53 and
  the remark after it (p. 239), 8.57 (p. 241), proof p. 242.

**Faults in the source.** None found. The remark after 8.53 that D2 leans on
is left to Axler's exercises; it is not used in any proof here, only to read
L10 as the unordered sum.

**Checked against.** Axler, pp. 237, 239, 241–242 (rendered pages), pp. 217,
238 (page text). The Quince declarations named were found by `git grep` at
`2c4ebfcd`, and the statements typecheck there, with their proofs `Admitted`
unless the hint says a proof compiled, in a scratch file outside the
repository.

## Fourier series (b4)

"The notes" are MIT OpenCourseWare 18.102, *Introduction to Functional Analysis*, Spring 2021 (lecturer C. Rodriguez, notes by A. Lin), the complete lecture notes; their printed page is the PDF page.

**Statements.**

- F1. Axler 11.6, p. 341: `{zⁿ}_{n∈Z}` is an orthonormal family in
  `L²(∂D)`. The measure `σ` is Lebesgue measure on `(−π, π]` carried to
  `∂D` and normalised so that `σ(∂D) = 1` (11.4, p. 341), so
  `⟨f, g⟩ = ∫_{−π}^{π} f(e^{it}) conj(g(e^{it})) dt / 2π`.
- F2. Axler 11.7, p. 342: for `f ∈ L¹(∂D)` and `n ∈ Z`,
  `f̂(n) = ∫_{∂D} f(z) conj(zⁿ) dσ(z) = ∫_{−π}^{π} f(e^{it}) e^{−int} dt / 2π`.
  Lebl, p. 194 (unnumbered, section 11.8): for an integrable
  `f : [−π, π] → C`, `c_n := (1/2π) ∫_{−π}^{π} f(x) e^{−inx} dx`, and the
  symmetric partial sums `s_N(f; x) := Σ_{n=−N}^{N} c_n e^{inx}`.
- F3. Axler 11.10 (Riemann–Lebesgue Lemma), p. 344: if `f ∈ L¹(∂D)`, then
  `lim_{n→±∞} f̂(n) = 0`.
- F4. Axler 11.30, p. 355: `{zⁿ}_{n∈Z}` is an orthonormal basis of
  `L²(∂D)`. By 8.61, p. 244, that means the closure of its span is all of
  `L²(∂D)`. Axler 11.31, p. 356, draws the consequence: for `f ∈ L²(∂D)`,
  `f = Σ_{n=−∞}^{∞} f̂(n) zⁿ` with convergence in the norm of `L²(∂D)`.
- F5. Lebl, Theorem 11.8.13 (Parseval), p. 204: for `2π`-periodic `f`, `g`,
  Riemann integrable on `[−π, π]`, with coefficients `c_n` and `d_n`:
  (a) `lim_{N→∞} ‖f − s_N(f)‖₂² = lim_{N→∞} (1/2π) ∫_{−π}^{π} |f(x) − s_N(f; x)|² dx = 0`;
  (b) `⟨f, g⟩ = (1/2π) ∫_{−π}^{π} f(x) conj(g(x)) dx = Σ_{n=−∞}^{∞} c_n conj(d_n)`;
  (c) `‖f‖₂² = (1/2π) ∫_{−π}^{π} |f(x)|² dx = Σ_{n=−∞}^{∞} |c_n|²`.
- F6. The notes, Proposition 173, p. 83: for all `f ∈ L²([−π, π])`,
  `σ_N f(x) = ∫_{−π}^{π} K_N(x − t) f(t) dt`, where `σ_N f` is the mean
  `(1/(N+1)) Σ_{k=0}^{N} S_k f` (Definition 171, p. 81), `S_N f(x) =
  Σ_{n=−N}^{N} f̂(n) e^{inx}` with `f̂(n) = (1/2π) ∫_{−π}^{π} f(t) e^{−int} dt`
  (p. 83), and `K_N` is the Fejér kernel. Proposition 170, p. 81, is the same
  for `S_N f` and the Dirichlet kernel `D_N`.
- F7. The notes, Proposition 176, p. 87: for all `f ∈ L²([−π, π])`,
  `‖σ_N f‖₂ ≤ ‖f‖₂`.
- F8. The notes, Theorem 177, p. 87: for all `f ∈ L²`, `‖σ_N f − f‖₂ → 0`
  as `N → ∞`; therefore, if `f̂(n) = 0` for all `n`, then `f = 0`.

Departures from the sources, all on purpose; each form below is the source's
only up to them.

- (D1) The index set is `nat`, not `Z`, through the enumeration the real
  system already uses (`trig_half`): index `0` is frequency `0`, index
  `2k + 1` is frequency `k + 1`, and index `2k + 2` is frequency `−(k + 1)`.
  The first `2N + 1` indices are the frequencies `−N, …, N`, so the
  symmetric partial sum is a `sum_range` of length `S (N + N)`. `Fourier/`
  may not import `Numbers/`, so `of_int` is not available there, and no
  analysis file indexes a series by `Int`. A limit `n → ±∞` becomes one
  limit along the enumeration, and a sum over `Z` becomes a series over
  `nat` whose partial sums of odd length are the symmetric ones.
- (D2) The measure is Quince's `circle_measure`, Lebesgue measure on
  `[−π, π)`, of total mass `2π`, not `σ`. The characters are normalised
  instead: `circle_char n t = e^{iωt}/√(2π)`, the orthonormal system the
  notes name on p. 83. So the coefficient of L6 is `√(2π)` times the `f̂(n)`
  of Axler, Lebl and the notes. The terms agree: `cfourier_coef f n *
  circle_char n x` is `f̂(ω) e^{iωx}`, so `cfourier_partial f N` is Lebl's
  `s_N(f; ·)`. In F5 (b) and (c) the factor `1/2π` moves: L13 reads
  `Σ |ĉ(n)|² = ∫ |f|²` with no `1/2π`.
- (D3) A function is `f : R -> C` with both parts in `L²` of
  `circle_measure` (`IsCLp circle_measure 2 f`), or both parts integrable
  (`IsCIntegrable`), not a class of functions on `∂D`. This contains Lebl's
  Riemann integrable functions only through a bridge the session need not
  build; F5 is stated for `L²`.
- (D4) F4 is stated as its two usual consequences: every coefficient zero
  forces `f = 0` almost everywhere (L11), and the partial sums converge in
  norm (L12). The second says that `f` is a norm limit of finite
  combinations, which is 8.61's closure of the span.
- (D5) F6 is proved for every integrable `f`, which is wider than `L²`.

**Route.** Written here. The sources' proofs are not followed. Axler proves
F4 (p. 355) by approximating `f` with twice continuously differentiable
functions, whose Fourier series converge (his 11.27), with Bessel's
inequality (8.57) and a density criterion (8.42). Lebl proves F5 through
Stone–Weierstrass (p. 204). The notes prove F8 from F7 and Fejér's theorem
and deduce completeness (p. 87). Quince already has the real
forms (`trig_parseval`, `trig_parseval_inner`, `trig_complete`,
`fourier_partial_l2`, `riemann_lebesgue`), so each complex form is the real
one applied to the real and imaginary parts.

1. Characters. Define the frequency of a code and the characters (L1, L2).
   Express each character through the real system (L3): index `0` is the
   real constant, and for `a = trig (2k + 2)` (the cosine) and
   `b = trig (2k + 1)` (the sine), `χ_{2k+1} = (a + i b)/√2` and
   `χ_{2k+2} = (a − i b)/√2`. This needs `trig_even`, `trig_odd`,
   `sin_cos_neg` and `sqrt (2 * pi) = sqrt 2 * sqrt pi` (`sqrt_mult`).
2. Orthonormality (L4, L5). Expand `circle_cinner` into real integrals of
   products `trig m * trig n` with L3, and use `trig_orthonormal`. This is
   F1.
3. Coefficients (L6, L7, L8). With `u = Re f`, `v = Im f`, and `a_w`, `b_w`
   the real coefficients of `w` at `2k + 2` and `2k + 1`:
   `ĉ(2k+1) = ((a_u + b_v) + i (a_v − b_u))/√2` and
   `ĉ(2k+2) = ((a_u − b_v) + i (a_v + b_u))/√2`. Two consecutive complex
   terms then add up to the two real terms of each part (L8, first
   identity), and `|ĉ(2k+1)|² + |ĉ(2k+2)|² = a_u² + b_u² + a_v² + b_v²`
   (second), with the like identity for two functions (third).
4. Partial sums (L9). By induction on `N`, the complex partial sum has the
   real partial sums of `u` and `v` as its parts.
5. F3 (L10). By `C_cv_of_parts`: each part of `ĉ(n)` is, by L7, a
   combination of real coefficients of `u` and `v` at indices `2k + 1` and
   `2k + 2`, which tend to `0` by `riemann_lebesgue`. Split `n` by parity
   (`nat_parity`).
6. F4 (L11, L12). An `L²` function on the circle is integrable (L18,
   needed here although it is numbered with the means), which supplies the
   `IsCIntegrable` hypothesis of L7 to L9. If every `ĉ(n)` is `0`, L7 gives
   `a_u + b_v = a_u − b_v = 0` and `a_v − b_u = a_v + b_u = 0`, so every
   real coefficient of `u` and of `v` is `0`, and `trig_complete` applies to
   each part. For L12, L9 makes the parts of `f − s_N f` the real residuals,
   which tend to `0` by `fourier_partial_l2`; `clp_norm_lt_of_parts` joins
   them.
7. F5 (L13, L14). By L8 the partial sums of odd length of `Σ |ĉ(n)|²` are
   those of `Σ (fc_u(n)² + fc_v(n)²)`, which converge to `⟨u, u⟩ + ⟨v, v⟩`
   by `trig_parseval`. A partial sum of even length differs by one term,
   which tends to `0` by L10. The right side is `∫ |f|²` by `l2_inner_at`
   and `integral_plus`. L14 is the same with the third identity of L8 and
   `trig_parseval_inner` for the four pairs of parts.
8. F6 (L16, L17). `circle_partial` and `trig_kernel_sum` give the partial sum
   of an integrable `f` as `∫ f(t) D_N(x − t) dt` with no periodicity (L16,
   proved below). Average over `k ≤ N` with `integral_plus` and
   `integral_scal` (L17).
9. F8 (L15, L18 to L23). `f − σ_N f` is the average of the residuals
   `f − S_k f` (L22). Minkowski's inequality for a finite sum (L15) bounds
   its norm by the average of the norms `‖f − S_k f‖₂`, which tend to `0` by
   `fourier_partial_l2`, so their averages do by `cesaro` (L23). F7 (L21)
   comes the same way from `‖S_k f‖₂ ≤ ‖f‖₂` (L20), which is Bessel's
   inequality. L23 does not use F7.
10. The complex mean (L24, L25) is L23 on each part, as in step 6.

Step 9 departs from the notes on purpose. The notes prove F7 by Fubini and
Cauchy–Schwarz for continuous `f` and extend by density, then prove F8 from
F7 and Fejér's theorem, and deduce completeness from F8. Quince has
completeness already, so F8 is a corollary of norm convergence and costs no
Fubini.

**Lemmas in build order.** L2 to L14 and L16 to L25 sit in a section with
`` `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} ``, after
`#[local] Existing Instance measurable_R.` and
`#[local] Existing Instance issigmaalgebra_R.`, as `Fourier/PartialSums`
does.

L1. The frequency of a code. L2. The character `e^{iωt}/√(2π)`, with two
tests by computation.

```coq
Definition circle_freq (c : nat * Bool) : R
  := if snd c then INR (S (fst c)) else - INR (fst c).

Definition circle_char_code (c : nat * Bool) (t : R) : C
  := Build_C (/ sqrt (2 * pi) * cos (circle_freq c * t))
             (/ sqrt (2 * pi) * sin (circle_freq c * t)).

Definition circle_char (n : nat) : R -> C := circle_char_code (trig_half n).

Example circle_char_one (t : R)
  : circle_char 1%nat t
    = Build_C (/ sqrt (2 * pi) * cos (INR 1%nat * t)) (/ sqrt (2 * pi) * sin (INR 1%nat * t))
  := idpath.

Example circle_char_two (t : R)
  : circle_char 2%nat t
    = Build_C (/ sqrt (2 * pi) * cos (- INR 1%nat * t)) (/ sqrt (2 * pi) * sin (- INR 1%nat * t))
  := idpath.
```

L3. The characters through the real system.

```coq
Lemma circle_char_index_zero (t : R) : circle_char 0%nat t = C_of_R (trig 0%nat t).

Lemma circle_char_odd (k : nat) (t : R)
  : circle_char (S (k + k))%nat t
    = Build_C (/ sqrt 2 * trig (S (S (k + k))) t) (/ sqrt 2 * trig (S (k + k)) t).

Lemma circle_char_even (k : nat) (t : R)
  : circle_char (S (S (k + k)))%nat t
    = Build_C (/ sqrt 2 * trig (S (S (k + k))) t) (- (/ sqrt 2 * trig (S (k + k)) t)).
```

L4. The inner product `∫ f conj(g)` over `circle_measure`, with a test by
computation. L5. F1.

```coq
Definition circle_cinner (f g : R -> C) : C
  := Cintegral circle_measure (fun t => f t * Cconj (g t)).

Example circle_cinner_re (f g : R -> C)
  : Re (circle_cinner f g)
    = integral circle_measure (fun t => Re (f t) * Re (g t) - Im (f t) * - Im (g t))
  := idpath.

Theorem circle_char_orthonormal (m n : nat)
  : circle_cinner (circle_char m) (circle_char n) = if dec (m = n) then 1 else 0.
```

L6. The coefficient, `√(2π)` times F2's `f̂` (D2). L7. The coefficients
through the real system.

```coq
Definition cfourier_coef (f : R -> C) (n : nat) : C := circle_cinner f (circle_char n).

Lemma cfourier_coef_index_zero (f : R -> C) `{!IsCIntegrable circle_measure f}
  : cfourier_coef f 0%nat
    = Build_C (fourier_coef (fun t => Re (f t)) 0%nat) (fourier_coef (fun t => Im (f t)) 0%nat).

Lemma cfourier_coef_odd (f : R -> C) `{!IsCIntegrable circle_measure f} (k : nat)
  : cfourier_coef f (S (k + k))%nat
    = Build_C (/ sqrt 2 * (fourier_coef (fun t => Re (f t)) (S (S (k + k)))
                           + fourier_coef (fun t => Im (f t)) (S (k + k))))
              (/ sqrt 2 * (fourier_coef (fun t => Im (f t)) (S (S (k + k)))
                           - fourier_coef (fun t => Re (f t)) (S (k + k)))).

Lemma cfourier_coef_even (f : R -> C) `{!IsCIntegrable circle_measure f} (k : nat)
  : cfourier_coef f (S (S (k + k)))%nat
    = Build_C (/ sqrt 2 * (fourier_coef (fun t => Re (f t)) (S (S (k + k)))
                           - fourier_coef (fun t => Im (f t)) (S (k + k))))
              (/ sqrt 2 * (fourier_coef (fun t => Im (f t)) (S (S (k + k)))
                           + fourier_coef (fun t => Re (f t)) (S (k + k)))).
```

L8. A pair of consecutive complex terms is the pair of real terms of each
part; the squared moduli of the pair; the pair for two functions.

```coq
Lemma cfourier_coef_pair (f : R -> C) `{!IsCIntegrable circle_measure f} (k : nat) (x : R)
  : cfourier_coef f (S (k + k))%nat * circle_char (S (k + k))%nat x
    + cfourier_coef f (S (S (k + k)))%nat * circle_char (S (S (k + k)))%nat x
    = Build_C
        (fourier_coef (fun t => Re (f t)) (S (k + k)) * trig (S (k + k)) x
         + fourier_coef (fun t => Re (f t)) (S (S (k + k))) * trig (S (S (k + k))) x)
        (fourier_coef (fun t => Im (f t)) (S (k + k)) * trig (S (k + k)) x
         + fourier_coef (fun t => Im (f t)) (S (S (k + k))) * trig (S (S (k + k))) x).

Lemma cfourier_coef_pair_norm (f : R -> C) `{!IsCIntegrable circle_measure f} (k : nat)
  : C_norm_sq (cfourier_coef f (S (k + k))%nat) + C_norm_sq (cfourier_coef f (S (S (k + k)))%nat)
    = fourier_coef (fun t => Re (f t)) (S (k + k)) * fourier_coef (fun t => Re (f t)) (S (k + k))
      + fourier_coef (fun t => Re (f t)) (S (S (k + k)))
        * fourier_coef (fun t => Re (f t)) (S (S (k + k)))
      + (fourier_coef (fun t => Im (f t)) (S (k + k)) * fourier_coef (fun t => Im (f t)) (S (k + k))
         + fourier_coef (fun t => Im (f t)) (S (S (k + k)))
           * fourier_coef (fun t => Im (f t)) (S (S (k + k)))).

Lemma cfourier_coef_pair_inner (f g : R -> C) `{!IsCIntegrable circle_measure f}
  `{!IsCIntegrable circle_measure g} (k : nat)
  : cfourier_coef f (S (k + k))%nat * Cconj (cfourier_coef g (S (k + k))%nat)
    + cfourier_coef f (S (S (k + k)))%nat * Cconj (cfourier_coef g (S (S (k + k)))%nat)
    = Build_C
        (fourier_coef (fun t => Re (f t)) (S (k + k)) * fourier_coef (fun t => Re (g t)) (S (k + k))
         + fourier_coef (fun t => Re (f t)) (S (S (k + k)))
           * fourier_coef (fun t => Re (g t)) (S (S (k + k)))
         + (fourier_coef (fun t => Im (f t)) (S (k + k))
            * fourier_coef (fun t => Im (g t)) (S (k + k))
            + fourier_coef (fun t => Im (f t)) (S (S (k + k)))
              * fourier_coef (fun t => Im (g t)) (S (S (k + k)))))
        (fourier_coef (fun t => Im (f t)) (S (k + k)) * fourier_coef (fun t => Re (g t)) (S (k + k))
         + fourier_coef (fun t => Im (f t)) (S (S (k + k)))
           * fourier_coef (fun t => Re (g t)) (S (S (k + k)))
         - (fourier_coef (fun t => Re (f t)) (S (k + k))
            * fourier_coef (fun t => Im (g t)) (S (k + k))
            + fourier_coef (fun t => Re (f t)) (S (S (k + k)))
              * fourier_coef (fun t => Im (g t)) (S (S (k + k))))).
```

L9. The symmetric partial sum, Lebl's `s_N(f; x)`, and its parts.

```coq
Definition cfourier_partial (f : R -> C) (N : nat) (x : R) : C
  := sum_range (fun n => cfourier_coef f n * circle_char n x) (S (N + N))%nat.

Theorem cfourier_partial_parts (f : R -> C) `{!IsCIntegrable circle_measure f} (N : nat) (x : R)
  : cfourier_partial f N x
    = Build_C (fourier_partial (fun t => Re (f t)) N x) (fourier_partial (fun t => Im (f t)) N x).
```

L10. F3. L11. F4 as completeness. L12. F4 as norm convergence, and F5 (a).
L13. F5 (c). L14. F5 (b).

```coq
Theorem riemann_lebesgue_complex (f : R -> C) `{!IsCIntegrable circle_measure f}
  : C_cv (cfourier_coef f) 0.

Theorem circle_char_complete (f : R -> C) `{!IsCLp circle_measure 2 f}
  (h0 : forall n, cfourier_coef f n = 0)
  : ae_eq circle_measure f (fun _ => 0).

Theorem cfourier_partial_l2 (f : R -> C) `{!IsCLp circle_measure 2 f}
  : Un_cv (fun N => clp_norm circle_measure 2 (fun x => f x - cfourier_partial f N x)) 0.

Theorem circle_parseval (f : R -> C) `{!IsCLp circle_measure 2 f}
  : infinite_sum (fun n => C_norm_sq (cfourier_coef f n))
      (integral circle_measure (fun x => C_norm_sq (f x))).

Theorem circle_parseval_inner (f g : R -> C) `{!IsCLp circle_measure 2 f}
  `{!IsCLp circle_measure 2 g}
  : C_infinite_sum (fun n => cfourier_coef f n * Cconj (cfourier_coef g n)) (circle_cinner f g).
```

L15. Minkowski's inequality for a finite sum, `‖Σ_{j<K} d_j‖_p ≤ Σ_{j<K}
‖d_j‖_p`, in a section over any measure with
`(mu : (X -> HProp) -> ennreal) `{!IsMeasure mu} (p : R) (hp : 1 ≤ p)`. The
statement returns the `IsLp` instance with the bound; see Obstacles.

```coq
Lemma lp_norm_sum_range_le (d : nat -> X -> R) (hd : forall j, IsLp mu p (d j)) (K : nat)
  : {_ : IsLp mu p (fun x => sum_range (fun j => d j x) K)
     & lp_norm mu p (fun x => sum_range (fun j => d j x) K)
       ≤ sum_range (fun j => lp_norm mu p (d j)) K}.
```

L16. The notes' Proposition 170 for an integrable `f`, with its proof. L17.
F6.

```coq
Lemma fourier_partial_convolution (f : R -> R) `{!IsIntegrable circle_measure f} (N : nat)
  (x : R)
  : fourier_partial f N x = integral circle_measure (fun t => f t * dirichlet N (x - t)).
Proof.
  unfold fourier_partial. rewrite (circle_partial f).
  apply ap, path_forall. intros t. rewrite trig_kernel_sum. reflexivity.
Qed.

Theorem fejer_mean_convolution (f : R -> R) `{!IsIntegrable circle_measure f} (N : nat)
  (x : R)
  : fejer_mean f N x = integral circle_measure (fun t => f t * fejer_kernel N (x - t)).
```

L18. `L²` of the circle is inside `L¹`. L19. The partial sums and means are
in `L²`, for any `f`.

```coq
Lemma integrable_circle_l2 (f : R -> R) `{!IsLp circle_measure 2 f}
  : IsIntegrable circle_measure f.

Lemma islp_fourier_partial (f : R -> R) (N : nat) : IsLp circle_measure 2 (fourier_partial f N).

Lemma islp_fejer_mean (f : R -> R) (N : nat) : IsLp circle_measure 2 (fejer_mean f N).
```

L20. `‖S_N f‖₂ ≤ ‖f‖₂`. L21. F7.

```coq
Lemma fourier_partial_norm_le (f : R -> R) `{!IsLp circle_measure 2 f} (N : nat)
  : lp_norm circle_measure 2 (fourier_partial f N) ≤ lp_norm circle_measure 2 f.

Theorem fejer_mean_norm_le (f : R -> R) `{!IsLp circle_measure 2 f} (N : nat)
  : lp_norm circle_measure 2 (fejer_mean f N) ≤ lp_norm circle_measure 2 f.
```

L22. `f − σ_N f` is the average of the residuals, and the bound on its norm.
L23. F8.

```coq
Lemma fejer_mean_residual (f : R -> R) (N : nat) (x : R)
  : f x - fejer_mean f N x
    = / INR (S N) * sum_range (fun k => f x - fourier_partial f k x) (S N).

Lemma fejer_mean_residual_le (f : R -> R) `{!IsLp circle_measure 2 f} (N : nat)
  : lp_norm circle_measure 2 (fun x => f x - fejer_mean f N x)
    ≤ average (fun k => lp_norm circle_measure 2 (fun x => f x - fourier_partial f k x)) N.

Theorem fejer_mean_l2 (f : R -> R) `{!IsLp circle_measure 2 f}
  : Un_cv (fun N => lp_norm circle_measure 2 (fun x => f x - fejer_mean f N x)) 0.
```

L24. The complex mean and its parts. L25. F8 for a complex `f`.

```coq
Definition cfejer_mean (f : R -> C) (N : nat) (x : R) : C
  := C_of_R (/ INR (S N)) * sum_range (fun k => cfourier_partial f k x) (S N).

Lemma cfejer_mean_parts (f : R -> C) `{!IsCIntegrable circle_measure f} (N : nat) (x : R)
  : cfejer_mean f N x
    = Build_C (fejer_mean (fun t => Re (f t)) N x) (fejer_mean (fun t => Im (f t)) N x).

Theorem cfejer_mean_l2 (f : R -> C) `{!IsCLp circle_measure 2 f}
  : Un_cv (fun N => clp_norm circle_measure 2 (fun x => f x - cfejer_mean f N x)) 0.
```

Tests, in floating point on a grid of 200001 points over `[−π, π]`, with a
non-periodic complex `f` and a second function `g`: L5 for indices below 7
(error `2e-16`); L3 (`1e-16`); L7 and the three identities of L8 for
`k < 5` (errors below `3e-14`); and the partial sums of L13 and L14 with
400 terms, which approach the integrals from below (1066.4 against 1072.8
for the slowly converging `f`). The script is kept outside the
repository. L9 to L25 were not tested numerically beyond that.

**Already in Quince.**

- The real system. `Fourier/TrigFunctions`: `trig_half`, `trig_code`,
  `trig`, `trig_norm`, `trig_sum`, `trig_bound`. `Fourier/KernelProduct`:
  `trig_half_double`, `trig_even` (`trig (N + N) x = trig_norm N * cos (INR
  N * x)`), `trig_odd` (`trig (S (N + N)) x = / sqrt pi * sin (INR (S N) *
  x)`), `trig_kernel_sum`. `Fourier/TrigSystem`: `trig_orthonormal`
  (`l2_inner circle_measure (trig m) (trig n) = if dec (m = n) then 1 else
  0`), `islp_trig_sum`, `islp_circle_continuous`, `trig_class`.
- Coefficients and their limits. `Fourier/RiemannLebesgue`: `fourier_coef`
  (`l2_inner circle_measure f (trig n)`), `bessel_trig`, `riemann_lebesgue`
  (`Un_cv (fourier_coef f) 0` for an integrable `f`),
  `fourier_coef_l1_bound`, `fourier_coef_minus`, the instance
  `integrable_mult_trig`.
- Partial sums and means. `Fourier/PartialSums`: `fourier_partial`,
  `fejer_mean`, `circle_partial` (the partial sum as an integral against
  `Σ trig n t * trig n x`, for an integrable `f`), `circle_kernel`,
  `fourier_partial_circle` (the convolution `∫ D_N(t) f(x − t) dt`, for an
  integrable periodic `f`), `fejer_mean_circle` and `fejer_mean_kernel` (the
  mean as a convolution, for a continuous periodic `f` only).
  `Fourier/FejerKernel`: `dirichlet`, `fejer_kernel`.
  `Fourier/CircleReflect`: `integrable_circle_kernel`,
  `integrable_circle_lift`.
- The real theorems. `Fourier/Parseval`: `fourier_partial_l2`,
  `trig_parseval`, `trig_parseval_inner`, `trig_complete`, `fourier_best`,
  `fourier_residual`, and `ortho_combo_class` with `norm_combo`, which carry
  a trigonometric sum to its `L²` class (for L20, with `inner_combo_self`
  and `bessel_trig`). `Fourier/Fejer`: `fejer`. `Fourier/CircleDense`:
  `continuous_periodic_dense`, `trig_poly_dense`.
- Complex numbers and integrals. `Analysis/Complex`: `C`, `Build_C`, `Re`,
  `Im`, `C_of_R`, `Ci`, `C_norm_sq`. `Analysis/ComplexModulus`: `Cconj`,
  `Cmod`. `Analysis/ComplexCauchy`: `C_cv`, `C_cv_of_parts`, `C_cv_Re`,
  `C_cv_Im`. `Analysis/ComplexSeries`: `C_infinite_sum`,
  `C_infinite_sum_of_parts`. `Measure/ComplexIntegral`: `IsCIntegrable`,
  `Cintegral`, `Cintegral_plus`, `Cintegral_scal`. `Measure/LpComplex`:
  `IsCLp` (both parts in `Lᵖ`), `clp_norm`, `clp_norm_lt_of_parts` with its
  radius `clp_parts_radius`, `lp_norm_re_le`, `lp_norm_im_le`.
- Measure. `Fourier/CircleMeasure`: `circle_measure`, `circle_set`,
  `circle_const`, `integrable_circle_continuous`. `Measure/L2Inner`:
  `l2_inner`, `l2_inner_at`, `l2_inner_self`. `Measure/L2Hilbert`:
  `l2_qinner`. `Measure/IntegralLinear`: `integral_plus`, `integral_scal`.
  `Measure/LpIntegrable`: `IsLp`, `lp_norm`, `islp_minus`, `islp_plus`,
  `lp_norm_scal`, `lp_norm_nonneg`. `Measure/LpSums`: `abs_sum`,
  `abs_sum_lintegral`, `lp_norm_le_of_lintegral`. `Measure/Minkowski`:
  `minkowski`. `Measure/VonNeumann`: `integrable_of_l2`, which proves `L² ⊆
  L¹` for a sum of two finite measures by writing `f = f · 1`; L18 is the
  same proof for `circle_measure`, with `islp_circle_continuous` for the
  constant.
- Sequences. `Analysis/Cesaro`: `average`, `cesaro`.
  `Combinatorics/NatDouble`: `nat_parity`, `nat_double`. `Analysis/Series`:
  `infinite_sum_plus`, `infinite_sum_unique`. `Analysis/Sqrt`: `sqrt_mult`.

Quince lacks everything complex on the circle: the characters, the complex
coefficient, the complex partial sum and each of F1 to F5 for a complex `f`.
It lacks F6 for a function that is not continuous and periodic, and F7 and
F8. `Fourier/Transform`'s `fourier_char` is the character `e^{−2πitx}` of
the line; the name is taken, which is why the circle's is `circle_char`.

**Obstacles.**

- Universes. `Measure/LpSums` records that the closure lemmas of `IsLp`
  return `IsLp` at a higher universe than their arguments, so an induction
  whose hypothesis is an `IsLp` instance does not close (pitfalls,
  "Universes: measures and σ-algebras"). L15 must not recurse through
  `islp_plus`. Recurse through measurability, bound the sum pointwise by
  `abs_sum d K`, and take the instance and the norm bound together from
  `abs_sum_lintegral` and `lp_norm_le_of_lintegral`, as the scratch proof of
  `islp_abs_sum` (Fourier transform (a1b), L1) does. This is why L15 returns
  a pair.
- Layers. `Fourier/` may not import `Numbers/` (D1). It may import
  `Combinatorics/` for `nat_parity`.
- Nothing new is classical. The section hypotheses are those of the present
  Fourier files; no step adds a choice principle.
- `circle_char n` unfolds by computation only at a numeral, as the two tests
  of L2 show. For a variable index use L3, as `Fourier/KernelProduct` uses
  `trig_even` and `trig_odd` for `trig`.
- L13's series is over the enumeration. Its partial sums of odd length are
  the symmetric sums of F5 (c); state that in the file header so that no
  reader takes L13 for a sum in some other order of `Z`.

**Split.** Three sessions.

- (b4a): L1 to L9, the characters, the coefficients and the partial sums.
  Axler 11.6 (p. 341), 11.7 (p. 342); Lebl, p. 194. Proposed files
  `Fourier/CircleCharacters.v` (L1 to L5) and
  `Fourier/ComplexCoefficients.v` (L6 to L9).
- (b4b): L10 to L14, and L18, which L11 to L14 use. Axler 11.10 (p. 344),
  11.30 (p. 355), 11.31 (p. 356); Lebl 11.8.13 (p. 204). Proposed file
  `Fourier/ComplexParseval.v`. Needs (b4a).
- (b4c): L15 to L17 and L19 to L25, the Fejér means. The notes,
  Propositions 170 and 173 (pp. 81, 83), Proposition 176 and Theorem 177
  (p. 87). Proposed files `Measure/LpFiniteSum.v` (L15) and
  `Fourier/FejerMeanL2.v` (the rest). L15 to L23 need nothing from (b4a) but
  use (b4b)'s L18; L24 and L25 need (b4a)'s L9. If (b4c) is taken before
  (b4b), it proves L18 itself.

**Faults in the source.** None found in the statements. Two points for the
file headers, neither a fault. The notes' proof of Proposition 176 (p. 87) is
not followed (step 9). Lebl states 11.8.13 for Riemann integrable functions
and Axler for `L²(∂D)` with the normalised measure; L12 to L14 are neither
form literally (D2, D3).

**Checked against.** Axler, pp. 341–342, 344, 355–356 (rendered pages), p.
244 (page text); Lebl, *Basic Analysis II*, version 6.3, pp. 194, 204
(rendered pages); the notes, pp. 81, 83, 87 (rendered pages). The Quince
declarations named were found by `git grep` at `2c4ebfcd`, and the
statements typecheck there, with their proofs `Admitted` unless the hint
says a proof compiled, in a scratch file outside the repository.

## Fourier series (c1b)

"The notes" are MIT OpenCourseWare 18.102, *Introduction to Functional Analysis*, Spring 2021 (lecturer C. Rodriguez, notes by A. Lin), the complete lecture notes; their printed page is the PDF page.

**Statements.**

- F1. There is a continuous `2π`-periodic `f : R → R` whose Fourier partial
  sums `S_N f(0)` do not converge.

The row's source states this in one sentence and proves nothing. The notes,
after Theorem 174 (Fejér), p. 85, say of the uniform convergence of the
means that it does not imply pointwise convergence of the series: "there are
indeed Fourier series representations of continuous functions that diverge
at a point". No construction, proof or reference follows. Remark 175, p. 86,
adds without proof that `∫_{−π}^{π} |D_N(x)| dx ∼ log N`.

Two other stored works mention the fact. Axler, section 11A, Exercise 11,
p. 354, sets it as an exercise in four parts for the functionals
`φ_M(f) = Σ_{n=−M}^{M} f̂(n)` on `C(∂D)`: (a) `φ_M(f) = ∫_{−π}^{π}
f(e^{it}) (sin((M + ½)t)/sin(t/2)) dt/2π`; (b) `lim_{M→∞} ∫_{−π}^{π}
|sin((M + ½)t)/sin(t/2)| dt/2π = ∞`; (c) `lim_{M→∞} ‖φ_M‖ = ∞`; (d) there
is `f ∈ C(∂D)` for which `lim_{M→∞} Σ_{n=−M}^{M} f̂(n)` does not exist. Lebl,
p. 195, remarks that convergence is not guaranteed at a point of continuity,
without an example.

**Which route.** The notes take no route. Axler's exercise is the
uniform-boundedness route: (c) and his 6.86 (Principle of Uniform
Boundedness, p. 190) give (d). The notes do have the Uniform Boundedness
Theorem (Theorem 36, p. 17), but never apply it to Fourier series.

Quince does not have what that route needs. `theories/Functional/` holds
normed spaces, bounded linear maps, the operator norm and `C(X, F)` with the
sup norm, and no Banach–Steinhaus theorem: `git grep -i` for "uniform
boundedness", `uniform_bounded` and `banach_steinhaus` finds nothing in
`theories/`, and section 27's row "The uniform boundedness principle; the
open mapping and closed graph theorems" is absent. `Topology/Baire` (`baire`)
is present, so that row's Baire prerequisite is met, but the row is unbuilt. The route would
also need the Banach space of continuous periodic functions, the norm of
`φ_M` as `∫ |D_M|`, and (b), none of which is present.

This hint therefore takes a route that needs none of it: an explicit
function, built from the trigonometric polynomials
`2 sin(2Nx) Σ_{n=1}^{N} sin(nx)/n`. From memory: this is Fejér's example;
Zygmund, *Trigonometric Series*, chapter VIII, calls such sums Fejér
polynomials, and Stein and Shakarchi, *Fourier Analysis*, chapter 3, give a
complex variant. Neither book is stored, nothing below is taken from them,
and every constant below was worked out for this hint and tested
numerically. A session should credit the construction as "written here,
following Fejér's example" only after someone has read a source.

The statement departs from the sources in one way: it gives the point (`0`)
and the function, where the notes and Axler assert existence.

**Route.** Written here.

1. Sine sums (L1 to L5). `g_N(x) = Σ_{n=1}^{N} sin(nx)/n` is bounded by `7`
   for all `N` and `x`. For `0 < x ≤ π`, cut at `m = min(N, ⌊1/x⌋)`. The
   head has `|sin(nx)/n| ≤ x`, so it is at most `m x ≤ 1` (L3). The tail is
   an Abel sum: the partial sums of `sin((a + j)x)` are at most
   `1/|sin(x/2)|` (L2, by `2 sin(x/2) sin(y) = cos(y − x/2) − cos(y +
   x/2)` and telescoping), and `1/n` decreases, so `abel_ineq` bounds the
   tail by `1/((m + 1) sin(x/2))` (L4). Since `1/(m + 1) < x` and
   `x ≤ 6 sin(x/2)` (`sin_half_lower_nonneg`), the tail is at most `6`.
   Other `x` reduce to this by period (`period_reduce`) and oddness.
2. Polynomials (L6 to L8). `P_N(x) = 2 sin(2Nx) g_N(x)` equals
   `Σ_{n=1}^{N} (cos((2N − n)x) − cos((2N + n)x))/n` by `sin_sin_product`.
   It is continuous, of period `2π`, and bounded by `14`. Its frequencies
   lie in `[N, 3N]`: the positive terms in `[N, 2N − 1]`, the negative in
   `[2N + 1, 3N]`.
3. Blocks (L9). `N_k = 2^(4^k)`, that is `2, 16, 65536, …`, with
   `2 N_k < N_j` for `k < j`.
4. Partial sums at `0` (L10 to L13). `S_M(cos(j ·))(0)` is `1` if `j ≤ M`
   and `0` otherwise, by `trig_orthonormal`. `S_M` is linear. So
   `S_{2N}(P_N)(0) = Σ_{n=1}^{N} 1/n`, the positive half only, while
   `S_M(P_N)(0) = 0` for `M < N` and for `M ≥ 3N`. For any continuous
   periodic `f` bounded by `B`, `|S_M f(0)| ≤ (2M + 1) B`, from L16 of (b4)
   (or `fourier_partial_circle`), `|D_M| ≤ (2M + 1)/(2π)` and
   `circle_const`.
5. The example (L14). `f = Σ_k (1/2)^k P_{N_k}`. The series converges at
   each `x` by comparison with `14 (1/2)^k` (`sum_cv_compare`,
   `GP_infinite`), uniformly on each bounded interval (`weierstrass_m`), so
   `f` is continuous (`cvu_continuity`), and of period `2π`.
6. Term by term (L15). For each fixed `M`, `S_M f(0) = Σ_k (1/2)^k
   S_M(P_{N_k})(0)`. The `K`-th partial sum of the right side is `S_M` of
   the `K`-th partial sum of `f`, by linearity; the difference from
   `S_M f(0)` is `S_M` of the tail of `f`, which the last bound of step 4
   makes at most `(2M + 1) · 14 (1/2)^K`.
7. One block survives (L16, L17). At `M = 2 N_j`: for `k < j`,
   `3 N_k ≤ 2 N_j`, and for `k > j`, `2 N_j < N_k`, both by L9, so only
   `k = j` contributes and `S_{2N_j} f(0) = (1/2)^j Σ_{n=1}^{N_j} 1/n`. By
   `harmonic_ln` and `ln_pow` this is at least `(1/2)^j 4^j ln 2 = 2^j
   ln 2`.
8. Divergence (L18). A convergent sequence is bounded (`Un_cv_bounded`),
   and `2^j ln 2` is not (`pow_bernoulli`, `archimedes`, `ln_2_pos`).

**Lemmas in build order.** L1 to L9 need only `` `{ExcludedMiddle} `` where
shown. L10 to L18 sit in a section with
`` `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} ``, after the two
local instances named under (b4).

L1. `g_N`, with a test by computation.

```coq
Definition sine_sum (N : nat) (x : R) : R
  := sum_range (fun n => sin (INR (S n) * x) * / INR (S n)) N.

Example sine_sum_two (x : R)
  : sine_sum 2 x = 0 + sin (INR 1%nat * x) * / INR 1%nat + sin (INR 2%nat * x) * / INR 2%nat
  := idpath.
```

L2. `|Σ_{j<i} sin((a + j)x)| ≤ 1/|sin(x/2)|`. L3. `|g_N(x)| ≤ N|x|`. L4.
The tail from `m + 1` on. L5. `|g_N(x)| ≤ 7`.

```coq
Lemma sin_range_bound `{ExcludedMiddle} (a x : R) (hx : sin (x / 2) <> 0) (i : nat)
  : Rabs (sum_range (fun j => sin ((a + INR j) * x)) i) ≤ / Rabs (sin (x / 2)).

Lemma sine_sum_head `{ExcludedMiddle} (N : nat) (x : R) : Rabs (sine_sum N x) ≤ INR N * Rabs x.

Lemma sine_sum_tail `{ExcludedMiddle} (m K : nat) (x : R) (hx : sin (x / 2) <> 0)
  : Rabs (sum_range (fun j => sin (INR (S (j + m)) * x) * / INR (S (j + m))) K)
    ≤ / (INR (S m) * Rabs (sin (x / 2))).

Theorem sine_sum_bound `{ExcludedMiddle} (N : nat) (x : R) : Rabs (sine_sum N x) ≤ 7.
```

The constant `7` is what this proof gives, `1` for the head and `6` from
`sin_half_lower_nonneg`. It is not sharp: on a grid the largest value found
was `1.844`, and from memory the supremum is `∫_0^π (sin t)/t dt ≈ 1.852`.
No stored source states a bound.

L6. `P_N`. L7. Its cosine form. L8. Bound, continuity and period.

```coq
Definition fejer_poly (N : nat) (x : R) : R := 2 * sin (INR (N + N) * x) * sine_sum N x.

Lemma fejer_poly_cos `{ExcludedMiddle} (N : nat) (x : R)
  : fejer_poly N x
    = sum_range (fun n => (cos ((INR (N + N) - INR (S n)) * x)
                           - cos ((INR (N + N) + INR (S n)) * x)) * / INR (S n)) N.

Lemma fejer_poly_bound `{ExcludedMiddle} (N : nat) (x : R) : Rabs (fejer_poly N x) ≤ 14.

Lemma continuity_pt_fejer_poly `{ExcludedMiddle} (N : nat) (x : R)
  : continuity_pt (fejer_poly N) x.

Lemma fejer_poly_periodic `{ExcludedMiddle} (N : nat) : periodic (fejer_poly N).
```

L9. The blocks, with tests by computation, and the gap.

```coq
Definition fejer_block (k : nat) : nat := nat_pow 2 (nat_pow 4 k).

Example fejer_block_zero : fejer_block 0 = 2%nat := idpath.
Example fejer_block_one : fejer_block 1 = 16%nat := idpath.

Lemma fejer_block_gap (k : nat) : (2 * fejer_block k < fejer_block (S k))%nat.

Example fejer_block_gap_zero : (2 * fejer_block 0 < fejer_block 1)%nat.
Proof. exact _. Qed.

Lemma fejer_block_lt (k j : nat) (h : (k < j)%nat) : (2 * fejer_block k < fejer_block j)%nat.
```

The gap is stated in the form step 7 uses. A stronger form,
`16 * fejer_block k ≤ fejer_block (S k)`, is false at `k = 0` (`32 > 16`);
do not strengthen it.

L10. `S_M(cos(j ·))(0)`. L11. Linearity. L12. The crude bound at `0`.

```coq
Lemma fourier_partial_cos_within (j M : nat) (h : (j <= M)%nat)
  : fourier_partial (fun x => cos (INR j * x)) M 0 = 1.

Lemma fourier_partial_cos_beyond (j M : nat) (h : (M < j)%nat)
  : fourier_partial (fun x => cos (INR j * x)) M 0 = 0.

Lemma fourier_partial_plus (f g : R -> R) `{!IsIntegrable circle_measure f}
  `{!IsIntegrable circle_measure g} (M : nat) (x : R)
  : fourier_partial (fun t => f t + g t) M x = fourier_partial f M x + fourier_partial g M x.

Lemma fourier_partial_scal (c : R) (f : R -> R) `{!IsIntegrable circle_measure f} (M : nat)
  (x : R)
  : fourier_partial (fun t => c * f t) M x = c * fourier_partial f M x.

Lemma fourier_partial_origin_bound (f : R -> R) (hf : forall x, continuity_pt f x)
  (hp : periodic f) (B : R) (hB : forall x, Rabs (f x) ≤ B) (M : nat)
  : Rabs (fourier_partial f M 0) ≤ (2 * INR M + 1) * B.
```

L13. The partial sums of `P_N` at `0`: at `M = 2N`, below `N`, and from `3N`
on.

```coq
Lemma fourier_partial_fejer_poly_mid (N : nat)
  : fourier_partial (fejer_poly N) (N + N) 0 = sum_range (fun n => / INR (S n)) N.

Lemma fourier_partial_fejer_poly_low (N M : nat) (h : (M < N)%nat)
  : fourier_partial (fejer_poly N) M 0 = 0.

Lemma fourier_partial_fejer_poly_high (N M : nat) (h : (3 * N <= M)%nat)
  : fourier_partial (fejer_poly N) M 0 = 0.
```

L14. The example: its terms, its convergence at each point, its continuity
and period.

```coq
Definition fejer_example_term (k : nat) (x : R) : R
  := pow (1 / 2) k * fejer_poly (fejer_block k) x.

Lemma fejer_example_cv (x : R) : {s : R & infinite_sum (fun k => fejer_example_term k x) s}.

Definition fejer_example (x : R) : R := (fejer_example_cv x).1.

Lemma continuity_pt_fejer_example (x : R) : continuity_pt fejer_example x.

Lemma fejer_example_periodic : periodic fejer_example.
```

L15. Term by term at `0`. L16. One block survives. L17. Growth.

```coq
Lemma fourier_partial_fejer_example (M : nat)
  : infinite_sum (fun k => pow (1 / 2) k * fourier_partial (fejer_poly (fejer_block k)) M 0)
      (fourier_partial fejer_example M 0).

Lemma fourier_partial_fejer_example_block (j : nat)
  : fourier_partial fejer_example (fejer_block j + fejer_block j) 0
    = pow (1 / 2) j * sum_range (fun n => / INR (S n)) (fejer_block j).

Lemma fejer_example_growth (j : nat)
  : pow 2 j * ln 2 ≤ fourier_partial fejer_example (fejer_block j + fejer_block j) 0.
```

L18. F1, with the proof of the corollary from the lemmas above.

```coq
Theorem fejer_example_diverges (l : R)
  : ~ Un_cv (fun N => fourier_partial fejer_example N 0) l.

Corollary fourier_diverges
  : {f : R -> R & ((forall x, continuity_pt f x) * periodic f
      * (forall l, ~ Un_cv (fun N => fourier_partial f N 0) l))%type}.
Proof.
  exact (fejer_example; (continuity_pt_fejer_example, fejer_example_periodic,
                         fejer_example_diverges)).
Qed.
```

Tests, in floating point (two scripts kept outside the repository). L2, L3 and L4 on 20000 random `(a, x, i)`, `(N, x)` and
`(m, K, x)`: no violation. L5: the largest value of `|g_N|` found was
`1.844`, for `N` in `1, 2, 3, 5, 10, 50, 200` on a grid of 400001 points.
L7 against L6 for `N = 1, 2, 5, 9` (error below `1e-14`). L10 for
`j` in `0, 1, 3, 7` and `M` in `0, 2, 3, 7, 8`, and L13 for
`N` in `1, 2, 4, 6` and every `M < 3N + 3`, by numerical integration of
`∫ D_M(t) f(−t) dt`. For L12 only `sup |D_M| = (2M + 1)/(2π)` was tested, at
`M = 0, 1, 5`. L16 on the three-term sum with blocks `2, 16, 256` and
weights `(1/2)^k`: `S_{2N_j} f(0)` came out as `1.5`, `1.6904` and
`1.5311`, equal to `(1/2)^j H_{N_j}`. That test used `256` in place of
`65536`, so it tests the mechanism, not the third block of L9. L14, L15,
L17 and L18 were not tested numerically.

**Already in Quince.**

- Partial sums. `Fourier/PartialSums`: `fourier_partial` (`trig_sum
  (fourier_coef f) (S (N + N)) x`), `circle_partial`,
  `fourier_partial_circle`. `Fourier/RiemannLebesgue`: `fourier_coef`,
  `fourier_coef_minus`, `integrable_mult_trig`. `Fourier/TrigSystem`:
  `trig_orthonormal`. `Fourier/KernelProduct`: `trig_even`, `trig_odd`,
  `trig_kernel_sum`. `Fourier/FejerKernel`: `dirichlet` (`/ (2 * pi) * (1 +
  2 * sum_range (fun k => cos (INR (S k) * x)) N)`, from which
  `|D_N| ≤ (2N + 1)/(2π)` is immediate), `dirichlet_of_zero`.
  `Fourier/KernelProperties`: `dirichlet_even`, `dirichlet_periodic`,
  `continuity_pt_dirichlet`, `cos_add_INR_two_pi`. `Fourier/CircleMeasure`:
  `circle_const` (`integral circle_measure (fun _ => c) = c * (2 * pi)`),
  `integrable_circle_continuous`. `Fourier/Periodic`: `periodic`,
  `periodic_INR`, `periodic_mult`, `period_reduce` (a shift `s` by a
  multiple of `2π` with `− pi ≤ x + s ≤ pi`).
- Trigonometry. `Fourier/TrigIntegrals`: `sin_sin_product`,
  `cos_cos_product`, `sin_cos_two_pi`. `Analysis/TrigIdentities`:
  `sin_cos_neg`, `sin_cos_plus`. `Analysis/TrigBounds`: `sin_abs_le_abs`
  (`Rabs (sin t) ≤ Rabs t`, declared as an `Example`).
  `Fourier/DirichletQuotient`: `sin_half_lower_nonneg`
  (`0 ≤ t -> t ≤ pi -> t ≤ 6 * sin (t / 2)`).
- Sums and series. `Analysis/AbelSummation`: `abel_ineq` (weights `w`
  non-negative and decreasing, partial sums of `d` bounded by `eta`, then
  `Rabs (sum_range (fun j => d j * w j) n) ≤ eta * w 0`), `sum_by_parts`.
  `Hierarchy/RangeSum`: `sum_range_add`, `sum_range_plus`,
  `sum_range_mult_l`, `sum_range_zeros`. `Analysis/NatRound`: `floor_nat`,
  `floor_nat_le`, `floor_nat_lt`. `Analysis/AbsoluteSeries`:
  `sum_cv_compare`. `Analysis/GeometricSeries`: `GP_infinite`.
  `Analysis/Series`: `infinite_sum_unique`, `infinite_sum_plus`,
  `infinite_sum_scal`. `Analysis/MultiIdentity`: `infinite_sum_finite` (a
  series whose terms vanish past `d`).
- Uniform convergence. `Analysis/UniformConvergence`: `cvu`,
  `weierstrass_m` (on a closed interval `[lo, hi]`), `cvu_continuity` (at
  `lo < x < hi`).
- Growth. `Analysis/HarmonicSeries`: `harmonic_ln` (`ln (INR (S n)) ≤
  sum_range (fun k => / INR (S k)) n`). `Analysis/Ln`: `ln_pow`, `ln_le`.
  `Analysis/BetaReal`: `ln_2_pos`. `Reals/Archimedean`: `INR_nat_pow`.
  `Reals/Pow`: `pow_bernoulli`. `Reals/Axioms`: `archimedes`.
  `Analysis/LimitAlgebra`: `Un_cv_bounded` (a truncated bound).
  `Combinatorics/NatPow`: `nat_pow_lt_exp`, `nat_pow_le_exp`.

Quince lacks L1 to L18: it has no bound on `Σ sin(nx)/n`, no partial sum
of a single cosine, no linearity of `fourier_partial` as a named lemma
(`fourier_coef_minus` is the nearest), and no divergent example.

**Obstacles.**

- No uniform boundedness, Baire category or choice enters. The goal of L18
  is a negation, so the truncation of `Un_cv_bounded` strips.
- `fejer_example` is the first projection of `fejer_example_cv`, a sum
  found by `sum_cv_compare` (through `R_complete`); keep `fejer_example_cv`
  transparent or state its property as a lemma, since L14 and L15 need
  `infinite_sum (fun k => fejer_example_term k x) (fejer_example x)`.
- In L7 the frequency `INR (N + N) - INR (S n)` is a real number. L10 wants
  `cos (INR j * x)` with `j : nat`; rewrite the frequency as
  `INR (N + N - S n)` for `n < N` before applying L10.
- `nat_pow 2 (nat_pow 4 k)` computes only for small `k`. `fejer_block 2` is
  `65536` in unary; do not let `cbn` or `exact _` unfold `fejer_block` at a
  variable or at `2`. Prove L9's gap as `2^(4^k + 1) < 2^(4 · 4^k)`, from
  `nat_pow_lt_exp` of `Combinatorics/NatPow` (`nat_pow_le_exp` for
  `fejer_block_lt`), and move to `R` with `INR_nat_pow` in L17.
- L5 needs a case split on `x` (zero, or the sign after reduction);
  `ExcludedMiddle` is already a hypothesis of every Fourier file.

**Split.** Three sessions.

- (c1b1): L1 to L9, the sine sums, the polynomials and the blocks. No
  measure theory. Proposed files `Fourier/SineSums.v` (L1 to L5) and
  `Fourier/FejerPolynomial.v` (L6 to L9). No source locator: written here.
- (c1b2): L10 to L13, partial sums at `0`. Proposed file
  `Fourier/PartialSumOrigin.v`. Needs (c1b1) for L13 only.
- (c1b3): L14 to L18, the example. Proposed file `Fourier/FejerExample.v`.
  The statement: the notes, the sentence after Theorem 174, p. 85; Axler,
  section 11A, Exercise 11 (d), p. 354.

**Faults in the source.** The row's source does not support a proof: the
notes' p. 85 asserts the fact in one sentence, with no construction, proof
or reference, and `∫ |D_N| ∼ log N` (Remark 175, p. 86) is asserted, not
proved. Checked by reading pp. 85 and 86 on the rendered pages and by
searching the notes' text for "diverge" and "Uniform Boundedness". A better
Sources cell would name a work that proves the example; none is stored.

**Checked against.** The notes, pp. 85–86 (rendered pages), p. 17 (page
text); Axler, p. 354 (rendered pages), p. 190 (page text); Lebl, *Basic
Analysis II*, version 6.3, p. 195 (page text). The Quince declarations named
were found by `git grep` at `2c4ebfcd`, and the statements typecheck there,
with their proofs `Admitted` unless the hint says a proof compiled, in a
scratch file outside the repository.

## Fourier series (c3)

A short section. Lebl's proof of 11.8.10 (pp. 202–203)
is complete for a complex `f`, and Quince's real theorems give the complex
forms part by part.

**Statements.**

- F1. Lebl, Theorem 11.8.10, p. 202: let `x` be fixed and `f` a
  `2π`-periodic function, Riemann integrable on `[−π, π]`. If there are
  `δ > 0` and `M` with `|f(x + t) − f(x)| ≤ M|t|` for all `t ∈ (−δ, δ)`,
  then `lim_{N→∞} s_N(f; x) = f(x)`.
- F2. Lebl, Corollary 11.8.11, p. 202: let `f` be `2π`-periodic and Riemann
  integrable on `[−π, π]`. If there are `x ∈ R` and `δ > 0` such that `f` is
  continuous piecewise smooth on `[x − δ, x + δ]`, then
  `lim_{N→∞} s_N(f; x) = f(x)`. A function `f : [a, b] → C` is continuous
  piecewise smooth if it is continuous and there are points
  `x_0 = a < x_1 < ⋯ < x_k = b` such that `f` restricted to each
  `[x_j, x_{j+1}]` is continuously differentiable up to the endpoints
  (p. 202). The partial sums `s_N` and the coefficients `c_n` are defined on
  p. 194, for a complex-valued integrable `f`.

Departures, on purpose. `f : R -> C` has integrable parts for
`circle_measure`, which is wider than Riemann integrable; `s_N` is
`cfourier_partial` of (b4), L9. L2's hypothesis is the one the present real
corollary has: continuity near `x` and a derivative bounded by `B` on each
side of `x`. Lebl's hypothesis implies it after shrinking `δ` so that `x` is
the only breakpoint in the interval.

**Route.** Lebl proves 11.8.10 on pp. 202–203 from the Dirichlet kernel and
the Riemann–Lebesgue lemma (his 11.8.9), and leaves 11.8.11 as an exercise
("The proof of the corollary is left as an exercise.", p. 202; Exercise
11.8.3, p. 206). Neither proof needs repeating.

1. By (b4)'s L9 the parts of `cfourier_partial f N x` are
   `fourier_partial (Re ∘ f) N x` and `fourier_partial (Im ∘ f) N x`.
2. The parts of `f` satisfy the real hypotheses: `Rabs_Re_le` and
   `Rabs_Im_le` bound `|Re (f(x + t) − f(x))|` and the imaginary part by
   `Cmod (f(x + t) − f(x))`, and bound the parts of a derivative `l` by
   `Cmod l`.
3. Apply `fourier_pointwise_lipschitz` (for L1) or
   `fourier_pointwise_one_sided` (for L2) to each part and join with
   `C_cv_of_parts`.

**Lemmas in build order.** In a section with
`` `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} `` and the two local
instances.

L1. F1. L2. F2.

```coq
Theorem cfourier_pointwise_lipschitz (f : R -> C) `{!IsCIntegrable circle_measure f}
  (hr : periodic (fun t => Re (f t))) (hi : periodic (fun t => Im (f t)))
  (x d M : R) (hd : 0 < d)
  (hL : forall t, Rabs t < d -> Cmod (f (x + t) - f x) ≤ M * Rabs t)
  : C_cv (fun N => cfourier_partial f N x) (f x).

Corollary cfourier_pointwise_one_sided (f : R -> C) `{!IsCIntegrable circle_measure f}
  (hr : periodic (fun t => Re (f t))) (hi : periodic (fun t => Im (f t)))
  (x d B : R) (hd : 0 < d)
  (hc : forall t, x - d < t -> t < x + d
     -> continuity_pt (fun s => Re (f s)) t * continuity_pt (fun s => Im (f s)) t)
  (hl : forall t, x - d < t -> t < x
     -> {l : C & (derivable_pt_lim (fun s => Re (f s)) t (Re l)
                  * derivable_pt_lim (fun s => Im (f s)) t (Im l) * (Cmod l ≤ B))%type})
  (hu : forall t, x < t -> t < x + d
     -> {l : C & (derivable_pt_lim (fun s => Re (f s)) t (Re l)
                  * derivable_pt_lim (fun s => Im (f s)) t (Im l) * (Cmod l ≤ B))%type})
  : C_cv (fun N => cfourier_partial f N x) (f x).
```

`cfourier_partial` is (b4)'s. No
separate test: each statement is the conjunction of two instances of a
present theorem.

**Already in Quince.** `Fourier/Pointwise`: `fourier_pointwise_lipschitz`
(for an integrable periodic real `f` with `Rabs (f (x + t) - f x) ≤ M * Rabs
t` for `Rabs t < d`), `fourier_pointwise_one_sided` (continuity on
`(x − d, x + d)` and a derivative bounded by `B` on each side), and
`fourier_pointwise_jump`. `Analysis/ComplexModulus`: `Cmod`, `Rabs_Re_le`,
`Rabs_Im_le`. `Analysis/ComplexCauchy`: `C_cv`, `C_cv_of_parts`.
`Measure/ComplexIntegral`: `IsCIntegrable`. `Fourier/Periodic`: `periodic`
(for real functions only, hence the two hypotheses `hr` and `hi`). Quince
lacks the complex partial sum, which is (b4)'s L1 to L9.

**Obstacles.** None beyond (b4)'s. The row's "over (c1) and (c2)" is not the
whole dependency: the statement cannot be written without the complex
partial sum, so (c3) also waits on (b4a).

**Split.** One session, after (b4a).

- (c3): L1 and L2, in `Fourier/PointwiseComplex.v`. Lebl 11.8.10 and
  11.8.11 (p. 202), with `s_N` and `c_n` from p. 194.

**Faults in the source.** None found. Lebl gives no proof of 11.8.11 (it is
Exercise 11.8.3, p. 206); Quince's real corollary already supplies one.

**Checked against.** Lebl, *Basic Analysis II*, version 6.3, pp. 194,
202–203 (rendered pages), p. 206 (page text). The Quince declarations named
were found by `git grep` at `2c4ebfcd`, and the statements typecheck there,
with their proofs `Admitted` unless the hint says a proof compiled, in a
scratch file outside the repository.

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
   `Cintegral_translate`, `Cintegral_dilate`), `Fourier/TransformUniform`
   (`fourier_transform_uniform`, `integral_window_cv`) and `Fourier/RiemannLebesgueLine`
   (`riemann_lebesgue_line`).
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
7. Axler's almost-everywhere form landed as (a4b) on 2026-11-06, `Fourier/GaussL1`
   (`gauss_approx_l1_real`, `gauss_approx_l1`), with its steps on the plane in
   `Measure/ShearedPlane` (`integrable_sheared_gen`), `Measure/ShearedPlaneLimit` (`plane_iterated_cv`) and `Fourier/InversionAE` (`fourier_inversion`,
   `fourier_injective`). `gauss_approx_l1_real` is Tonelli on the sheared integrand, then step 1's
   continuity of translation and dominated convergence (`plane_iterated_cv`); a subsequence
   converges almost everywhere (`ae_subseq_of_l1_cv`).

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

- **`F` integrable on the plane, the hard step of (a4b).** Applying `plane_finite` to the section
  integral of `|h|`, for one `h` with `IsIntegrable lebesgue h`, did not end in 90 s, and one binder
  could not give `h`, choice and the inner integral the levels Fubini and translation want. What
  ended it: separate-hypothesis lemmas (`sheared_plane`, `integrable_sheared_aux`), `integrable_lift`
  at each use of `h`, and `choice_relevel`, `integral_relevel` and `Un_cv_relevel`. Pitfalls.md,
  Universes, has the forms.

**Split.** (a1), landed; (a2) `Fourier/Transform`: definition, bound, continuity, decay,
translation and dilation, multiplication formula; (a3) the Gaussian, landed; (a4a) inversion at a
continuity point, landed; (a4b) the `L¹` limit and inversion almost everywhere, landed.

**Checked against.** Axler, pp. 363–375 (text; pp. 365, 374 and 375
rendered); Mathlib's `Analysis/Fourier/Inversion.lean`, module docstring
and statement names (source, master branch, fetched 2026-10-21; docstring reread 2026-11-06 at the
pinned checkout). Axler's 11.74, 11.76 and 11.80 reread in the extracted text, pp. 388 to 390 of
the PDF, 2026-11-06.

## Fourier transform (a1b)

A short section. The present proof of the `p = 1` case
generalises line by line, and a scratch file holds complete proofs of all
four statements below; a session can start from them.

**Statements.**

- F1. Axler 7.23, p. 205: let `(X, S, μ)` be a measure space and
  `1 ≤ p ≤ ∞`. If `f ∈ ℒᵖ(μ)` and `f_1, f_2, …` in `ℒᵖ(μ)` satisfy
  `lim_{k→∞} ‖f_k − f‖_p = 0`, then there is a subsequence
  `f_{k_1}, f_{k_2}, …` with `lim_{m→∞} f_{k_m}(x) = f(x)` for almost every
  `x ∈ X`.

Departures, on purpose. Quince has `p = ∞` as a separate class (`IsLinf`,
`linf_norm`), so F1 is two theorems: L2 for a real `p ≥ 1` and L3, L4 for
`p = ∞`. At `p = ∞` the whole sequence converges almost everywhere (L3),
which is more than F1 says; L4 restates it in F1's shape.

**Route.** Axler's proof of 7.23 (p. 205) takes a subsequence with
`Σ_{m=2}^{∞} ‖f_{k_m} − f_{k_{m−1}}‖_p < ∞` and refers to the proof of 7.20
(pp. 204–205) for the rest. Quince's proof of the `p = 1` case
(`ae_subseq_of_l1_cv`) is a variant: it chooses the subsequence with
`‖f_{k_m} − f‖ < (1/2)^m` and sums the differences from the limit, so that
the limit of the subsequence is `f` with no further argument. Follow that.

1. L1: the sums `Σ_{j<K} |d_j|` are in `Lᵖ`, from `abs_sum_lintegral` and
   `lp_norm_le_of_lintegral`, with no recursion through `IsLp`.
2. L2: `ae_subseq_of_l1_cv`'s proof with `lp_norm mu p` for the integral of
   the absolute value, `islp_minus` and `lp_norm_abs`, and `ae_cauchy mu p
   hp`, which was already general in `p`.
3. L3: for each `n`, `|F_n − G| ≤ ‖F_n − G‖_∞` off a null set (`linf_ae`);
   `ae_countable` joins the null sets, and off their union the convergence
   of the norms is the convergence of the values.

**Lemmas in build order.** In a section with
`` `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X} `{!IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu} ``,
as `Measure/L1Subsequence` has. All four proofs compiled in a scratch file; the two short ones are shown.

L1. `Σ_{j<K} |d_j| ∈ Lᵖ`.

```coq
Lemma islp_abs_sum (p : R) (hp : 1 ≤ p) (d : nat -> X -> R) (hd : forall j, IsLp mu p (d j))
  (K : nat)
  : IsLp mu p (abs_sum d K).
Proof.
  destruct (abs_sum_lintegral mu p hp d hd K) as [m l].
  pose proof (sum_range_nonneg _ K (fun j _ => lp_norm_nonneg mu p (d j))) as s0.
  exact (lp_norm_le_of_lintegral mu p hp (abs_sum d K) _ s0 l).1.
Qed.
```

L2. F1 for a real `p ≥ 1`, with a test: at `p = 1` its hypothesis is that of
`ae_subseq_of_l1_cv`.

```coq
Theorem ae_subseq_of_lp_cv (p : R) (hp : 1 ≤ p) (F : nat -> X -> R)
  `{hF : forall n, IsLp mu p (F n)} (G : X -> R) `{!IsLp mu p G}
  (hc : Un_cv (fun n => lp_norm mu p (fun x => F n x - G x)) 0)
  : {phi : nat -> nat & prod (increasing_index phi)
      (ae mu (fun x => Un_cv (fun k => F (phi k) x) (G x)))}.

Example lp_norm_one_minus (F G : X -> R)
  : lp_norm mu 1 (fun x => F x - G x) = integral mu (fun x => Rabs (F x - G x))
  := lp_norm_one mu (fun x => F x - G x).
```

L3. F1 at `p = ∞`, for the whole sequence. L4. The same in F1's shape.

```coq
Theorem ae_cv_of_linf_cv (F : nat -> X -> R) `{hF : forall n, IsLinf mu (F n)}
  (G : X -> R) `{!IsLinf mu G}
  (hc : Un_cv (fun n => linf_norm mu (fun x => F n x - G x)) 0)
  : ae mu (fun x => Un_cv (fun n => F n x) (G x)).

Corollary ae_subseq_of_linf_cv (F : nat -> X -> R) `{hF : forall n, IsLinf mu (F n)}
  (G : X -> R) `{!IsLinf mu G}
  (hc : Un_cv (fun n => linf_norm mu (fun x => F n x - G x)) 0)
  : {phi : nat -> nat & prod (increasing_index phi)
      (ae mu (fun x => Un_cv (fun k => F (phi k) x) (G x)))}.
Proof.
  refine (idmap; (_, ae_cv_of_linf_cv F G hc)).
  intros k. exact (leq_refl _).
Qed.
```

**Already in Quince.** `Measure/L1Subsequence`: `null_index` (an index past
`m` where a null sequence is below `(1/2)^k`), `ae_subseq_of_l1_cv` (F1 at
`p = 1`, with `integral mu (fun x => Rabs (F n x - G x))` for the norm).
`Measure/LpSums`: `abs_sum`, `abs_sum_lintegral`, `lp_norm_le_of_lintegral`.
`Measure/LpTelescope`: `gap`, `ae_cauchy`. `Measure/LpComplete`:
`geometric_tail`, `lp_cauchy_limit`. `Measure/LpIntegrable`: `IsLp`,
`lp_norm`, `islp_minus`, `lp_norm_abs`, `lp_norm_one`, `lp_norm_nonneg`.
`Measure/EssentialSup`: `IsLinf`, `linf_norm`, `linf_ae`.
`Measure/LinfIntegrable`: `islinf_minus`. `Measure/LinfComplete`:
`linf_cauchy_limit`. `Measure/AELimit`: `ae_countable`.
`Measure/AlmostEverywhere`: `ae`, `ae_mono`. `Analysis/MonotoneSubsequence`:
`increasing_index`. `Hierarchy/RangeSum`: `sum_range_nonneg`. Quince lacks
only L1 to L4.

**Obstacles.** The universe trap of `Measure/LpSums` (see (b4), Obstacles):
`IsLp` of `abs_sum d K` must not be proved by induction through `islp_plus`;
L1's proof above avoids it. The index of the subsequence is chosen by
`null_index`, a bounded search under `ExcludedMiddle`, so no choice
principle is needed, as in the `p = 1` case.

**Split.** One session.

- (a1b): L1 to L4, in `Measure/LpSubsequence.v`. Axler 7.23 (p. 205), with
  7.20 (p. 204) for the proof it refers to.

**Faults in the source.** None in the statement. A gap in the proof: Axler
proves 7.23 by "An examination of the proof of 7.20", and that proof opens
"The case p = ∞ is left as an exercise for the reader." (p. 204), so the
book gives no proof of 7.23 at `p = ∞`. L3 fills it. Checked on the rendered
pp. 204 and 205.

**Checked against.** Axler, pp. 204–205 (rendered pages). The Quince
declarations named were found by `git grep` at `2c4ebfcd`, and the
statements typecheck there, with their proofs `Admitted` unless the hint
says a proof compiled, in a scratch file outside the repository.

## Fourier transform (a2c)

A short section: the source gives complete computations.

Conventions for this hint and the five after it, through "Fourier transform (b3b)": a complex function is `R -> C` with
`IsCIntegrable lebesgue f`; `fourier_char t x` is `e^{−2πitx}`;
`fourier_transform f t` is `Cintegral lebesgue (fun x => f x * fourier_char t x)`.
Sections take `` `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} ``
unless a row says otherwise, as `Fourier/Transform.v` does. Each numbers its own forms (F1, …) and lemmas (L1, …).

**Statements.** Axler, section 11C.

- F1. 11.48 (a), p. 363: for `b ≤ c` and `t ∈ R`, the transform of
  `χ_[b, c]` at `t` is `i (e^{−2πict} − e^{−2πibt}) / (2πt)` if `t ≠ 0`,
  and `c − b` if `t = 0`.
- F2. 11.48 (b), p. 364: for `f(x) = e^{−2π|x|}`,
  `f̂(t) = 1 / (π (t² + 1))`.
- F3. 11.57, p. 367: for `y > 0` and `g(t) = e^{−2πy|t|}`,
  `ĝ(t) = (1/π) · y / (t² + y²)`.
- F4. 11.56 with 11.58, p. 367: for `y > 0`, `x ∈ R` and
  `h(t) = e^{−2πy|t|} e^{2πixt}`, `ĥ(t) = (1/π) · y / ((t − x)² + y²)`.
- F5. 11.78 with 11.79, p. 374, for the kernel
  `P_y(x) = (1/π) · y / (x² + y²)` of 11.68, p. 370: for `y > 0`,
  `(P_y)^(x) = e^{−2πy|x|}` for all `x ∈ R`.
- F6. The paragraph after the proof of 11.76, p. 374: if `f ∈ L¹(R)`
  and `f̂ ∈ L¹(R)`, then `f` can be modified on a set of measure zero
  to become a uniformly continuous function on `R`.

**The source's proofs.** Each is on the page of its statement. F1 is one
integral of an exponential. F2 splits the line at `0` and integrates two
exponentials. F3 is F2 with the dilation rule 11.55 (c), and F4 is F3
with the modulation rule 11.55 (b) (both p. 367). F5 applies the
inversion formula 11.76 to `e^{−2πy|t|}`, whose transform is `P_y` by
F3, and then uses continuity to pass from almost every `x` to every `x`.
F6 is 11.76 with 11.49. A session can follow them.

**Gaps a session meets in Quince.**

- G1. Axler integrates complex exponentials. Quince has no fundamental
  theorem for complex-valued functions, so F1 and F2 go through real and
  imaginary parts: `fourier_char_parts` gives `cos (2π t x)` and
  `− sin (2π t x)`. For F1, `lebesgue_riemann_closed_on` turns each part
  into a Riemann integral over `[b, c]`, and `FTC_Riemann` evaluates it.
- G2. F2 is an integral over the whole line. L1 below is the bridge
  from an improper Riemann integral to the Lebesgue integral: both
  `integral_piece_cv` and `integral_window_cv` take the limit over the
  windows `[−n, n)`, and `piece h a c x` is `rind (ico a c) x * h x`, so
  `UL_sequence` identifies the two limits. The imaginary part of F2 is
  the integral of an odd function, which `integral_reflect` shows equals
  its own negative. The real part is twice the half-line integral L2:
  write the even integrand as `G(x) + G(−x)` off the point `0`, with
  `G(x) = e^{−2πx} cos (2πtx)` for `x ≥ 0` and `0` for `x < 0`, and get
  `is_improper G` from `improper_to_zero`, L2 and `improper_of_halves`.
  L2 itself is `improper_from_primitive` with the primitive
  `e^{−2πx} (t sin (2πtx) − cos (2πtx)) / (2π (1 + t²))`.
- G3. F3 needs `exp_abs y x = exp_abs 1 (y * x)` for `y > 0` and
  `fourier_dilate`; F4 is `fourier_modulate`, where
  `Cconj (fourier_char x s)` is `e^{2πixs}`.
- G4. F5 needs `P_y` integrable. Quince has `arctan` and its derivative
  but no limit of `arctan` at infinity and no integral of
  `atan_density` over the line: L8 and L9. L9 is direct from the
  definition of `is_improper`: `atan_density` is continuous
  (`continuity_atan_density`), `FTC_Riemann` gives
  `arctan B − arctan A` on `[A, B]`, and L8 with `arctan_opp` gives the
  limit `π`. L10 follows from `integrable_improper`,
  `poisson_kernel y x = / (pi * y) * atan_density (x / y)` and
  `integrable_dilate`.
- G5. For F5 Quince does better than the source's last step:
  `fourier_inversion_at` holds at every continuity point, and
  `exp_abs y` is continuous, so the equality holds at every point with
  no almost-everywhere step. Its hypothesis
  `IsCIntegrable lebesgue (fourier_transform f)` comes from F3 and L10.
  The result is `exp_abs y (− x)`, which is `exp_abs y x`.
- G6. F6 is stated as a pair, a deliberate departure from the source's
  wording: `f` equals `x ↦ (f̂)^(−x)` almost everywhere
  (`fourier_inversion`, with `Cconj_fourier_char` and
  `fourier_char_comm` to recognise the integrand), and that function is
  uniformly continuous (`fourier_transform_uniform` applied to
  `fourier_transform f`).

**Starts from.** `Fourier/Transform.v`: `fourier_char`,
`fourier_char_parts`, `Cconj_fourier_char`, `fourier_transform`,
`fourier_modulate`, `fourier_dilate`. `Fourier/Multiplication.v`:
`fourier_char_comm`. `Fourier/TransformUniform.v`:
`fourier_transform_uniform`, `integral_window_cv`.
`Fourier/Inversion.v`: `fourier_inversion_at`. `Fourier/InversionAE.v`:
`fourier_inversion`. `Analysis/ImproperLine.v`: `is_improper`,
`improper_of_halves`. `Analysis/Improper.v`: `is_improper_from`.
`Analysis/ImproperPiecewise.v`: `improper_to_zero`,
`improper_from_primitive`. `Analysis/ImproperExp.v`: `exp_decay`,
`improper_exp_decay` (the model for L2). `Analysis/Arctan.v`: `arctan`,
`arctan_bounds`, `tan_arctan`, `arctan_tan`, `arctan_opp`,
`tan_strict_incr`, `derivable_pt_lim_arctan`. `Analysis/Pi.v`:
`atan_density`, `continuity_atan_density`. `Analysis/FTC.v`:
`FTC_Riemann`. `Analysis/Sequences.v`: `UL_sequence`.
`Measure/LebesgueRiemann.v`: `piece`. `Measure/LebesgueContinuous.v`:
`lebesgue_riemann_closed_on`. `Measure/IntegralDilate.v`:
`integral_dilate`, `integral_reflect`, `integrable_dilate`.
`Probability/DensityMeasure.v`: `integral_piece_cv`.
`Probability/DensityIntegrable.v`: `integrable_improper`.
`Measure/IndicatorReal.v`: `rind`.

Quince lacks the kernel `poisson_kernel`, the function `exp_abs`, every
lemma below, and any explicit transform other than those of Gaussians
(`Fourier/Gaussian.v`, `fourier_gaussian`; `Fourier/GaussKernel.v`,
`fourier_gauss_damped`).

**Statements, typechecked.**

```coq
Definition poisson_kernel (y x : R) : R := / pi * (y / (x * x + y * y)).

Definition exp_abs (y x : R) : R := exp (- (2 * pi * y * Rabs x)).

Example poisson_kernel_at_zero (y : R) : poisson_kernel y 0 = / pi * (y / (0 * 0 + y * y))
  := idpath.
```

L1. An integrable `h` with improper Riemann integral `l` over the line
has Lebesgue integral `l`.

```coq
Lemma integral_of_improper (h : R -> R) `{!IsIntegrable lebesgue h} (l : R)
  (hl : is_improper h l)
  : integral lebesgue h = l.
```

L2. `∫_0^∞ e^{−2πx} cos (2πtx) dx = 1 / (2π (1 + t²))`.

```coq
Lemma improper_exp_cos (t : R)
  : is_improper_from (fun x => exp_decay (2 * pi) x * cos (2 * pi * (t * x))) 0
      (/ (2 * pi * (1 + t * t))).
```

L3 (F1). The transform of the indicator of `[b, c]`.

```coq
Theorem fourier_interval (b c t : R) (hbc : b ≤ c) (ht : t <> 0)
  : fourier_transform (fun x => C_of_R (rind (closed_interval b c) x)) t
    = Ci * (fourier_char t c - fourier_char t b) * C_of_R (/ (2 * pi * t)).

Theorem fourier_interval_zero (b c : R) (hbc : b ≤ c)
  : fourier_transform (fun x => C_of_R (rind (closed_interval b c) x)) 0 = C_of_R (c - b).
```

L4. `e^{−2πy|x|}` is integrable for `y > 0`.

```coq
Global Instance integrable_exp_abs (y : R) (hy : 0 < y) : IsIntegrable lebesgue (exp_abs y).
```

L5 (F2), L6 (F3), L7 (F4).

```coq
Theorem fourier_exp_abs_one (t : R)
  : fourier_transform (fun x => C_of_R (exp_abs 1 x)) t = C_of_R (/ (pi * (t * t + 1))).

Theorem fourier_exp_abs (y t : R) (hy : 0 < y)
  : fourier_transform (fun x => C_of_R (exp_abs y x)) t = C_of_R (poisson_kernel y t).

Theorem fourier_exp_abs_modulate (y x t : R) (hy : 0 < y)
  : fourier_transform (fun s => Cconj (fourier_char x s) * C_of_R (exp_abs y s)) t
    = C_of_R (poisson_kernel y (t - x)).
```

L8. `arctan b → π/2` as `b → ∞`. L9. `∫_{−∞}^{∞} dx / (1 + x²) = π`.
L10. `P_y` is integrable.

```coq
Lemma arctan_cv_infty (eps : R) (he : 0 < eps)
  : merely {B : R & forall b, B ≤ b -> Rdist (arctan b) (pi / 2) < eps}.

Lemma improper_atan_density : is_improper atan_density pi.

Global Instance integrable_poisson_kernel (y : R) (hy : 0 < y)
  : IsIntegrable lebesgue (poisson_kernel y).
```

L11 (F5), L12 (F6).

```coq
Theorem fourier_poisson_kernel (y t : R) (hy : 0 < y)
  : fourier_transform (fun x => C_of_R (poisson_kernel y x)) t = C_of_R (exp_abs y t).

Theorem fourier_inverse_uniform (f : R -> C) `{!IsCIntegrable lebesgue f}
  `{!IsCIntegrable lebesgue (fourier_transform f)}
  : prod (ae_eq lebesgue f (fun x => fourier_transform (fourier_transform f) (- x)))
         (forall eps, 0 < eps -> merely {d : R & prod (0 < d) (forall u v, Rabs (u - v) < d
            -> Cmod (fourier_transform (fourier_transform f) (- u)
                     - fourier_transform (fourier_transform f) (- v)) < eps)}).
```

**Tested by hand.** L3 at `b = c`: both sides are `0`. L3 at `b = 0`,
`c = 1`, `t = 1/2`: the integral of `e^{−πix}` over `[0, 1]` is
`−2i/π`, and the formula gives `i (−1 − 1) / π`. L3's real and
imaginary parts are `(sin 2πtc − sin 2πtb) / (2πt)` and
`(cos 2πtc − cos 2πtb) / (2πt)`, which are the integrals of
`cos (2πtx)` and `− sin (2πtx)`. L5 at `t = 0`: `∫ e^{−2π|x|} dx = 1/π`.
L6 at `y = 1` is L5, and at `t = 0` gives `1 / (πy)`. L2 is
`a / (a² + b²)` at `a = 2π`, `b = 2πt`. L11 at `t = 0` says
`∫ P_y = 1`, which agrees with L9: `(1 / (πy)) · y · π = 1`.

**Split.**

- (a2c)(x1): L1–L7, forms F1–F4 (Axler 11.48, p. 363–364; 11.56–11.58,
  p. 367). One file for L1 and L2 next to `Analysis/ImproperExp.v` and
  `Probability/DensityIntegrable.v`, one Fourier file for the rest.
- (a2c)(x2): L8–L10, the kernel (Axler 11.68, p. 370; 11.69 (b),
  p. 371). It depends on nothing else in this row, and (a4c) needs it,
  so it can go first.
- (a2c)(x3): L11–L12, forms F5 and F6 (Axler 11.76–11.79, p. 374), over
  (x1) and (x2).

**Checked against.** Axler, pp. 363–364, 367, 370–371, 374 (rendered pages).
The Quince declarations named were found by `git grep` at `2c4ebfcd`, and
the statements typecheck there, with their proofs `Admitted` unless the hint
says a proof compiled, in a scratch file outside the repository.

## Fourier transform (a3b)

**Statements.** Axler, Exercises 11C, Exercise 8, p. 378.

- F1. Suppose `f ∈ L¹(R)` and `n ∈ Z⁺`. Define `g(x) = xⁿ f(x)`. If
  `g ∈ L¹(R)`, then `f̂` is `n` times continuously differentiable on
  `R` and `(f̂)⁽ⁿ⁾(t) = (−2πi)ⁿ ĝ(t)` for all `t ∈ R`.

The case `n = 1` is Axler's 11.50, p. 365, which Quince has as
`fourier_deriv`. The exercise has no proof in the source.

Departure, on purpose. Quince has no derivative of a complex-valued
function of a real variable; `fourier_deriv` states a pair of
`derivable_pt_lim`, one for the real part and one for the imaginary
part. The forms below keep that shape. They state "`n` times
continuously differentiable" as a tower: with
`D_k(t) = (−2πi)^k (x^k f)^(t)`, `D_0 = f̂`, `D_k' = D_{k+1}` for
`k < n`, and every `D_k` with `k ≤ n` is uniformly continuous. This
gives the exercise's formula at every order `k ≤ n`, not only at `n`;
the proof is the same.

**Route.**

1. `|x^k| ≤ 1 + |x^n|` for `k ≤ n` (L1): if `|x| ≤ 1` the left side is
   at most `1`, and otherwise `|x|^k ≤ |x|^n`.
2. So `x^k f` is integrable for `k ≤ n` (L2): it is measurable, and
   each of its parts is dominated by the sum of the absolute values of
   the same part of `f` and of `xⁿ f`.
3. Apply `fourier_deriv` to `x^k f` for `k < n`. Its second hypothesis
   is the integrability of `x · (x^k f)`, which is `x^{k+1} f` after
   `C_of_R_mult` and associativity; the two are not convertible, so
   transport along a pointwise equality.
4. Multiply by the constant `(−2πi)^k` (L4): the real part of `c · F` is
   `Re c · Re F − Im c · Im F`, and likewise the imaginary part, so the
   derivative rules for sums and constant multiples apply.
5. Steps 3 and 4 give `D_k' = D_{k+1}` (L5). Each `D_k` is a constant
   times a transform of an integrable function, so
   `fourier_transform_uniform` gives uniform continuity (L6).

**Lemmas in build order.**

The weighted function and the tower.

```coq
Definition pow_weighted (f : R -> C) (k : nat) (x : R) : C := C_of_R (pow x k) * f x.

Example pow_weighted_S (f : R -> C) (k : nat) (x : R)
  : pow_weighted f (S k) x = C_of_R (x * pow x k) * f x := idpath.

Definition fourier_deriv_term (f : R -> C) (k : nat) (t : R) : C
  := npow (- (C_of_R (2 * pi) * Ci)) k * fourier_transform (pow_weighted f k) t.

Example fourier_deriv_term_S `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}
  (f : R -> C) (k : nat) (t : R)
  : fourier_deriv_term f (S k) t
    = - (C_of_R (2 * pi) * Ci) * npow (- (C_of_R (2 * pi) * Ci)) k
      * fourier_transform (pow_weighted f (S k)) t
  := idpath.
```

L1. `|x^k| ≤ 1 + |x^n|` for `k ≤ n`.

```coq
Lemma Rabs_pow_le_ends (x : R) (k n : nat) (h : (k <= n)%nat)
  : Rabs (pow x k) ≤ 1 + Rabs (pow x n).
```

L2. If `f` and `xⁿ f` are integrable, so is `x^k f` for `k ≤ n`.

```coq
Lemma cintegrable_pow_weighted (f : R -> C) (n : nat) `{!IsCIntegrable lebesgue f}
  `{!IsCIntegrable lebesgue (pow_weighted f n)} (k : nat) (h : (k <= n)%nat)
  : IsCIntegrable lebesgue (pow_weighted f k).
```

L3. `D_0 = f̂`.

```coq
Lemma fourier_deriv_term_0 (f : R -> C) (t : R)
  : fourier_deriv_term f 0%nat t = fourier_transform f t.
```

L4. `fourier_deriv` after multiplying by a constant `c`.

```coq
Lemma fourier_deriv_scal (c : C) (f : R -> C) `{!IsCIntegrable lebesgue f}
  `{!IsCIntegrable lebesgue (fun x => C_of_R x * f x)} (t : R)
  : prod (derivable_pt_lim (fun s => Re (c * fourier_transform f s)) t
            (Re (c * (- (C_of_R (2 * pi) * Ci)
                      * fourier_transform (fun x => C_of_R x * f x) t))))
         (derivable_pt_lim (fun s => Im (c * fourier_transform f s)) t
            (Im (c * (- (C_of_R (2 * pi) * Ci)
                      * fourier_transform (fun x => C_of_R x * f x) t)))).
```

L5 (F1, the derivatives). `D_k' = D_{k+1}` for `k + 1 ≤ n`.

```coq
Theorem fourier_deriv_pow (f : R -> C) (n : nat) `{!IsCIntegrable lebesgue f}
  `{!IsCIntegrable lebesgue (pow_weighted f n)} (k : nat) (h : (S k <= n)%nat) (t : R)
  : prod (derivable_pt_lim (fun s => Re (fourier_deriv_term f k s)) t
            (Re (fourier_deriv_term f (S k) t)))
         (derivable_pt_lim (fun s => Im (fourier_deriv_term f k s)) t
            (Im (fourier_deriv_term f (S k) t))).
```

L6 (F1, the continuity). Every `D_k` with `k ≤ n` is uniformly
continuous.

```coq
Theorem fourier_deriv_pow_uniform (f : R -> C) (n : nat) `{!IsCIntegrable lebesgue f}
  `{!IsCIntegrable lebesgue (pow_weighted f n)} (k : nat) (h : (k <= n)%nat) (eps : R)
  (he : 0 < eps)
  : merely {d : R & prod (0 < d) (forall s t, Rabs (s - t) < d
      -> Cmod (fourier_deriv_term f k s - fourier_deriv_term f k t) < eps)}.
```

Tested by hand: L1 at `x = 2`, `k = 1`, `n = 2` (`2 ≤ 5`) and at
`x = 1/2`, `k = 1`, `n = 2` (`1/2 ≤ 5/4`). L5 at `n = 1`, `k = 0` is
`fourier_deriv`. For `f(x) = e^{−πx²}`, `f̂ = f` (Axler 11.51,
pp. 365–366), so `f̂'(t) = −2πt e^{−πt²}`. L5 gives
`−2πi (x f)^(t)`, and `(x f)^ = −i · x f` by Exercise 2 of
Exercises 11C (p. 377), so `−2πi · (−i) t e^{−πt²} = −2πt e^{−πt²}`,
which agrees.

**Already in Quince.** `Fourier/TransformDerivative.v`: `fourier_deriv`
(the case `n = 1`; read its statement, since L4 and L5 copy its shape).
`Fourier/TransformUniform.v`: `fourier_transform_uniform`.
`Fourier/Transform.v`: `fourier_transform`. `Measure/ComplexIntegral.v`:
`IsCIntegrable`. `Measure/Integrable.v`: `integrable_dominated`,
`integrable_plus`, `integrable_abs`. `Reals/Pow.v`: `pow`, `pow_abs`,
`pow_incr`, `pow_le_one`, `pow_R1_Rle`. `Hierarchy/Power.v`: `npow`.
`Analysis/Complex.v`: `C_of_R`, `C_of_R_mult`, `Ci`.
`Analysis/TaylorPoly.v`: `derivs_upto`, the real tower over an
interval, whose shape L5 follows for each part.

Quince lacks: any higher derivative of a transform; a notion of
`n` times continuously differentiable for functions `R -> C`.
`Reals/Pow.v` already declares a lemma `pow_mult`, so the weighted
function cannot take that name.

**Obstacles.**

- `pow_weighted f (S k) x` and `C_of_R x * pow_weighted f k x` are
  equal by a ring step, not by conversion. `fourier_deriv` wants the
  second as an instance argument; build the instance by
  `integrable_ae_eq` or by transport along the pointwise path (needs
  `Funext`), and rewrite the transform the same way.
- No classical step beyond what `fourier_deriv` and
  `fourier_transform_uniform` already take.
- `(k <= n)%nat` needs `Spaces.Nat.Core` in the HoTT import line.

**Split.** One node is enough.

- (a3b)(x1): L1–L6 (Axler, Exercises 11C, Exercise 8, p. 378), one
  file next to `Fourier/TransformDerivative.v`.

**Checked against.** Axler, p. 378 (rendered pages), pp. 365–366, 377 (page
text). The Quince declarations named were found by `git grep` at `2c4ebfcd`,
and the statements typecheck there, with their proofs `Admitted` unless the
hint says a proof compiled, in a scratch file outside the repository.

## Fourier transform (a4b2)

**Statements.** Axler, section 11C.

- F1. 11.81, p. 375: for `f, g, h ∈ L¹(R)`,
  `(f ∗ g) ∗ h = f ∗ (g ∗ h)`.

It rests on:

- F2. 11.63, p. 368: for measurable `f, g : R → C`,
  `(f ∗ g)(x) = ∫ f(t) g(x − t) dt` for those `x` for which the
  integral makes sense.
- F3. The unnumbered paragraph before 11.64, p. 369: for
  `f, g ∈ L¹(R)`, `f ∗ g` is defined for almost every `x`, and
  `‖f ∗ g‖₁ ≤ ‖f‖₁ ‖g‖₁`. Only the integrability of `f ∗ g` is needed
  here.
- F4. 11.66, p. 370: for `f, g ∈ L¹(R)`, `(f ∗ g)^ = f̂ ĝ`.

This row gets a full hint. The proof of 11.81 is complete given F4 and
11.80, but the source's proof of F4 is one line that sends the reader
to the circle's 11.44, and F3 is left to the reader. Quince has no
convolution on `R`.

Departures, on purpose. `convolution f g x` is total, because Quince's
`Cintegral` is total; where the section is not integrable its value
carries no meaning. F1 is stated as equality almost everywhere, which
is what equality in `L¹(R)` means.

**Route.**

1. The plane function `(x, t) ↦ f(t) g(x − t)` is integrable (L1). It
   is measurable, and each part is dominated by a sum of four functions
   `|g_j|(x − t) · |f_k|(t)`, where `f_k`, `g_j` run over real and
   imaginary parts. Each of those is `integrable_sheared_gen` with
   `h := |g_j|`, `g := |f_k|` and `e := 1`.
2. `fubini_ae_integrable_l` on each part, with `ae_and`, gives L2;
   `fubini_integrable_l` on each part gives L3, because the real part
   of `convolution f g x` is by definition the integral of the real
   part of the section (the `Example` below).
3. The transform of a convolution (L4). For almost every `x` the
   section is integrable (L2), so `Cintegral_scal` moves
   `fourier_char t x` inside; `integral_ae_eq` on each part replaces
   the outer integrand. The plane function
   `(x, s) ↦ f(s) g(x − s) e^{−2πitx}` is integrable
   (`cintegrable_mult_bounded` on L1), so `Cintegral_fubini` swaps the
   integrals. The inner integral in `x` is the transform of the
   translate `g(· − s)`, which `fourier_translate` evaluates as
   `fourier_char t s * fourier_transform g t`, for every `s`. A last
   `Cintegral_scal` gives `f̂(t) ĝ(t)`.
4. Associativity (L5), following Axler's proof of 11.81: by L3 both
   sides are integrable, by L4 both have transform `f̂ ĝ ĥ`, so the
   difference has transform `0` (`fourier_transform_minus`) and
   `fourier_injective` gives the difference `0` almost everywhere.

**Lemmas in build order.** The section has
`Local Instance ismeasure_prod_lebesgue : IsMeasure (prod_measure lebesgue lebesgue) := ismeasure_prod_measure_sf lebesgue lebesgue exhaustion_lebesgue.`

```coq
Definition convolution (f g : R -> C) (x : R) : C
  := Cintegral lebesgue (fun t => f t * g (x - t)).

Example convolution_re (f g : R -> C) (x : R)
  : Re (convolution f g x) = integral lebesgue (fun t => Re (f t * g (x - t)))
  := idpath.
```

L1. `(x, t) ↦ f(t) g(x − t)` is integrable on the plane.

```coq
Lemma cintegrable_conv_plane (f g : R -> C) `{!IsCIntegrable lebesgue f}
  `{!IsCIntegrable lebesgue g}
  : IsCIntegrable (prod_measure lebesgue lebesgue)
      (fun p : R * R => f (snd p) * g (fst p - snd p)).
```

L2. For almost every `x`, `t ↦ f(t) g(x − t)` is integrable.

```coq
Lemma ae_cintegrable_conv (f g : R -> C) `{!IsCIntegrable lebesgue f}
  `{!IsCIntegrable lebesgue g}
  : ae lebesgue (fun x => IsCIntegrable lebesgue (fun t => f t * g (x - t))).
```

L3 (F3). `f ∗ g` is integrable.

```coq
Global Instance cintegrable_convolution (f g : R -> C) `{!IsCIntegrable lebesgue f}
  `{!IsCIntegrable lebesgue g}
  : IsCIntegrable lebesgue (convolution f g).
```

L4 (F4). `(f ∗ g)^ = f̂ ĝ`.

```coq
Theorem fourier_convolution (f g : R -> C) `{!IsCIntegrable lebesgue f}
  `{!IsCIntegrable lebesgue g} (t : R)
  : fourier_transform (convolution f g) t = fourier_transform f t * fourier_transform g t.
```

L5 (F1). Associativity, almost everywhere.

```coq
Theorem convolution_assoc (f g h : R -> C) `{!IsCIntegrable lebesgue f}
  `{!IsCIntegrable lebesgue g} `{!IsCIntegrable lebesgue h}
  : ae_eq lebesgue (convolution (convolution f g) h) (convolution f (convolution g h)).
```

Tested by hand: L4 at `t = 0` says `∫ (f ∗ g) = (∫ f)(∫ g)`, which is
Fubini with a translation. For `f = g = e^{−πx²}`, completing the
square gives `(f ∗ g)(x) = 2^{−1/2} e^{−πx²/2}`, whose transform by
`fourier_dilate` (with `b = 2^{−1/2}`) is
`2^{−1/2} · 2^{1/2} e^{−2πt²} = e^{−2πt²} = f̂(t)²`, using Axler's
11.51 (pp. 365–366) for `f̂ = f`.

**Already in Quince.** `Fourier/InversionAE.v`: `fourier_injective`
(Axler 11.80, with conclusion `ae_eq lebesgue f (fun _ => 0)`).
`Fourier/Transform.v`: `fourier_translate`, `fourier_transform_minus`,
`cintegrable_fourier`, `cintegrable_translate`.
`Measure/ShearedPlane.v`: `integrable_sheared_gen`, the plane
integrability of `h (fst p - e * snd p) * g (snd p)` for integrable `h`
and nonnegative integrable `g`; `integrable_lift`.
`Measure/Fubini.v`: `fubini_ae_integrable_l`, `fubini_integrable_l`.
`Measure/ComplexFubini.v`: `Cintegral_fubini`.
`Measure/ComplexIntegral.v`: `Cintegral`, `Cintegral_scal`,
`cintegrable_mult_bounded`. `Measure/IntegralAE.v`: `integral_ae_eq`,
`integrable_ae_eq`. `Measure/AlmostEverywhere.v`: `ae`, `ae_eq`.
`Measure/Integrable.v`: `integrable_dominated`.
`Measure/ProductSigmaFinite.v`: `ismeasure_prod_measure_sf`.
`Measure/LebesgueVec.v`: `exhaustion_lebesgue`.
`Fourier/GaussKernel.v`: `gauss_smooth`, the convolution of a real
function with the Gaussian kernel only.

Quince lacks: a convolution of two functions on `R`, its integrability
and the transform of a convolution.

**Obstacles.**

- `Cintegral_scal` and `integral_plus` need integrability, and a
  section `t ↦ f(t) g(x − t)` is integrable only for almost every `x`.
  Every step of route 3 that rewrites under the outer integral is an
  almost-everywhere rewrite through `integral_ae_eq` on the real and
  the imaginary part.
- `integrable_sheared_gen` asks `g ≥ 0`, so it cannot take `f` itself;
  dominate, as route 1 says.
- The Fubini and sheared-plane lemmas fix universe levels that one
  binder of `f` cannot satisfy at once. `Fourier/GaussL1.v` and
  `Measure/ShearedPlane.v` met this and use `integrable_lift` and
  `choice_relevel`; `docs/hints/26-fourier.md`, row (a), "`F`
  integrable on the plane", records it (`pitfalls.md`, Universes:
  measures and σ-algebras).
- The statement of L5 is almost-everywhere equality. Equality at every
  point is not claimed: at a point where a section is not integrable,
  the total integral's value is arbitrary.

**Split.**

- (a4b2)(x1): L1–L3 (Axler 11.63, p. 368; the paragraph before 11.64,
  p. 369).
- (a4b2)(x2): L4–L5 (Axler 11.66, p. 370; 11.81, p. 375), over (x1).

**Checked against.** Axler, pp. 369–370, 375 (rendered pages), pp. 365–366,
368 (page text). The Quince declarations named were found by `git grep` at
`2c4ebfcd`, and the statements typecheck there, with their proofs `Admitted`
unless the hint says a proof compiled, in a scratch file outside the
repository.

## Fourier transform (a4c)

**Statements.** Axler, section 11C.

- F1. 11.74, p. 373: suppose `1 ≤ p < ∞` and `f ∈ Lᵖ(R)`. Then
  `lim_{y↓0} ‖f − P_y f‖_p = 0`.

with the definitions

- F2. 11.68, p. 370: for `y > 0`,
  `P_y(x) = (1/π) · y / (x² + y²)`.
- F3. 11.70, p. 371: for `f ∈ Lᵖ(R)`, `p ∈ [1, ∞]`, and `y > 0`,
  `(P_y f)(x) = ∫ f(t) P_y(x − t) dt`.

and the properties 11.69, p. 371: (a) `P_y(x) > 0`; (b) `∫ P_y = 1`;
(c) `lim_{y↓0} ∫_{|x| ≥ δ} P_y(x) dx = 0` for each `δ > 0`.

What Quince has of 11.74 is the Gaussian kernel at `p = 1`
(`gauss_approx_l1`). The row asks for the Poisson kernel at every
`1 ≤ p < ∞`.

The source's proof (p. 373) is complete but leans on three results:
7.10 (p. 197) for the inequality 11.75, Exercise 23 (a) of section 7A
(p. 201) for the function `h(t) = ∫ |f(x) − f(x − t)|ᵖ dx`, and 11.71
(p. 371), whose own proof is "Adjust the proof of 11.18 to the context
of R". Quince has Exercise 23 (a) (`lp_translate_uniform`,
`lp_translate_small`) and neither 7.10 on a general finite measure nor
11.71. So the route below follows Axler up to his last step and then
replaces 11.71 by a direct estimate.

Departures, on purpose. The forms are for a real `h` first and then for
a complex `f` through its parts, as Quince's `IsCLp` is a pair. The
limit `y ↓ 0` is an `ε`–`δ` statement in `y`, not a sequence. The norm
is of `P_y h − h`, not of `h − P_y h`.

**Route.**

1. Kernel facts (L1–L4): positivity, the bound `P_y ≤ 1 / (πy)`, the
   scaling `P_y(x) = (1/y) P_1(x/y)`, and `∫ P_y = 1`. The last is
   `integral_dilate` on `P_1`, with `∫ P_1 = 1` from (a2c)'s
   `improper_atan_density` and `integral_of_improper`.
2. `(P_y h)(x)` is an integral of an integrable function for every `x`
   (L5): for `p = 1` the kernel is bounded; for `p > 1` use
   `integrable_mult_holder` with `P_y` in `L^q`, `1/p + 1/q = 1`, which
   holds because `P_y^q ≤ (1/(πy))^{q−1} P_y`.
3. Change the variable (L6): `integral_translate`, `integral_reflect`
   and `integral_dilate` with L3 give
   `(P_y h)(x) = ∫ h(x − yu) P_1(u) du`. With `∫ P_1 = 1`,
   `(P_y h)(x) − h(x) = ∫ (h(x − yu) − h(x)) P_1(u) du`.
4. The inequality 11.75 (L7): `|∫ F G|ᵖ ≤ ∫ |F|ᵖ G` for `G ≥ 0` with
   `∫ G = 1`. At `p = 1` it is `integral_abs_le`. For `p > 1` apply
   `holder` to `F G^{1/p}` and `G^{1/q}`.
5. Raise step 3 to the power `p` by step 4, integrate in `x`, and swap
   the integrals by Tonelli (L9):
   `∫ |P_y h − h|ᵖ ≤ ∫ P_1(u) H(yu) du`, where
   `H(v) = ∫ |h(x) − h(x − v)|ᵖ dx`. This is Axler's display after
   11.75, with his `P_y(t) dt` rescaled to `P_1(u) du`.
6. `H ≤ (2 ‖h‖_p)ᵖ` everywhere, and `H(v) < η` for `|v| < δ₀`
   (`lp_translate_uniform`, `lp_translate_small`). Choose `N` with
   `∫_{|u| ≥ N} P_1 < η'` (L10 with `G := P_1`). For `y < δ₀ / (N + 1)`
   split the `u`-integral at `[−N, N)`: the inside is at most `η`, the
   outside at most `(2 ‖h‖_p)ᵖ η'` (L11). This step replaces 11.71 and
   11.69 (c).
7. The complex form (L12): the real part of `cpoisson_integral f y x`
   is `poisson_integral (Re ∘ f) y x` by `Re_mult_real_r`, and
   likewise the imaginary part; `clp_norm_lt_of_parts` joins them.

**Lemmas in build order.** `poisson_kernel` is (a2c)'s.

```coq
Definition poisson_integral (h : R -> R) (y x : R) : R
  := integral lebesgue (fun t => h t * poisson_kernel y (x - t)).

Definition cpoisson_integral (f : R -> C) (y x : R) : C
  := Cintegral lebesgue (fun t => f t * C_of_R (poisson_kernel y (x - t))).

Example cpoisson_integral_re (f : R -> C) (y x : R)
  : Re (cpoisson_integral f y x)
    = integral lebesgue (fun t => Re (f t * C_of_R (poisson_kernel y (x - t))))
  := idpath.
```

L1–L4. `P_y > 0`; `P_y ≤ 1 / (πy)`; `P_y(x) = (1/y) P_1(x/y)`;
`∫ P_y = 1`.

```coq
Lemma poisson_kernel_pos (y x : R) (hy : 0 < y) : 0 < poisson_kernel y x.

Lemma poisson_kernel_le (y x : R) (hy : 0 < y) : poisson_kernel y x ≤ / (pi * y).

Lemma poisson_kernel_scale (y x : R) (hy : 0 < y)
  : poisson_kernel y x = / y * poisson_kernel 1 (x / y).

Lemma integral_poisson_kernel (y : R) (hy : 0 < y)
  : integral lebesgue (poisson_kernel y) = 1.
```

L5. For `h ∈ Lᵖ`, `t ↦ h(t) P_y(x − t)` is integrable for every `x`.

```coq
Lemma integrable_mult_poisson (p : R) (hp : 1 ≤ p) (h : R -> R) `{!IsLp lebesgue p h}
  (y x : R) (hy : 0 < y)
  : IsIntegrable lebesgue (fun t => h t * poisson_kernel y (x - t)).
```

L6. `∫ w(t) P_y(x − t) dt = ∫ w(x − yu) P_1(u) du`.

```coq
Lemma integral_poisson_shift (w : R -> R) `{!IsMeasurableMap w} (y x : R) (hy : 0 < y)
  : integral lebesgue (fun t => w t * poisson_kernel y (x - t))
    = integral lebesgue (fun u => w (x - y * u) * poisson_kernel 1 u).
```

L7. `|∫ F G|ᵖ ≤ ∫ |F|ᵖ G` when `G ≥ 0` and `∫ G = 1`.

```coq
Lemma power_integral_le_weighted (p : R) (hp : 1 ≤ p) (F G : R -> R)
  `{!IsMeasurableMap F} `{!IsIntegrable lebesgue G} (nG : forall u, 0 ≤ G u)
  (iG : integral lebesgue G = 1)
  `{!IsIntegrable lebesgue (fun u => power (Rabs (F u)) p * G u)}
  : power (Rabs (integral lebesgue (fun u => F u * G u))) p
    ≤ integral lebesgue (fun u => power (Rabs (F u)) p * G u).
```

L8. `x ↦ (P_y h)(x)` is measurable, for measurable `h`.

```coq
Lemma measurable_poisson_integral (h : R -> R) `{!IsMeasurableMap h} (y : R)
  : IsMeasurableMap (poisson_integral h y).
```

L9. `P_y h − h` is in `Lᵖ`, and
`∫ |P_y h − h|ᵖ ≤ ∫ P_1(u) (∫ |h(x) − h(x − yu)|ᵖ dx) du`.

```coq
Lemma poisson_lp_integral_le (p : R) (hp : 1 ≤ p) (h : R -> R) `{!IsLp lebesgue p h}
  (y : R) (hy : 0 < y)
  : prod (IsLp lebesgue p (fun x => poisson_integral h y x - h x))
         (lp_integral lebesgue p (fun x => poisson_integral h y x - h x)
          ≤ integral lebesgue (fun u => poisson_kernel 1 u
              * lp_integral lebesgue p (fun x => h x - h (x - y * u)))).
```

L10. The integral of an integrable `G` outside `[−n, n)` tends to `0`.

```coq
Lemma integral_outside_window_small (G : R -> R) `{!IsIntegrable lebesgue G} (eps : R)
  (he : 0 < eps)
  : merely {N : nat & forall n, (N <= n)%nat
      -> Rabs (integral lebesgue (fun u => G u * (1 - rind (ico (- INR n) (INR n)) u))) < eps}.
```

L11 (F1, real). L12 (F1, complex).

```coq
Theorem poisson_approx_lp (p : R) (hp : 1 ≤ p) (h : R -> R) `{!IsLp lebesgue p h}
  (eps : R) (he : 0 < eps)
  : merely {d : R & prod (0 < d) (forall y, 0 < y -> y < d
      -> lp_norm lebesgue p (fun x => poisson_integral h y x - h x) < eps)}.

Theorem cpoisson_approx_lp (p : R) (hp : 1 ≤ p) (f : R -> C) `{!IsCLp lebesgue p f}
  (eps : R) (he : 0 < eps)
  : merely {d : R & prod (0 < d) (forall y, 0 < y -> y < d
      -> clp_norm lebesgue p (fun x => cpoisson_integral f y x - f x) < eps)}.
```

Tested by hand: L2 at `x = 0` is an equality, `P_y(0) = 1 / (πy)`. L3
at `y = 1` is trivial; at `y = 2`, `x = 2`: `P_2(2) = 1 / (4π)` and
`(1/2) P_1(1) = (1/2)(1 / (2π))`. L7 at constant `F = c` is an
equality; at `F = 2 · 1_A` with `∫_A G = 1/2` and `p = 2` it reads
`1 ≤ 2`. L6 at `w = 1` reads `∫ P_y = ∫ P_1`.

**Already in Quince.** `Measure/TranslateContinuous.v`:
`lp_translate_small` (for `|v| < d`,
`lp_norm lebesgue p (fun x => f x - f (x - v)) < eps`) and
`lp_translate_uniform` (that norm is at most `(1 + 1) * lp_norm lebesgue p f`,
and is uniformly continuous in the shift). These are Axler's
Exercise 23 (a) of 7A. `Measure/Holder.v`: `holder`,
`integrable_mult_holder`. `Measure/IntegralLinear.v`:
`integral_abs_le`, `integral_mono`, `integral_plus`, `integral_scal`.
`Measure/IntegralTranslate.v`: `integral_translate`.
`Measure/IntegralDilate.v`: `integral_dilate`, `integral_reflect`.
`Measure/Tonelli.v`: `tonelli_measurable_l`, `tonelli_l`.
`Measure/IntegrableFinite.v`: `measurable_to_real`.
`Measure/AlmostEverywhere.v`: `lintegral_ae_le`.
`Fourier/TransformUniform.v`: `integral_window_cv`, `integrable_window`
(L10 is the first minus the whole). `Measure/LpIntegrable.v`: `IsLp`,
`lp_integral`, `lp_norm`, `islp_minus`. `Measure/LpTranslate.v`:
`islp_translate`. `Measure/LpComplex.v`: `IsCLp`, `clp_norm`,
`clp_norm_lt_of_parts`. `Measure/MeasurableReal.v`:
`measurable_of_continuity_pt`. `Fourier/GaussKernel.v`:
`Re_mult_real_r`. `Fourier/GaussL1.v`: `gauss_approx_l1`, the present
part of 11.74. `Measure/ShearedPlaneLimit.v`: `plane_iterated_cv`, the
`p = 1` version of steps 5 and 6 for any nonnegative integrable kernel,
along one fixed sequence of scales; read it as the model.
`Probability/LpRandom.v`: `lp_norm_le`, Axler's 7.10 on a probability
space only.

Quince lacks: the Poisson kernel and `∫ P_y = 1` (sub-node (a2c)(x2)
has its integrability), the Poisson integral, the inequality L7 for a
density on `R`, and any `Lᵖ` approximate identity for `p > 1`.

**Obstacles.**

- Step 5 applies L7 at each `x`, but
  `u ↦ |h(x − yu) − h(x)|ᵖ P_1(u)` is integrable only for almost every
  `x`. Do the comparison in `ennreal`: bound
  `of_real |…|ᵖ` by the `lintegral` of the right side, which holds
  trivially where that `lintegral` is infinite (`ExcludedMiddle`
  decides) and by L7 elsewhere; then `tonelli_l` swaps with no
  integrability hypothesis, and the finite bound of step 6 brings the
  result back to `integral`. `lintegral_ae_le` is the alternative.
- L8 does not need `Lᵖ`: `integral` is a difference of `to_real` of two
  `lintegral`s, each measurable in `x` by `tonelli_measurable_l` on the
  plane function `(x, t) ↦ h(t) P_y(x − t)`, and `measurable_to_real`
  finishes. `fubini_integrable_l` would need plane integrability, which
  fails for `p > 1`.
- Step 6 integrates `u ↦ P_1(u) H(yu)`, so `H` must be measurable. It
  is continuous: `lp_translate_uniform` gives uniform continuity of the
  norm, and `H` is its `p`-th power; then `measurable_of_continuity_pt`.
- `lp_norm_le` is stated for `pmeasure P`. Using it for L7 would mean
  building the probability measure with density `P_1` first; `holder`
  on Lebesgue measure is shorter.
- `power` takes a real exponent; `p = 1` and `p > 1` are separate cases
  in L5 and L7, and the conjugate exponent `q = p / (p − 1)` exists
  only in the second.
- The row sits "over (a4b)", which is present, but it also needs
  (a2c)(x2). That sub-node has no other prerequisite.

**Split.**

- (a4c)(x1): L1–L4 (Axler 11.68, p. 370; 11.69 (a), (b), p. 371), over
  (a2c)(x2).
- (a4c)(x2): L5, L6, L8 (Axler 11.70, p. 371).
- (a4c)(x3): L7, L9 (Axler 11.75 and the display after it, p. 373;
  7.10, p. 197).
- (a4c)(x4): L10–L12 (Axler 11.74, p. 373).

**Checked against.** Axler, pp. 197, 201, 370–371, 373 (rendered pages). The
Quince declarations named were found by `git grep` at `2c4ebfcd`, and the
statements typecheck there, with their proofs `Admitted` unless the hint
says a proof compiled, in a scratch file outside the repository.

## Fourier transform (b)

**Statements.** Axler, 11.82 (Plancherel, p. 375): for
`f ∈ L¹(R) ∩ L²(R)`, `‖f̂‖₂ = ‖f‖₂`. 11.86 (p. 376) extends `f ↦ f̂`
from the dense `L¹ ∩ L²` to a bounded operator on `L²(R)`, an isometry,
by Exercise 14 of section 6C (p. 171): for a subspace `U` of a normed
space `V`, a Banach space `W` and a bounded linear `S : U → W`, (a) there
is a unique continuous `T : Ū → W` with `T|_U = S`; (b) `T` is bounded
linear with `‖T‖ = ‖S‖`; (c) an example where (a) fails when `W` is only
a normed space. Exercise 13 of 6C (p. 170), (b3b)'s other half: the
metric completion of a normed space (Exercise 16 of 6A) is a vector
space, and a Banach space under a natural norm.

**Route.** (b1) and (b2) are present. (b1), `Fourier/Plancherel`, avoids
both the case `f̂ ∈ L¹` and `f ∗ φ_e → f` in `L²` (`plancherel_damped`,
`pairing_cv`, `damped_increasing_limit`). (b2) built three pieces:

- `Measure/L2Complex`: complex `L²` as pairs of real classes, `L2C mu`,
  with `l2c_inner` (the real part of the complex inner product), its
  module and inner-product instances and `ishilbert_l2c`.
- `Topology/IsometricExtension`: for `i : D → X` with dense image and an
  isometry `F : D → Y` into a complete metric space,
  `isometric_extension_map`, `isometric_extension_at` (agreement on `D`)
  and `isometric_extension_iso`; the value at `u` is the unique `y` of
  `IsExtensionValue` (`extension_value_unique`). It asks only for
  metrics, not linearity.
- `Fourier/PlancherelL2`: the part `L1L2` (with `l1l2_class`),
  `l1_l2_dense` (truncation, from `Measure/L2Truncate`),
  `l1l2_fourier`, `fourier_part_iso`, then `fourier_l2_map` as the
  isometric extension, with `fourier_l2_at`, `fourier_l2_iso`,
  `fourier_l2_norm` and `fourier_l2`.

What is left is (b3) and (b3b).

1. (b3), linearity of the transform on `L²`: `fourier_transform` has no
   additivity or scalar lemma yet; prove them for integrable `g`, then
   for `l1l2_fourier` on sums and real multiples of points of `L1L2`.
   Extend by density: `d2` is `inner_dist l2c_inner`, the norm of the
   difference, so translation invariant; with
   `fourier_l2_map` an isometry, `d2 (T (u + v)) (T u + T v)` is at most
   `d2 (u + v) (a + b) + d2 a u + d2 b v` for `a`, `b` in the part, which
   `l1_l2_dense` makes small. Complex linearity is real linearity plus
   commuting with `(u, v) ↦ (− v, u)`.
2. (b3), Exercise 14 (a) and (b) in general: `IsometricExtension` covers
   isometries only. A bounded linear `S` is Lipschitz, so either
   generalize the extension to Lipschitz maps (the same Cauchy argument
   with a constant) or state it over `Functional/BoundedLinear`'s
   `IsBoundedLinear` and `Functional/OperatorNorm`, with `Ū` the closure
   of a subspace of an `IsNormed` space and `W` `IsBanach`.
   `L2C`, as a real Hilbert space, is an instance through
   `Functional/NormedInstances`' `isnormed_inner` and
   `isbanach_hilbert`.
3. (b3b), Exercise 14 (c) and Exercise 13: also over section 27's
   Normed spaces (a1). Exercise 13 needs the metric completion of 6A's
   Exercise 16; whether `Topology/` has one was not checked.

**Already in Quince.** Besides the declarations above:
`L2Hilbert.l2_qinner`, `isinnerproduct_l2`, `ishilbert_l2`;
`Functional/Normed`, `NormedInstances`, `BoundedLinear`, `OperatorNorm`,
`BoundedLinearSpace`, `BoundedLinearComplete`.

**Obstacles.**

- Quince has no complex Hilbert space: `L2C` is a real Hilbert space,
  and complex scalars on it are not stated (`Measure/L2Complex`'s
  header). A complex-linear statement of (b3) needs them, or states
  real linearity and the commuting with `(u, v) ↦ (− v, u)` apart.
- Completeness, and so every statement about `fourier_l2_map`, takes
  `HasTrChoice 0 nat`; `fourier_l2_map` lowers its level (`cl ch`), as
  `fourier_l2_iso` and `fourier_l2_norm` show.
- `fourier_part_re` and `fourier_part_im` are `plancherel_re` and
  `plancherel_im` at lowered levels: `L1L2` has `r` and `c` in an order
  `plancherel_re` itself does not allow. A single statement with the map
  under a `{F2 & ...}` clashes; the norm and the agreement are two
  theorems.
- Axler's 11.87 (unitarity, `F⁴ = I`) is outside the rows.

**Checked against.** Axler, 11.82–11.87, pp. 375–377 (rendered,
2026-11-06); Exercises 13 and 14 of 6C, pp. 170–171 (rendered, 2026-11-15); (b2)'s
declarations as landed in `Measure/L2Complex`,
`Topology/IsometricExtension` and `Fourier/PlancherelL2`, read
2026-11-15.

## Fourier transform (b3)

The section "Fourier transform (b)" above sketches this row and (b3b) in three numbered points. This section and the next give the full hints; they agree with the sketch.

**Statements.** Axler.

- F1. Exercise 14 (a) of section 6C, p. 171: suppose `U` is a subspace
  of a normed vector space `V`, `W` is a Banach space and `S : U → W`
  is a bounded linear map. There exists a unique continuous function
  `T : Ū → W` such that `T|_U = S`.
- F2. Exercise 14 (b) of section 6C, p. 171: the function `T` is a
  bounded linear map from `Ū` to `W`, and `‖T‖ = ‖S‖`.
- F3. 11.86 with the paragraph before it, p. 376: because
  `L¹(R) ∩ L²(R)` is dense in `L²(R)`, Plancherel's theorem extends
  `f ↦ f̂` uniquely to a bounded linear map from `L²(R)` to `L²(R)`.
  The Fourier transform `F` on `L²(R)` is that bounded operator, with
  `F f = f̂` for `f ∈ L¹(R) ∩ L²(R)`.

The exercise has no proof in the source. Of F3 Quince has the map
(`fourier_l2_map`), its agreement with `f̂` (`fourier_l2_at`,
`fourier_l2`) and the isometry (`fourier_l2_iso`, `fourier_l2_norm`).
Missing: that the map is linear, that it is a bounded linear map in
`Functional/BoundedLinear`'s sense, and that it is the only continuous
extension.

Departures, on purpose. F1 and F2 are stated twice: for a linear
isometric embedding `i : U → V` with dense image (L6–L11), which is the
form the `L²` transform uses, and for a subspace and its closure (L15),
which is the exercise's form. `L2C` is a real Hilbert space, so F3's
linearity is real linearity plus commuting with multiplication by `i`,
written `l2c_rot (u, v) = (− v, u)`. L10 gives equality of the two
operator norms, as the source does.

**Route.**

1. Lipschitz extension between metric spaces (L1–L5), in `Topology/`.
   Repeat `Topology/IsometricExtension.v` with the hypothesis
   `dY (F a) (F b) ≤ c * dX (i a) (i b)` in place of the isometry. Its
   `IsExtensionValue` takes only `dX dY i F` and is reused as it is.
   Two extension values at `u` are within `(2 + 2c) e` for every `e`
   (L1). A value exists: choose `a_n` with `dX u (i a_n) < 1/(n+1)` by
   `HasTrChoice 0 nat`; `F a_n` is Cauchy by the Lipschitz bound;
   completeness gives the limit. Since values are unique, the mere
   existence yields the map (L3), as `isometric_extension_map` does.
   L4 and L5 pass to the limit. L2, uniqueness of a continuous
   extension, needs density only.
2. A bounded linear `S` is Lipschitz with constant `op_norm` (L6):
   `‖S a − S b‖ = ‖S (a − b)‖ ≤ ‖S‖ ‖a − b‖`, and `i` is a linear
   isometry. So L7 is an instance of L3, and L8 of L4.
3. Linearity of the extension (L9): for `u, v` and `e`, take `a, b`
   with `i a`, `i b` within `e` of `u`, `v`. Then
   `T (u + v) − T u − T v` has norm at most `4 ‖S‖ e` by L5 and
   `T (i (a + b)) = S a + S b`. The scalar law is the same with
   `abs k`. The bound `‖T v‖ ≤ ‖S‖ ‖v‖` is L5 at `(v, 0)`.
4. `‖T‖ = ‖S‖` (L10): `≤` is `op_norm_least` with the bound of step 3;
   `≥` is `op_norm_least` for `S` with
   `‖S a‖ = ‖T (i a)‖ ≤ ‖T‖ ‖i a‖ = ‖T‖ ‖a‖`.
5. Closures (L12–L15): the closure of a submodule is a submodule (by
   the estimates of step 3), a submodule of a normed module is normed
   by restriction, and the inclusion of `P` into its closure is a
   linear isometry with dense image, so L15 is L7–L10 at that
   inclusion. L11 gives the uniqueness of F1 there.
6. The transform on `L²` (L16–L24). `fourier_transform` is additive
   and homogeneous on integrable functions (L16, L17, from
   `Cintegral_plus` and `Cintegral_scal`). So `l1l2_fourier` sends the
   sum of two points of `L1L2` to the sum of the classes, and commutes
   with real scalars and with multiplication by `i`. For `u, v` in
   `L²` and `a, b` in `L1L2` within `e` of them (`l1_l2_dense`),
   `fourier_l2_iso` and `fourier_l2_at` bound
   `d2 (T (u + v)) (T u + T v)` by `4 e` (L20); L21 and L22 are the
   same. L23 packs L20, L21 and `fourier_l2_norm` (constant `1`). L24
   is L2 at `G` and `fourier_l2_map`.

**Lemmas in build order.**

Context of L1–L5:

```coq
Context `{Funext} {D X Y : Type} (dX : X -> X -> R) (dY : Y -> Y -> R)
  `{!IsMetric dX} `{!IsMetric dY}
  (i : D -> X) (F : D -> Y) (c : R) (hc : 0 ≤ c)
  (lip : forall a b, dY (F a) (F b) ≤ c * dX (i a) (i b)).
```

L1. An extension value of a Lipschitz map is unique.

```coq
Lemma lipschitz_value_unique (u : X) (y z : Y) (hy : IsExtensionValue dX dY i F u y)
  (hz : IsExtensionValue dX dY i F u z)
  : y = z.
```

Then, with
`(dense : forall (u : X) (e : R), 0 < e -> merely {a : D & dX u (i a) < e})`:

L2. Two continuous maps that agree on a dense part are equal.

```coq
Theorem lipschitz_extension_unique (G1 G2 : X -> Y)
  (c1 : forall u e, 0 < e -> merely {d : R & prod (0 < d)
          (forall v, dX u v < d -> dY (G1 u) (G1 v) < e)})
  (c2 : forall u e, 0 < e -> merely {d : R & prod (0 < d)
          (forall v, dX u v < d -> dY (G2 u) (G2 v) < e)})
  (h : forall a, G1 (i a) = G2 (i a)) (u : X)
  : G1 u = G2 u.
```

Then, with `` `{HasTrChoice 0 nat} `{!IsComplete dY} ``:

L3–L5. The extension, its agreement on the dense part, its Lipschitz
bound with the same constant.

```coq
Definition lipschitz_extension_map (u : X) : Y.

Theorem lipschitz_extension_at (a : D) : lipschitz_extension_map (i a) = F a.

Theorem lipschitz_extension_le (u v : X)
  : dY (lipschitz_extension_map u) (lipschitz_extension_map v) ≤ c * dX u v.
```

Context of L6–L11:

```coq
Context `{Funext} {K : Type} `{IsRing K} (abs : K -> R) `{!IsAbsValue abs}.

Context {U V W : Type} `{Plus U, Zero U, Neg U, Scalar K U} `{Plus V, Zero V, Neg V, Scalar K V}
  `{Plus W, Zero W, Neg W, Scalar K W}
  (nU : U -> R) (nV : V -> R) (nW : W -> R) `{!IsNormedModule U abs nU}
  `{!IsNormedModule V abs nV} `{!IsNormedModule W abs nW}
  (i : U -> V) `{!IsModuleHom (R := K) i} (iso : forall a, nV (i a) = nU a)
  (dense : forall (v : V) (e : R), 0 < e -> merely {a : U & nV (v - i a) < e})
  (S : U -> W) `{!IsBoundedLinear (K := K) nU nW S}.
```

L6. `‖S a − S b‖ ≤ ‖S‖ ‖i a − i b‖`.

```coq
Lemma bounded_linear_lipschitz (a b : U)
  : norm_dist nW (S a) (S b) ≤ op_norm nU nW S * norm_dist nV (i a) (i b).
```

Then, with `` `{HasTrChoice 0 nat} `{!IsComplete (norm_dist nW)} ``:

L7–L8. The extension `T` and `T ∘ i = S`.

```coq
Definition bounded_extension_map : V -> W
  := lipschitz_extension_map (norm_dist nV) (norm_dist nW) i S (op_norm nU nW S)
       (op_norm_nonneg nU nW S) bounded_linear_lipschitz dense.

Theorem bounded_extension_at (a : U) : bounded_extension_map (i a) = S a.
```

L9–L10 (F2). `T` is bounded linear, and `‖T‖ = ‖S‖`.

```coq
Global Instance isboundedlinear_extension
  : IsBoundedLinear (K := K) nV nW bounded_extension_map.

Theorem op_norm_extension : op_norm nV nW bounded_extension_map = op_norm nU nW S.
```

L11 (F1, uniqueness). A continuous `G` with `G ∘ i = S` is `T`.

```coq
Theorem bounded_extension_unique (G : V -> W)
  (cG : forall u e, 0 < e -> merely {d : R & prod (0 < d)
          (forall v, norm_dist nV u v < d -> norm_dist nW (G u) (G v) < e)})
  (hG : forall a, G (i a) = S a) (v : V)
  : G v = bounded_extension_map v.
```

Context of L12–L14:
`` `{Funext} {K : Type} `{IsRing K} (abs : K -> R) `{!IsAbsValue abs} {V : Type} `{Plus V, Zero V, Neg V, Scalar K V} (nV : V -> R) `{!IsNormedModule V abs nV} ``.

L12–L13. The closure of a predicate; it contains the predicate; the
closure of a submodule is a submodule.

```coq
Definition norm_closure (P : V -> Type) (v : V) : Type
  := forall e : R, 0 < e -> merely {u : V & prod (P u) (nV (v - u) < e)}.

Lemma norm_closure_incl (P : V -> Type) (v : V) (p : P v) : norm_closure P v.

Global Instance issubmodule_norm_closure (P : V -> Type) `{!IsSubmodule (R := K) P}
  : IsSubmodule (R := K) (norm_closure P).
```

Then, with
`` (P : V -> Type) `{forall v, IsHProp (P v)} `{!IsSubmodule (R := K) P} ``:

L14. A submodule is a normed module under the restricted norm.

```coq
Definition submodule_norm (u : submodule_carrier P) : R := nV u.1.

Global Instance isnormedmodule_submodule
  : IsNormedModule (submodule_carrier P) abs submodule_norm.
```

L15 (F1 and F2 in the exercise's form). Here `Pbar` is
`norm_closure nV P`, `W` is a second normed module with norm `nW`, and
the three instances L13, L14 for `P` and L14 for `Pbar` are local
instances, as in a scratch file.

```coq
Definition closure_incl (u : submodule_carrier P) : submodule_carrier Pbar
  := (u.1; norm_closure_incl abs nV P u.1 u.2).

Theorem closure_extension (S : submodule_carrier P -> W)
  `{!IsBoundedLinear (K := K) (submodule_norm nV P) nW S}
  `{HasTrChoice 0 nat} `{!IsComplete (norm_dist nW)}
  : {T : submodule_carrier Pbar -> W
     & {bT : IsBoundedLinear (K := K) (submodule_norm nV Pbar) nW T
        & prod (forall u, T (closure_incl u) = S u)
               (op_norm (submodule_norm nV Pbar) nW T = op_norm (submodule_norm nV P) nW S)}}.
```

L16–L17. The transform on `L¹` is additive and homogeneous.

```coq
Lemma fourier_transform_plus (f g : R -> C) `{!IsCIntegrable lebesgue f}
  `{!IsCIntegrable lebesgue g} (t : R)
  : fourier_transform (fun x => f x + g x) t = fourier_transform f t + fourier_transform g t.

Lemma fourier_transform_scal (c : C) (f : R -> C) `{!IsCIntegrable lebesgue f} (t : R)
  : fourier_transform (fun x => c * f x) t = c * fourier_transform f t.
```

L18–L19. Multiplication by `i` on `L2C mu`, for any measure `mu`.

```coq
Definition l2c_rot (u : L2C mu) : L2C mu := (- snd u, fst u).

Example l2c_rot_fst (u : L2C mu) : fst (l2c_rot u) = - snd u := idpath.

Lemma l2c_rot_rot (u : L2C mu) : l2c_rot (l2c_rot u) = - u.

Lemma l2c_rot_inner (u v : L2C mu)
  : l2c_inner mu (l2c_rot u) (l2c_rot v) = l2c_inner mu u v.
```

L20–L24 (F3), with `Fourier/PlancherelL2.v`'s local notations
`L2 := (L2C lebesgue)`, `d2 := (inner_dist (l2c_inner lebesgue))`,
`ip := (l2c_inner lebesgue)` and `cl ch := (choice_lift (ch := ch))`,
in a section with `` `{Univalence} `{ExcludedMiddle} ``.

```coq
Theorem fourier_l2_plus `{ch : HasTrChoice 0 nat} (u v : L2)
  : let _ : HasTrChoice 0 nat := cl ch in
    fourier_l2_map (ch := ch) (u + v)
    = fourier_l2_map (ch := ch) u + fourier_l2_map (ch := ch) v.

Theorem fourier_l2_scalar `{ch : HasTrChoice 0 nat} (c : R) (u : L2)
  : let _ : HasTrChoice 0 nat := cl ch in
    fourier_l2_map (ch := ch) (scalar c u) = scalar c (fourier_l2_map (ch := ch) u).

Theorem fourier_l2_rot `{ch : HasTrChoice 0 nat} (u : L2)
  : let _ : HasTrChoice 0 nat := cl ch in
    fourier_l2_map (ch := ch) (l2c_rot lebesgue u)
    = l2c_rot lebesgue (fourier_l2_map (ch := ch) u).

Theorem isboundedlinear_fourier_l2 `{ch : HasTrChoice 0 nat}
  : let _ : HasTrChoice 0 nat := cl ch in
    IsBoundedLinear (K := R) (inner_norm ip) (inner_norm ip) (fourier_l2_map (ch := ch)).

Theorem fourier_l2_unique `{ch : HasTrChoice 0 nat}
  : let _ : HasTrChoice 0 nat := cl ch in
    forall (G : L2 -> L2)
      (cG : forall u e, 0 < e -> merely {d : R & prod (0 < d)
              (forall v, d2 u v < d -> d2 (G u) (G v) < e)})
      (hG : forall a : L1L2, G (l1l2_class a) = l1l2_fourier a (ch := cl ch)) (u : L2),
    G u = fourier_l2_map (ch := ch) u.
```

Tested by hand: L10 at `U = V`, `i` the identity, where `T = S`. L6 at
`b = 0` is `op_norm_le`. L19: `(− v, u)` rotated again is `(− u, − v)`.
L1 at `c = 0`: `F` is constant, and both values are within `2e` of each
other. L15 at `P` closed gives back `S`.

**Already in Quince.** `Topology/IsometricExtension.v`:
`IsExtensionValue`, `extension_value_unique`,
`isometric_extension_map`, `isometric_extension_at`,
`isometric_extension_iso`, for an isometry only. Leave the file as it
is; the Lipschitz file is its copy with a constant.
`Topology/CompleteMetric.v`: `IsCauchy`, `IsComplete`, `lim_complete`.
`Functional/Normed.v`: `IsAbsValue`, `IsNormedModule`, `norm_dist`,
`ismetric_norm_dist`. `Functional/BoundedLinear.v`: `IsBoundedLinear`
(a module homomorphism with a mere constant),
`continuous_of_bounded_linear`. `Functional/OperatorNorm.v`: `op_norm`,
`op_norm_nonneg`, `op_norm_le`, `op_norm_least`.
`Functional/NormedInstances.v`: `isnormed_inner`, which makes `L2C`
with `inner_norm` a normed module over `R`. `Algebra/Submodule.v`:
`IsSubmodule`, `submodule_carrier` and its module instances.
`Algebra/ModuleHom.v`: `IsModuleHom`. `Measure/L2Complex.v`: `L2C`,
`l2c_of`, `l2c_inner`, `plus_l2c`, `scalar_l2c`, `isleftmodule_l2c`.
`Fourier/PlancherelL2.v`: `L1L2`, `l1l2_class`, `l1_l2_dense`,
`l1l2_fourier`, `fourier_part_iso`, `fourier_l2_map`, `fourier_l2_at`,
`fourier_l2_iso`, `fourier_l2_norm`, `fourier_l2`.
`Measure/ShearedPlane.v`: `choice_lift`. `Measure/ComplexIntegral.v`:
`Cintegral_plus`, `Cintegral_scal`.

Quince lacks: an extension theorem for a map that is not an isometry;
the closure of a submodule of a normed module; a norm on a submodule;
`fourier_transform_plus` and `fourier_transform_scal`; any linearity of
`fourier_l2_map`; multiplication by `i` on `L2C`.

**Obstacles.**

- Layers: L1–L5 cannot name a norm, since `Topology/` does not import
  `Functional/`. L6–L15 go in `Functional/`, L16–L24 in `Fourier/` and
  `Measure/L2Complex.v`.
- `norm_closure_incl` must be given `abs` explicitly:
  `norm_closure_incl abs nV P a p`. With `abs` left to inference inside
  a pair `(a; norm_closure_incl nV P a p)`, the statement of (b3b)'s L1
  took about 100 s to elaborate, against 3 s with `abs` given; it gave
  no error (`pitfalls.md`, Instance search: searches that do not end).
- `IsSubmodule` holds an `IsSubgroup`, whose first field asks that the
  predicate be an `HProp` family. `norm_closure P` is one only with
  `Funext`, so its section takes it.
- Every statement about `fourier_l2_map` lowers the choice level:
  write `let _ : HasTrChoice 0 nat := cl ch in` before the statement,
  as `fourier_l2_iso` does. Without it the `Plus` instance on `L2` is
  not found. In L24 the binders `G`, `cG`, `hG`, `u` must come after
  the `let`; before the colon they raise a universe mismatch on `L2C`
  (`pitfalls.md`, Universes: diagnosis and sections).
- `IsometricExtension`'s `extension_spec` is a `Local Lemma`. L20–L22
  use `fourier_l2_iso` and `fourier_l2_at` only.
- `L1L2` has no operations. Step 6 needs the sum, real multiple and
  `i`-multiple of points of `L1L2` with their classes, as local
  definitions.
- Choice: L3 and everything after it take `HasTrChoice 0 nat`, as the
  isometric extension does. L1, L2, L6 and L12–L14 do not.

**Split.**

- (b3)(x1): L1–L5, `Topology/LipschitzExtension.v` (Axler, Exercise 14
  (a) of 6C, p. 171).
- (b3)(x2): L6–L11, a `Functional/` file (Exercise 14 (a), (b), p. 171),
  over (x1).
- (b3)(x3): L12–L15, a `Functional/` file on closures (Exercise 14 (a),
  (b), p. 171), over (x2).
- (b3)(x4): L16–L24 (Axler 11.86, p. 376), over (x1) for L24 only.
  (x4) does not need (x2) or (x3), so it can go second.

**Checked against.** Axler, pp. 171, 376 (rendered pages). The Quince
declarations named were found by `git grep` at `2c4ebfcd`, and the
statements typecheck there, with their proofs `Admitted` unless the hint
says a proof compiled, in a scratch file outside the repository.

## Fourier transform (b3b)

Blocked on (b3): the first half uses `norm_closure`, `submodule_norm`
and `norm_closure_incl` from (b3)(x3), and L2 of (b3)(x1). Section 27's
Normed spaces (a1) is present. The second half needs a metric
completion, which Quince does not have; it is stated here as sub-nodes
of this row.

**Statements.** Axler.

- F1. Exercise 14 (c) of section 6C, p. 171: give an example to show
  that Exercise 14 (a) can fail if the assumption that `W` is a Banach
  space is replaced by the assumption that `W` is a normed vector
  space.
- F2. Exercise 13 of section 6C, p. 170: suppose `U` is a normed
  vector space, `d(f, g) = ‖f − g‖`, and `V` is the complete metric
  space constructed in Exercise 16 of section 6A. (a) `V` is a vector
  space under natural operations of addition and scalar multiplication.
  (b) There is a natural way to make `V` into a normed vector space,
  and with this norm `V` is a Banach space. (c) asks why (b) shows
  every normed vector space is a subspace of some Banach space.
- F3. Exercise 16 of section 6A, p. 154, which F2 builds on: for a
  metric space `(U, d)`, let `W` be the set of Cauchy sequences of
  `U`. (a) `(f_k) ≡ (g_k)` when `lim_k d(f_k, g_k) = 0` is an
  equivalence relation. (b) On the set `V` of classes,
  `d_V((f_k)^, (g_k)^) = lim_k d(f_k, g_k)` makes sense and is a
  metric. (c) `(V, d_V)` is complete. (d) `f ↦ (f, f, f, …)^` preserves
  distances.

None of the three has a proof in the source.

**F1: the statement and a concrete case.** The abstract form (L1):
let `P` be a submodule of a normed module `V` and `v` a point of the
closure of `P` that is not in `P`. Then the identity of `P`, a bounded
linear map into the normed module `P`, has no continuous extension
from the closure of `P` to `P`. Proof idea: a continuous `T` with
`T a = a` on `P` and the inclusion of the closure in `V` are two
continuous maps into `V` that agree on the dense part, so by (b3)'s L2
they agree at `v`, which puts `v` in `P`.

The concrete case (L2–L7) is this hint's choice; the source asks for
an example and gives none. Take `V = L²(R)` as `L2C lebesgue`, `P` the
classes that have a representative in `L¹ ∩ L²`, and `v` the class of
`x ↦ 1 / (1 + |x|)`. `P` is dense by `l1_l2_dense`. The function is in
`L²` because `1 / (1 + |x|)² ≤ 1 / (1 + x²)`, which is `atan_density`.
It is not integrable because its integral over `[0, n]` is
`ln (1 + n)`. A class equal to `v` has a representative equal to it
almost everywhere, so that representative is not integrable either.

```coq
(* L1; context: `{Funext} {K : Type} `{IsRing K} (abs : K -> R)
   `{!IsAbsValue abs} {V : Type} `{Plus V, Zero V, Neg V, Scalar K V} (nV : V -> R)
   `{!IsNormedModule V abs nV} (P : V -> Type) `{forall v, IsHProp (P v)}
   `{!IsSubmodule (R := K) P} *)
Theorem no_extension_of_gap (v : V) (cv : norm_closure nV P v) (nv : ~ P v)
  (T : submodule_carrier (norm_closure nV P) -> submodule_carrier P)
  (cT : forall u e, 0 < e -> merely {d : R & prod (0 < d)
          (forall w, nV (u.1 - w.1) < d -> nV ((T u).1 - (T w).1) < e)})
  (hT : forall (a : V) (p : P a), (T (a; norm_closure_incl abs nV P a p)).1 = a)
  : Empty.
```

L2–L7, with `L2 := (L2C lebesgue)` and
`ip := (l2c_inner lebesgue)`. L7's proof from L1, L3 and L6 compiled,
so its statement is known to follow.

```coq
Definition inv_one_abs (x : R) : R := / (1 + Rabs x).

Definition IsL1Class (u : L2) : Type := merely {a : L1L2 & l1l2_class a = u}.

Global Instance issubmodule_l1class : IsSubmodule (R := R) IsL1Class.

Lemma norm_closure_l1class (u : L2) : norm_closure (inner_norm ip) IsL1Class u.

Global Instance islp_two_inv_one_abs : IsLp lebesgue 2 inv_one_abs.

Lemma not_integrable_inv_one_abs : ~ IsIntegrable lebesgue inv_one_abs.

Definition inv_one_abs_class : L2
  := l2c_of lebesgue (fun x => C_of_R (inv_one_abs x)) islp_two_inv_one_abs (islp_two_zero lebesgue).

Lemma not_l1class_inv_one_abs : ~ IsL1Class inv_one_abs_class.

Theorem no_extension_l1class
  (T : submodule_carrier (norm_closure (inner_norm ip) IsL1Class) -> submodule_carrier IsL1Class)
  (cT : forall u e, 0 < e -> merely {d : R & prod (0 < d)
          (forall w, inner_norm ip (u.1 - w.1) < d -> inner_norm ip ((T u).1 - (T w).1) < e)})
  (hT : forall (a : L2) (p : IsL1Class a),
          (T (a; norm_closure_incl Rabs (inner_norm ip) IsL1Class a p)).1 = a)
  : Empty.
```

**F2 and F3: the completion.** L8–L14 are F3 (`Topology/`), L15–L20
are F2 (`Functional/`).

```coq
(* context: `{Funext} {X : Type} (d : X -> X -> R) `{!IsMetric d} *)
Definition CauchySeq : Type := {u : nat -> X & IsCauchy d u}.

Definition cauchy_rel (u v : CauchySeq) : Type := Un_cv (fun n => d (u.1 n) (v.1 n)) 0.

Definition MetricCompletion : Type := Quotient cauchy_rel.

Definition completion_incl (x : X) : MetricCompletion
  := class_of cauchy_rel ((fun _ => x); iscauchy_const d x).
```

L8. The distances of two Cauchy sequences converge. L9–L10. The
distance on classes and its value on representatives. L11. It is a
metric. L12. The inclusion preserves distances. L13. Its image is
dense. L14. The completion is complete.

```coq
Lemma cauchy_dist_cv (u v : CauchySeq) : {l : R & Un_cv (fun n => d (u.1 n) (v.1 n)) l}.

Definition completion_dist : MetricCompletion -> MetricCompletion -> R.

Lemma completion_dist_class (u v : CauchySeq)
  : Un_cv (fun n => d (u.1 n) (v.1 n))
      (completion_dist (class_of cauchy_rel u) (class_of cauchy_rel v)).

Global Instance ismetric_completion : IsMetric completion_dist.

Lemma completion_dist_incl (x y : X)
  : completion_dist (completion_incl x) (completion_incl y) = d x y.

Lemma completion_dense (w : MetricCompletion) (e : R) (he : 0 < e)
  : merely {x : X & completion_dist w (completion_incl x) < e}.

Theorem iscomplete_completion `{HasTrChoice 0 nat} : IsComplete completion_dist.
```

L15–L20, for a normed module `U` over `K` with norm `nU`, absolute
value `abs`, and `Uc := (MetricCompletion (norm_dist nU))`, given the
local instance
`IsMetric (norm_dist nU) := ismetric_norm_dist abs nU`.

```coq
Global Instance plus_completion : Plus Uc.
Global Instance zero_completion : Zero Uc := completion_incl (norm_dist nU) 0.
Global Instance neg_completion : Neg Uc.
Global Instance scalar_completion : Scalar K Uc.

Definition completion_norm (w : Uc) : R := completion_dist (norm_dist nU) w 0.

Lemma completion_norm_incl (u : U)
  : completion_norm (completion_incl (norm_dist nU) u) = nU u.

Global Instance ismodulehom_completion_incl
  : IsModuleHom (R := K) (completion_incl (norm_dist nU)).

Global Instance isnormedmodule_completion : IsNormedModule Uc abs completion_norm.

Theorem isbanachmodule_completion `{HasTrChoice 0 nat}
  : IsBanachModule Uc abs completion_norm.
```

Tested by hand: L1 with `P = V` has no `v`, as it should. L12 at
`x = y` gives `0`. In L8, `|d(u_m, v_m) − d(u_n, v_n)| ≤ d(u_m, u_n) + d(v_m, v_n)`,
so the sequence is Cauchy in `R`. L17 is L12 at `y = 0`.

**Route, in brief.** F1 is the paragraph above. For F3: L8 by
`R_complete`, which returns the limit as data, so L9 is a
`Quotient_rec2` with no choice. L11's separation axiom is the
quotient's `qglue`. L13 takes a late term of a representative. L14
chooses representatives of a Cauchy sequence of classes and a
diagonal, by `HasTrChoice 0 nat`. For F2: the operations are termwise
on representatives; `completion_norm (u − v) = completion_dist u v`
turns L11 and L14 into L19 and L20.

**Already in Quince.** `Topology/CompleteMetric.v`: `IsCauchy`,
`iscauchy_const`, `IsComplete`, `iscomplete_R`.
`Analysis/CauchyComplete.v`: `R_complete`. `Analysis/Sequences.v`:
`Un_cv`. `Functional/Normed.v`: `IsNormedModule`, `IsBanachModule`,
`norm_dist`, `ismetric_norm_dist`. `Fourier/PlancherelL2.v`: `L1L2`,
`l1l2_class`, `l1_l2_dense`. `Measure/L2Complex.v`: `L2C`, `l2c_of`,
`l2c_inner`, `isleftmodule_l2c`. `Measure/L2Inner.v`: `islp_two_zero`.
`Functional/NormedInstances.v`: `isnormed_inner`.
`Measure/IntegralAE.v`: `integrable_ae_eq`, `ae_zero_of_lp_integral`
(to pass from equal classes to functions equal almost everywhere).
`Analysis/Pi.v`: `atan_density`. `Analysis/HarmonicSeries.v`:
`harmonic_series`, `harmonic_ln`, a second way to see that
`1 / (1 + |x|)` is not integrable.

Quince lacks: a metric completion. `Measure/Completion.v` is the
completion of a measure, a different thing; `docs/hints/28-pde.md`
also records the metric completion as absent. Quince also lacks a
non-closed subspace of any normed space stated as such.

**Obstacles.**

- `completion_dist` on a quotient needs the carrier to be a set and
  `cauchy_rel` to be an `HProp`; `Un_cv` is a `merely` under a
  universal quantifier, so `Funext` gives that.
- L14 uses countable choice to pick representatives. L8–L13 do not.
- L1 is a negation, so no choice or excluded middle is needed in it.
  L5 and L6 are negations too.
- L1's `hT` must name `abs` in `norm_closure_incl`, as (b3)'s
  obstacles say.
- The row's two halves are independent. If the completion should be a
  row of the topology section instead, that is a new row; this hint
  does not write one, since the row can be done as split below.

**Split.**

- (b3b)(x1): L1 (Axler, Exercise 14 (c) of 6C, p. 171), over
  (b3)(x1) and (b3)(x3).
- (b3b)(x2): L2–L7, the example in `L²` (same locator), over (x1) and
  (a2c)(x2) for the integrability of `atan_density`.
- (b3b)(x3): L8–L14, the metric completion (Axler, Exercise 16 of 6A,
  p. 154). No prerequisite; it can go first.
- (b3b)(x4): L15–L20, the completion of a normed module (Axler,
  Exercise 13 of 6C, p. 170), over (x3).

**Faults in the source.** None in Axler. The map row's Sources cell
says "Exercises 13 and 14 (c) of 6C (p. 171)"; Exercise 13 is on
p. 170 and Exercise 14 on p. 171 (both read on the rendered pages).

**Checked against.** Axler, pp. 154, 170–171 (rendered pages). The Quince
declarations named were found by `git grep` at `2c4ebfcd`, and the
statements typecheck there, with their proofs `Admitted` unless the hint
says a proof compiled, in a scratch file outside the repository.
