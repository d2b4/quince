# Hints: 9. Algebra

A hint for one absent original node of section 9 of the concept map,
[09-algebra.md](../concept-map/09-algebra.md): the row "Polynomials over
a commutative ring (b)", partial fractions over a decidable field.
[README.md](README.md) says what a hint holds. Section 25's row "The
fundamental theorem of algebra (a3)" applies this row over `C`; its hint
is in [25-complex.md](25-complex.md). **Nothing below was typechecked.**
No built tree was available when this hint was written (2026-11-16), so
every lemma is a mathematical statement with a proposed name, not a Rocq
statement; the first batch on the node turns its lemmas into Rocq and
fixes whatever does not typecheck. The Quince declarations named were
read and found by `git grep` at `178c0857`. Declarations marked
"proposed" do not exist yet. Steps marked "worked out here" are in no
work read. "Tested" means checked on small cases in exact arithmetic by
a script kept outside this repository; a test is not a proof.

Works read for this hint:

- de Oliveira, "The Exponential Matrix: an explicit formula by an
  elementary method", arXiv 1803.11250v1 (29 Mar 2018), cited as
  "de Oliveira" by printed page.
- Bradley and Cook, "Two Proofs of the Existence and Uniqueness of the
  Partial Fraction Decomposition", International Mathematical Forum 7
  (2012), no. 31, 1517–1535, cited as "Bradley–Cook" by journal page.
- Mathlib at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`,
  `Mathlib/Algebra/Polynomial/PartialFractions.lean`, cited by theorem
  name and line number, for statement shapes only.

The hint quotes no source: every sentence about a source is a
paraphrase, and a line beginning "Departure" marks each place where a
statement leaves its source's form.

Notation. `K` is a decidable field: Quince's `IsDecField K`, with a
total inverse and `/ 0 = 0`. `x − a` is the polynomial
`linear_factor a`. `F(a)` is `eval F a`. `deg F < d` is `deg_lt F d`.
A proposed name is written `like_this (proposed)` on first use.

**Section.** The row is section 9's, not section 25's or section 10's.
Its files go in `theories/Algebra/`, and it needs only that layer's
polynomial files, `Hierarchy/` and `Combinatorics/`, which
`docs/standards/imports-and-layers.md` lets `Algebra/` import. A
statement made only for `C` in `Complex/` would be out of reach of
rational generating functions over `Q` and of partial fractions over
`R`. Section 10's row (a) owns `Algebra/PolyRoots`, and this row names
it in its "needs" clause, as that row names section 9's polynomial
division.

## Polynomials over a commutative ring (b)

**(b1) landed** on 2026-11-17 as `Algebra/PartialFractionsDef` and
`PartialFractions`; the map has rows (b1)–(b3) now, (b2) being part A2 of
"Split" below and (b3) part A3. Names as proposed, except: lemma 2 is
`pfrac_num_cons`, an Example, and `pfrac_num_translate` is not proved;
lemma 3 is `eval_pfrac_num`, the value as `leval idmap (z − λ) cs`
(Horner's form, no `sum_range`), with `eval_pfrac_num_root` for the
value at `λ`; lemma 5 is `eval_npow` and `eval_pfrac_den_cons`, the
value of one factor, with no closed product; lemma 8 is `pfrac_den_ne`,
with `npow_nonzero`, for `z` not in `list_map fst l`; lemma 9 is
`pfrac_step` with the constant `pfrac_step_const` and the rest
`pfrac_step_rest`, the quotient by `x − λ` being `pfrac_quot`, and
`eval_minus` beside it; lemmas 10 and 11 are `pfrac_peel` and
`pfrac_exists`, `Defined`, returning `prod` (in `hierarchy_scope` a `*`
between types reads as `Mult`). Lemmas 4, 6 and 7 (`deg_lt_pfrac_num`,
the cancellations, `ismonicdeg_mult` and `ismonicdeg_pfrac_den`) are not
used by existence and move to (b2). `cring_paths` fails over `poly K` on
a goal with one atom, such as `f = f * 1 + 0` (pitfalls, ring-paths);
the empty shape closes with `monoid_unit_r`.

**(b2) landed** on 2026-11-17 as `Algebra/PartialFractionsUnique`. Names
as proposed for lemmas 4, 6, 12, 13 and 14 (`pfrac_unique_consts`), with
`pfrac_degs l As` for "`deg Aⱼ < mⱼ` and `As` of the length of `l`",
`pfrac_degs_nums` from `pfrac_fits`, and `pfrac_exists_unique`: any
decomposition is the one `pfrac_exists` computes. Lemma 7
(`ismonicdeg_mult` and the rest) is not needed: `(x − λ)ᵐ` cancels one
factor at a time through `monic_mult_vanish`. It moves to (b3), whose
lemma 17 uses it. Lemmas 4, 6 and `pfrac_num_inj` are stated over a
commutative ring; 12 divides by `P(λ)`, so it and 13 are over a
decidable field.

**(b3) landed** on 2026-11-17 as `Algebra/PartialFractionsRingHom`
(lemma 15) and `PartialFractionsEval` (the rest). Names
as proposed for lemmas 7, 17 and 18, with `pfrac_deg l` for `Σ mⱼ` and
`pfrac_exists_division` for lemma 18 applied to `pfrac_exists`. Lemma 15
is `pfrac_ringhom` over the sums `pfrac_uden`, `pfrac_uterms`,
`pfrac_uconsts` and `pfrac_uvalue`, with the inverses as a hypothesis
`pfrac_units φ u l`; lemma 16 is `pfrac_eval`, whose right-hand side is
`pfrac_value z l css` with terms `c / npow (z − λ) k`. Neither needs
distinct roots, and lemmas 16–18 hold for any decomposition, not only the
one `pfrac_exists` computes. Lemma 19 (P5) is not proved: the map row
does not ask for it, and stating "the `j`-th root" over lists needs a
splitting of the shape that nothing else uses.

Ready: its one prerequisite, section 10's
"Elementary number theory II (a)", is present (`Algebra/PolyRoots`).

**Statements.**

1. de Oliveira, Theorem 1, p. 6. Let `f` and `q` be power series
   convergent over `C` and `p`, `r` polynomials with
   `f(z) = q(z) p(z) + r(z)` and `degree(r) < n = degree(p)`. Let `p` be
   monic with `n ≥ 1`, with distinct zeros `λ₁, …, λₘ` of multiplicities
   `m₁, …, mₘ`, so `p(z) = (z − λ₁)^{m₁} ⋯ (z − λₘ)^{mₘ}`. Then there are
   `n` constants `C_{jk}` (`1 ≤ j ≤ m`, `1 ≤ k ≤ mⱼ`) with
   `f(z)/p(z) = q(z) + Σⱼ [C_{j1}/(z − λⱼ) + ⋯ + C_{jmⱼ}/(z − λⱼ)^{mⱼ}]`
   for all `z ∈ C ∖ {λ₁, …, λₘ}`. The constants are unique, and
   `C_{jk} = gⱼ^{(mⱼ − k)}(λⱼ) / (mⱼ − k)!` with
   `gⱼ(z) = f(z) (z − λⱼ)^{mⱼ} / p(z)`. In this source `p` is the
   denominator and `q` the quotient; the rest of this hint writes `q`
   for the denominator and `Q` for the quotient.
2. de Oliveira, proof of Theorem 1, part "Decomposition", p. 7. Write
   `p(z) = (z − λ₁)^{m₁} P(z)` with `P(λ₁) ≠ 0`. Then
   `r(z) − (r(λ₁)/P(λ₁)) P(z) = (z − λ₁) s(z)` for a polynomial `s`
   with `degree(s) ≤ n − 2`, and
   `r(z)/p(z) = (r(λ₁)/P(λ₁)) / (z − λ₁)^{m₁} + s(z) / ((z − λ₁)^{m₁ − 1} P(z))`.
3. Bradley–Cook, section 2, for real polynomials. (2.1), p. 1519: `g`
   monic, factored into powers `kᵢ` of distinct linear factors `x − rᵢ`
   and powers of distinct irreducible quadratics. (2.2) and (2.3),
   p. 1519: a decomposition of `f/g` is, after multiplying by `g`,
   `f(x) = Σᵢ Σ_{j=1}^{kᵢ} A_{ij} g(x)/(x − rᵢ)ʲ +` (the quadratic
   terms). Lemma 2.1, p. 1520: for `h, g ∈ R[x]`, a positive integer
   `k` and `r ∈ R` with `g(r) ≠ 0`, if
   `h(x)(x − r)ᵏ + A₁ g(x)(x − r)^{k−1} + A₂ g(x)(x − r)^{k−2} + ⋯ + A_k g(x) = 0`
   then `A₁ = ⋯ = A_k = 0`. Proposition 2.3, p. 1521: the polynomials
   of (2.4) are linearly independent. Theorem 2.4, p. 1522: for
   `f, g ∈ R[x]` with `g ≠ 0`, `f/g` has a unique partial fraction
   decomposition, up to the order of the terms. Remark 2.5, p. 1523:
   the proofs of the section apply to polynomials over other fields.
   Corollary 4.4, p. 1528: decompositions are unique for polynomials
   with coefficients in a field. Corollary 4.9, p. 1529: for such
   polynomials `deg(f) < deg(g)` implies that the polynomial part is
   `0`.
4. Mathlib, `Polynomial.eq_quo_mul_prod_pow_add_sum_rem_mul_prod_pow`
   (line 265): over a commutative ring `R`, for monic pairwise coprime
   `g i` and exponents `n i`, every `f` is
   `q * ∏ g i ^ n i + ∑ i, ∑ j : Fin (n i), r i j * g i ^ j * ∏ (k ≠ i), g k ^ n k`
   with `degree (r i j) < degree (g i)`; this is the decomposition with
   the denominators multiplied out.
   `quo_mul_prod_pow_add_sum_rem_mul_prod_pow_unique` (line 295): that
   form is unique.
   `mul_prod_pow_inverse_eq_quo_add_sum_rem_mul_pow_inverse` (line 341)
   and `quo_add_sum_rem_mul_pow_inverse_unique` (line 378): the same in
   any `R[X]`-algebra that holds an inverse of each `g i`. The steps
   for one denominator are `eq_quo_mul_pow_add_sum_rem_mul_pow`
   (line 102) and `quo_mul_pow_add_sum_rem_mul_pow_unique` (line 122).

The forms to prove. A *shape* is a list
`l = [(λ₁, m₁), …, (λₛ, mₛ)]` of pairs in `K × nat`; its denominator is
`q = Π (x − λⱼ)^{mⱼ}`.

- P1 (existence). For a shape `l` with distinct `λⱼ` and every
  polynomial `f` there are a polynomial `Q` and constants `c_{j,k}`
  (`1 ≤ j ≤ s`, `1 ≤ k ≤ mⱼ`) with
  `f = Q q + Σⱼ Σ_{k=1}^{mⱼ} c_{j,k} q_{j,k}`, where
  `q_{j,k} = (x − λⱼ)^{mⱼ − k} Π_{i ≠ j} (x − λᵢ)^{mᵢ}`, so that
  `q = (x − λⱼ)ᵏ q_{j,k}`.
- P2 (uniqueness). For such a shape, an equality
  `Q q + Σ c_{j,k} q_{j,k} = Q′ q + Σ c′_{j,k} q_{j,k}` gives `Q = Q′`
  and `c = c′`.
- P3 (functions). With P1's data, at every `z ∈ K` with `z ≠ λⱼ` for
  all `j`: `f(z)/q(z) = Q(z) + Σⱼ Σ_{k=1}^{mⱼ} c_{j,k}/(z − λⱼ)ᵏ`.
- P4 (division). `Q` is the quotient and `Σ c_{j,k} q_{j,k}` the
  remainder of `f` by the monic `q`; if `deg f < Σ mⱼ` then `Q = 0`.
- P5 (top constant). For `mⱼ ≥ 1`, `c_{j,mⱼ} = 0` exactly when
  `f(λⱼ) = 0`.
- P6 (ring maps). For a ring map `φ` from `K[x]` to a commutative ring
  `B` and elements `uⱼ ∈ B` with `uⱼ φ(x − λⱼ) = 1`:
  `φ(f) Π uⱼ^{mⱼ} = φ(Q) + Σⱼ Σ_{k=1}^{mⱼ} φ(c_{j,k}) uⱼᵏ`. P3 is the
  case of evaluation at `z`; the case `B = K[[z]]` is what Theorem IV.9
  uses.

Departures, all deliberate.

- Departure from de Oliveira: `f` is a polynomial, not an entire power
  series; the field is any decidable field, not `C`; the denominator
  may have degree `0` and an exponent may be `0`; the statement is the
  identity of polynomials P1, from which P3 follows; `f` may have any
  degree, with no division beforehand; the formula for the constants by
  derivatives is not proved, since `Algebra/` has no formal derivative.
- Departure from Bradley–Cook: linear factors only, so no quadratic
  terms; any decidable field, as their Remark 2.5 allows.
- Departure from Mathlib: the factors are `x − λⱼ`, so each remainder
  is a constant and the hypothesis "pairwise coprime" becomes "distinct
  `λⱼ`"; the shape is a list, not a `Finset`; the index `k` is the
  power of `1/(x − λⱼ)` (see "Faults in the source" for Mathlib's
  index).

**Route.**

1. Define the denominator and the sum by recursion on the shape, so
   that no cofactor `q/(x − λⱼ)ᵏ` and no "product over the other
   indices" has to be written. With numerators `A₁, …, Aₛ`
   (polynomials, `deg Aⱼ < mⱼ`):
   `den nil = 1`, `den ((λ, m) :: l) = (x − λ)ᵐ · den l`;
   `sum nil = 0`, `sum ((λ, m) :: l) (A :: As) = A · den l + (x − λ)ᵐ · sum l As`.
   So `sum l As = Σⱼ Aⱼ · q/(x − λⱼ)^{mⱼ}`. The numerator of a root is
   written in powers of `x − λ` by Horner's rule:
   `num λ nil = 0`, `num λ (a :: cs) = a + (x − λ) · num λ cs`, so
   `num λ [a₀, …, a_{m−1}] = Σᵢ aᵢ (x − λ)ⁱ`, and
   `c_{j,k} = a_{j, mⱼ − k}`. Worked out here; Mathlib's form writes
   the cofactor as a product over `s.erase i`.
2. One step, following de Oliveira. For `P(λ) ≠ 0` and any polynomial
   `r`, put `c = r(λ)/P(λ)`. Then `r − c P` vanishes at `λ`, so the
   factor theorem gives `r − c P = (x − λ) s`. No gcd and no Bézout
   identity enters; the step is the only place that divides in `K`.
3. Peel one root. Iterate step 2 `m` times, each time on the last `s`:
   `r = (a₀ + (x − λ)(a₁ + (x − λ)(⋯))) P + (x − λ)ᵐ s`, that is
   `r = num λ [a₀, …, a_{m−1}] · P + (x − λ)ᵐ s`. Induction on `m`
   with `r` universally quantified. No hypothesis on the degree of `r`
   is used. Worked out here, as the `m`-fold form of de Oliveira's
   step; he inducts on the degree of the denominator instead.
4. Existence, by induction on the shape with `f` universally
   quantified. For `(λ, m) :: l`, peel `λ` from `f` against
   `P = den l`, which does not vanish at `λ` because `λ` is none of the
   later roots: `f = A · den l + (x − λ)ᵐ s`. The induction hypothesis
   for `s` gives `s = Q · den l + sum l As`. Substituting,
   `f = Q · den ((λ, m) :: l) + sum ((λ, m) :: l) (A :: As)`, by a ring
   identity. The quotient `Q` comes out of the induction; no long
   division is run. Worked out here.
5. The uniqueness lemma, following Bradley–Cook's Lemma 2.1: if
   `P(λ) ≠ 0`, `deg A < m` and `A P = (x − λ)ᵐ T`, then `A = 0`.
   Induction on `m`. Evaluate at `λ`: `A(λ) P(λ) = 0`, so `A(λ) = 0`
   and `A = A₁ (x − λ)` with `deg A₁ < m − 1`; cancel the monic
   `x − λ` from both sides and repeat. Their lemma is this one with
   `A = Σ Aᵢ (x − r)^{k−i}`.
6. Uniqueness, by induction on the shape. From
   `Q q + sum = Q′ q + sum′` at `(λ, m) :: l`, collect the terms that
   carry `(x − λ)ᵐ`: `(A − A′) · den l = (x − λ)ᵐ · T`. Step 5 gives
   `A = A′`. Cancel `(x − λ)ᵐ` from what remains and apply the
   induction hypothesis. Then the constants: `num λ` is injective on
   lists of one length, by evaluating at `λ` and cancelling `x − λ`.
   The collecting step follows the proof of Bradley–Cook's Proposition
   2.3 (p. 1521), which gathers every term not belonging to the root
   `r_t` into `h(x)(x − r_t)^{k_t}` and applies Lemma 2.1. The
   induction on the shape is worked out here: it treats one root at a
   time, and `Q = Q′` is what remains at the empty shape, where their
   Theorem 2.4 compares degrees. Their existence proof is a count of
   dimensions (pp. 1519–1522) and is not used; nor is Mathlib's
   coprimality (line 295) or de Oliveira's uniqueness by derivatives.
7. The value form P6 by induction on the shape:
   `φ(A · den l + (x − λ)ᵐ S) · uᵐ U = φ(A) uᵐ · (φ(den l) U) + (φ(x − λ) u)ᵐ · φ(S) U`,
   with `φ(den l) U = 1`. P3 is the case `φ = eval · z`,
   `uⱼ = 1/(z − λⱼ)`. This is Mathlib's line 341 for linear factors.
8. Degrees. `den l` is monic of degree `Σ mⱼ` and
   `deg (sum l As) < Σ mⱼ`, so `division_unique` identifies `Q` and the
   sum with `pdiv` and `pmod`, and gives P4. P5 is the identity
   evaluated at `λⱼ`.

**Lemmas in build order.** All names proposed. Lemmas 1–7 and 15 hold
over a commutative ring; the others are stated over a decidable field.

1. Definitions, as in step 1 of the route: `pfrac_den l`,
   `pfrac_sum l As` (`0` when `As` is shorter than `l`),
   `pfrac_num λ cs`, and `pfrac_fits l css`: the list of lists `css`
   has the length of `l`, and its `j`-th list has length `mⱼ`.
   `pfrac_nums l css` is the list of the `pfrac_num λⱼ csⱼ`.
2. `pfrac_num_cons`: `pfrac_num λ (a :: cs) = const a + (x − λ) · pfrac_num λ cs`
   (by definition, if defined by Horner's rule), and
   `pfrac_num_translate`: `pfrac_num λ cs = ptranslate (− λ) (pclass cs)`.
3. `eval_pfrac_num`: `(pfrac_num λ cs)(z) = Σ_{i < length cs} aᵢ (z − λ)ⁱ`;
   in particular `(pfrac_num λ (a :: cs))(λ) = a`.
4. `deg_lt_pfrac_num`: `deg (pfrac_num λ cs) < length cs`.
5. `eval_npow`: `(Fᵐ)(z) = F(z)ᵐ`. `eval_pfrac_den`:
   `(pfrac_den l)(z) = Π (z − λⱼ)^{mⱼ}`.
6. `cancel_linear_factor`: `T · (x − a) = 0` gives `T = 0`.
   `cancel_npow_linear_factor`: `T · (x − a)ᵐ = 0` gives `T = 0`.
7. `ismonicdeg_mult`: monic of degrees `m` and `d` gives monic of
   degree `m + d`. `ismonicdeg_npow_linear_factor`: `(x − a)ᵐ` is monic
   of degree `m`. `ismonicdeg_pfrac_den`: `pfrac_den l` is monic of
   degree `Σ mⱼ`.
8. `pfrac_den_ne`: if `z ≠ λⱼ` for every `j`, then
   `(pfrac_den l)(z) ≠ 0`.
9. `pfrac_step`: for `P(λ) ≠ 0` and any `r`, with `c = r(λ)/P(λ)` and
   `s` the quotient of `r − const c · P` by `x − λ`:
   `r = const c · P + (x − λ) · s`.
10. `pfrac_peel`: for `P(λ) ≠ 0`, any `r` and any `m`, a list `cs` of
    length `m` and a polynomial `s` with
    `r = pfrac_num λ cs · P + (x − λ)ᵐ · s`. A value, not a mere
    existence.
11. `pfrac_exists` (P1): for `l` with distinct roots and any `f`, a
    polynomial `Q` and `css` with `pfrac_fits l css` and
    `f = Q · pfrac_den l + pfrac_sum l (pfrac_nums l css)`. A value.
12. `pfrac_num_zero`: if `P(λ) ≠ 0`, `deg A < m` and
    `A · P = (x − λ)ᵐ · T`, then `A = 0`.
13. `pfrac_unique`: for `l` with distinct roots and lists `As`, `As′` of
    the length of `l` with `deg Aⱼ < mⱼ` and `deg A′ⱼ < mⱼ`, an equality
    `Q · pfrac_den l + pfrac_sum l As = Q′ · pfrac_den l + pfrac_sum l As′`
    gives `Q = Q′` and `As = As′`.
14. `pfrac_num_inj`: `pfrac_num λ cs = pfrac_num λ cs′` with
    `length cs = length cs′` gives `cs = cs′`. `pfrac_unique_consts`
    (P2): in lemma 13 with `As = pfrac_nums l css` and
    `As′ = pfrac_nums l css′`, both fitting `l`, `css = css′`.
15. `pfrac_ringhom` (P6): for a ring map `φ : poly K → B`, `B` a
    commutative ring, and `u : K → B` with `u(λⱼ) · φ(x − λⱼ) = 1` for
    every `j`: `φ(pfrac_den l) · Π u(λⱼ)^{mⱼ} = 1`;
    `φ(pfrac_sum l As) · Π u(λⱼ)^{mⱼ} = Σⱼ φ(Aⱼ) · u(λⱼ)^{mⱼ}` for `As`
    of the length of `l`; and for `cs = [a₀, …, a_{m−1}]`,
    `φ(pfrac_num λ cs) · u(λ)ᵐ = Σ_{k=1}^{m} φ(const a_{m−k}) · u(λ)ᵏ`.
    This needs no distinctness.
16. `pfrac_eval` (P3): if `f = Q · pfrac_den l + pfrac_sum l (pfrac_nums l css)`,
    `pfrac_fits l css`, and `z ≠ λⱼ` for every `j`, then
    `f(z) / (pfrac_den l)(z) = Q(z) + Σⱼ Σ_{k=1}^{mⱼ} a_{j, mⱼ − k} / (z − λⱼ)ᵏ`.
17. `deg_lt_mult_monic_r`: `deg F < a` and `G` monic of degree `d` give
    `deg (F G) < a + d`. `deg_lt_pfrac_sum`: if `deg Aⱼ < mⱼ` for every
    `j`, then `deg (pfrac_sum l As) < Σ mⱼ`.
18. `pfrac_division` (P4): in lemma 11, `Q` is `pdiv` and the sum is
    `pmod` of `f` by `pfrac_den l`. `pfrac_proper`: if `deg f < Σ mⱼ`
    then `Q = 0`.
19. `pfrac_top_const` (P5): in lemma 11, for `mⱼ ≥ 1`,
    `a_{j,0} = 0` exactly when `f(λⱼ) = 0`. (`a_{j,0}` is `c_{j,mⱼ}`,
    and equals `f(λⱼ) / Π_{i ≠ j} (λⱼ − λᵢ)^{mᵢ}`.)

Tested: lemmas 9–11, 16, 18 and 19 on random rational instances,
including exponents `0`, numerators of degree above the denominator's,
and a comparison with `sympy.apart`; lemmas 12–14 by exhaustive count
over the fields of 2, 3 and 5 elements (the map from `(Q, c)` to the
polynomial is injective, and with `Q = 0` it reaches every polynomial of
degree below `Σ mⱼ`); lemma 10 over `Z/6` with `P(λ)` a unit; lemma 15
through its two uses, values and power series coefficients.

**Already in Quince.**

- `Algebra/PolyRoots.v`, in a section over a commutative ring with
  `Funext`: `linear_factor a` (the class of `[- a, 1]`),
  `ismonicdeg_linear_factor`, `eval_plus`, `eval_mult`, `eval_const`,
  `eval_linear_factor` (`eval (linear_factor a) x = x - a`),
  `pmod_linear_factor` (the remainder by `x − a` is `const (eval F a)`),
  `factor_theorem` (`eval F a = 0` gives
  `F = pdiv (linear_factor a) 1 (ismonicdeg_linear_factor a) F * linear_factor a`;
  the file's notation `pdiv_by a` is local to it),
  `eval_mult_linear_factor`, `deg_lt_mult_monic` (if `T * G` has degree
  below `d + n` and `G` is monic of degree `d`, then `T` has degree
  below `n`). Over an integral domain: `roots_in`, `roots_in_length`,
  and `roots_in_length_decfield` for a decidable field with decidable
  paths.
- `Algebra/PolyDivision.v`: `monic_mult_vanish` (if `T * G` has degree
  below `d` and `G` is monic of degree `d`, then `T = 0`; with
  `T * G = 0` it is the cancellation of lemma 6), `division_unique`,
  `pdiv`, `pmod`, `pdiv_pmod`, `deg_lt_pmod`.
- `Algebra/PolyDegree.v`: `deg_lt`, `deg_lt_plus`, `deg_lt_neg`,
  `deg_lt_zero_path` (degree below `0` is `0`), `deg_bound` (a degree
  bound exists merely), `IsMonicDeg G d` (coefficient `1` at `d` and
  degree below `d + 1`), `ismonicdeg_one`, `pcoeff_mult_top` (for
  `deg F < m + 1` and `deg G < d + 1`: the coefficient of `F * G` at
  `m + d` is the product of the two top coefficients, and
  `deg (F * G) < m + d + 1`; lemma 7's `ismonicdeg_mult` is its two
  halves, and lemma 17 its second half after a case on `a`),
  `pcoeff_mult_monic`.
- `Algebra/PolyEval.v`: `peval f b`, the evaluation of a polynomial
  over `R` at `b` in any commutative ring `B` along a ring map
  `f : R -> B`; `isringhom_peval`; `eval P x` is `peval idmap x P`.
  `Algebra/RingHom.v`: `IsRingHom`, `ringhom_npow` (lemma 5 is this at
  `peval idmap z`), `ringhom_neg`, `ringhom_zero`.
- `Algebra/PolyTranslate.v`: `ptranslate w F` is
  `peval const (var + const w) F`, the polynomial `F(x + w)`;
  `eval_ptranslate` (`eval (ptranslate w F) z = eval F (z + w)`);
  `leval_translate_deg` (the translate of a coefficient list keeps a
  degree bound). With `var + const (- λ) = linear_factor λ` these give
  lemmas 3 and 4 through lemma 2.
- `Algebra/Polynomial.v` and `PolyRing.v`: `poly`, `pclass`, `pcoeff`,
  `const`, `var`, `poly_path` (needs `Funext`), `horner_var`,
  `iscommutativering_poly`, `isringhom_const`, `const_mult`.
- `Hierarchy/Field.v`: `IsDecField`. `Hierarchy/DecField.v`, with no
  decidable paths and no `Funext`: `decfield_div_cancel`
  (`u * (b / u) = b` for `u <> 0`; step 2's `c · P(λ) = r(λ)`),
  `decfield_div_unique` (for lemma 12: `A(λ) P(λ) = 0` gives
  `A(λ) = 0 / P(λ)`), `decfield_mult_nonzero` (lemma 8),
  `decfield_inv_unique` and `decfield_inv_mult` (lemma 16).
- `Hierarchy/Power.v`: `npow`, with `npow x (S n) = x * npow x n` by
  definition, and `npow_add`. `Hierarchy/RangeSum.v`: `sum_range` for
  the sums over `k`. `Hierarchy/List.v`: `InList`, `list_map`.
  `Combinatorics/ListNoDup.v`: `list_nodup`, for "distinct roots" as
  `list_nodup (list_map fst l)`. `Combinatorics/ListSum.v`:
  `list_prod`, `list_sum`.

Quince lacks, by search at `178c0857`: every lemma of the list above;
a product rule for `deg_lt` other than `pcoeff_mult_top`; a lemma that
`eval` commutes with `npow` under that name (`ringhom_npow` gives it);
a gcd, a Bézout identity or coprimality for polynomials; a formal
derivative of `poly` (`Analysis/RealPoly.rpoly_deriv` differentiates
lists of reals, in `Analysis/`); an instance of `IsIntegralDomain` or of
`DecidablePaths` for `poly`.

**Obstacles.**

- No classical step. Neither `ExcludedMiddle` nor a choice principle
  enters, and no decision of paths in `K`: step 2 divides by `P(λ)`,
  which is nonzero by hypothesis, and lemma 12 uses
  `decfield_div_unique` where an integral domain would be assumed.
  `Funext` is a section hypothesis throughout, since `factor_theorem`
  and `poly_path` need it.
- Lemmas 10 and 11 return values. Every piece is a function: the
  constant is a quotient in `K`, and `pdiv` is a function although it is
  defined through the mere `deg_bound`, because `Division` is a
  proposition. Do not truncate the statements.
- The total inverse. P3 is false at a root, where Quince's `/ 0 = 0`
  still gives both sides a value: for `f = 1`, `q = x (x − 1)` and
  `z = 0` the left side is `0` and the right side `−1` (tested). Keep the hypothesis `z ≠ λⱼ`.
- Uniqueness is P2, an identity of polynomials. Uniqueness of the
  function form is false over a finite field: over the field of three
  elements with roots `0` and `1`, the decompositions `Q = x − 2`, `c = 0`
  and `Q = 0`, `c = 0` agree at the only point off the roots (tested).
  Section 25's row (a3) proves it over `C`.
- Distinct roots are needed for P2 and used in P1: with the shape
  `[(1, 1), (1, 1)]` the map from `(Q, c)` to polynomials is not
  injective (tested). An exponent `0` is harmless and
  need not be excluded.
- Layer. `LinearAlgebra/LinearFactors.v` has `mult_linear_factor`,
  `deg_lt_prod_fin` and `ismonicdeg_prod_linear_factor` for products
  over `Fin n`, built on `LinearAlgebra/PermSum.prod_fin`. `Algebra/`
  may not import `LinearAlgebra/`, so this row works over lists and
  proves its own `ismonicdeg_mult`.
- `Algebra/FracField` is beside the point. `FracField (poly K)` needs
  `IsIntegralDomain (poly K)` and `DecidablePaths (poly K)`, neither of
  which exists, and a statement in `K(x)` would still be proved by
  clearing denominators, as Mathlib derives its field forms (lines 425,
  447) from the multiplied-out identity (line 265). The two consumers,
  values at a point and power series coefficients, each need a ring map
  out of `poly K` that inverts `q`; neither map factors through `K(x)`
  without proving that the denominators go to units, which is P6's
  hypothesis. So P1, P2 and P6 are the whole interface.
- de Oliveira's formula `C_{jk} = gⱼ^{(mⱼ−k)}(λⱼ)/(mⱼ − k)!` is left
  out: it needs derivatives of a rational function. A test confirms
  that the constants of lemma 11 satisfy it. P5 is its case `k = mⱼ`.
- `pitfalls.md` entries that apply: "Instance search: missing or wrong
  instances" (`srapply Quotient_ind_hprop` on a polynomial needs
  `IsHSet R` through `Hierarchy/Monoid`; `IsMonicDeg` must be unfolded
  first); "ring_paths and field_paths" (`cring_paths` on sides that
  agree only up to conversion, as after unfolding `pfrac_sum`);
  "Notations" (list notations need `list_scope`; `x / y` is notation for
  `x * / y`, so a `rewrite` to one from the other changes nothing).

**Split.**

1. (A1) `Algebra/PartialFractionsDef`, `PartialFractions`: lemmas 1–11.
   Locators: de Oliveira, Theorem 1 and its proof's first part,
   pp. 6–7; Mathlib, lines 102, 265.
2. (A2) `Algebra/PartialFractionsUnique`: lemmas 12–14. Locators:
   Bradley–Cook, Lemma 2.1 (p. 1520), Proposition 2.3 (p. 1521),
   Theorem 2.4 (p. 1522), Corollary 4.4 (p. 1528); Mathlib, lines 122,
   295.
3. (A3) `Algebra/PartialFractionsEval`: lemmas 15–19. Locators: de
   Oliveira, Theorem 1 (p. 6), for the function form; Bradley–Cook,
   (2.2) and (2.3) (p. 1519), Corollary 4.9 (p. 1529); Mathlib,
   lines 341, 378.

**Faults in the source.**

- de Oliveira, p. 7, the display of the part "Formula": inside the
  bracket the sum over `2 ≤ j ≤ m`, `1 ≤ kⱼ ≤ mⱼ` is printed with the
  term `Cⱼkⱼ / (z − λⱼ)^{mⱼ}`. It should be `C_{jkⱼ} / (z − λⱼ)^{kⱼ}`,
  the terms of the theorem's decomposition. Read on the rendered page;
  a test on `q = z² (z − 1)²` confirms that the identity for `g₁`
  holds with exponent `kⱼ` and fails with `mⱼ`. The argument is not
  affected: it only uses that the bracket is smooth near `λ₁`.
- de Oliveira, p. 6, the statement of Theorem 1: the list of constants
  ends `C_{m₁1}, …, C_{m₁mₘ}`; the display two lines below has
  `C_{m1}, …, C_{mmₘ}`, which is what is meant. Read on the rendered
  page.
- Bradley–Cook, p. 1522, the proof of Theorem 2.4: the cleared equation
  prints `g(x)/(x − rⱼ)ⁱ` twice where (2.3) has `g(x)/(x − rᵢ)ʲ`. Read
  on the rendered page. On p. 1519 the count of (2.4) is printed
  `k₁ + ⋯ + kₙ + 2s₁ + ⋯ + 2sₙ`; the first sum should end at `kₘ`.
- Mathlib, the docstring of
  `eq_quo_mul_prod_pow_add_sum_rem_mul_prod_pow` (lines 259–264) calls
  the terms `r i j / g i ^ (j + 1)`. The statement's term (lines
  270–271) is `r i j * g i ^ j * ∏ (k ≠ i), g k ^ n k`, which after
  division is `r i j / g i ^ (n i − j)`; line 352 reverses the index
  (`r i j.rev`) to reach the `(j + 1)` form of line 341. The theorem
  is right, since `r` is bound by an existential; only the docstring's
  index is not the statement's. Read in the file; a test compares
  the two readings on `g = x − 3`, `n = 2`. This hint's `a_{j,i}` is
  Mathlib's `r j i` of line 265.

**Checked against.** de Oliveira, pp. 6–7 (rendered pages); Bradley–Cook,
pp. 1519–1522, 1528, 1529 (rendered pages), p. 1523 (page text); Mathlib
`PartialFractions.lean`, read whole at the commit named. The Quince
declarations named were read and found by `git grep` at `178c0857`;
nothing was typechecked.
