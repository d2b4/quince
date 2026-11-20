# Hints: 9. Algebra

A hint for one absent original node of section 9 of the concept map,
[09-algebra.md](../concept-map/09-algebra.md): the row "Polynomials over
a commutative ring (b)", partial fractions over a decidable field.
[README.md](README.md) says what a hint holds. Section 25's row "The
fundamental theorem of algebra (a3)" applies this row over `C`; its hint
is in [25-complex.md](25-complex.md). **The hint for row (b) was not typechecked.** (A hint for another row says under "Checked against" what was typechecked.)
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

## Polynomials over a commutative ring (c)

Landed on 2026-11-19 as `Algebra/MPoly.v` and `Algebra/MPolyMap.v`, as
written below, with `mpoly_map_const` added and Examples at `n = 0`
(`mpoly_eval_zero`, `mpoly_map_zero`, `mpoly_rename_zero`): at `n = 1`
`mpoly_map` is not `peval (const o phi) var` by `idpath`, since the
instance argument of `peval` differs. `MPolyMap` imports
`Spaces.Int` for the name `Int`.

Ready. It needs only the parent row's `Algebra/Polynomial.v`,
`PolyRing.v` and `PolyEval.v`. Every statement of this row is proved in
the scratch files, about 230 lines in all.

**Works and notation, for this hint and the three after it.** Works read:

- Kock, *Synthetic Differential Geometry*, 2nd edition (2006),
  sections I.12, I.16 and III.1, cited as "Kock" by printed page. PDF
  page = printed page + 12.
- Cherubini, Coquand and Hutzler, "A Foundation for Synthetic Algebraic
  Geometry", arXiv 2307.00073v2, cited as "CCH". PDF page = printed
  page.
- Myers, "Orbifolds as microlinear types in synthetic differential
  cohesive homotopy type theory", arXiv 2205.15887v1, section 4, cited
  as "Myers". PDF page = printed page. Read in the stored TeX source.
- Lamiaux, Ljungström and Mörtberg, "Computing Cohomology Rings in
  Cubical Agda", arXiv 2212.04182v1, section 4. PDF page = printed
  page.
- Bernard, Bertot, Rideau and Strub, "Formal Proofs of Transcendence
  for e and π as an Application of Multivariate and Symmetric
  Polynomials", arXiv 1512.02791v1, section 3.2. The stored copy has no
  printed page numbers; it is cited by PDF page.
- Zeuner and Mörtberg, "A Univalent Formalization of Constructive
  Affine Schemes", arXiv 2212.02902v2, cited by PDF page 8; its printed
  page number was not checked.
- Mathlib at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`,
  `Mathlib/Algebra/MvPolynomial/Basic.lean`, `Eval.lean`, `Rename.lean`,
  `Equiv.lean`, `Mathlib/RingTheory/FinitePresentation.lean` and
  `FiniteStability.lean`, cited by declaration name and line, for
  statement shapes only.
- agda-unimath at commit `75518656f287c203b41cb7f71df46e02b987a084`:
  `src/commutative-algebra/polynomials-commutative-rings.lagda.md` has
  polynomials in one variable only. A `grep` of `src/commutative-algebra`
  and `src/ring-theory` for polynomials in several variables and for
  finitely presented rings or algebras found nothing, so nothing below
  follows it.

The hint quotes two phrases from its sources, both marked with
quotation marks and a locator. Every other sentence about a source is a paraphrase. A line
beginning "Departure" marks each place where a statement leaves its
source's form.

Notation. `k` is a bundled `CommutativeRing` (`Hierarchy/AlgebraStructures.v`).
`B`, `C` are types with `IsCommutativeRing`. A *ring under `k`* is such
a `B` with a ring homomorphism `f : k → B`; a homomorphism *over `f`* is
a ring homomorphism `g` out of a ring under `k`, by `ι`, with
`g (ι a) = f a`.

**Statements.**

1. Mathlib, `Mathlib/Algebra/MvPolynomial/Eval.lean`. `eval₂Hom`
   (line 158): for a ring homomorphism `f : R →+* S₁` and a map
   `g : σ → S₁`, a ring homomorphism `MvPolynomial σ R →+* S₁`.
   `eval₂Hom_C` (line 181) and `eval₂Hom_X'` (line 185): it is `f` on
   constants and `g` on variables. `eval₂_comp_left` (line 214): a ring
   homomorphism `k` after an evaluation is the evaluation along `k ∘ f`
   at `k ∘ g`. `eval₂_eta` (line 222): evaluating at the constants and
   the variables is the identity. `map` (line 330) and `eval₂_map`
   (line 441): change of coefficients, and evaluation after it.
   `aeval_unique` (line 600): an algebra homomorphism is the evaluation
   at its values on the variables.
   `Mathlib/Algebra/MvPolynomial/Basic.lean`, `ringHom_ext` (line 390):
   two ring homomorphisms that agree on constants and on variables are
   equal. `Mathlib/Algebra/MvPolynomial/Rename.lean`, `rename`
   (line 54) and `eval₂_rename` (line 239).
   `Mathlib/Algebra/MvPolynomial/Equiv.lean`, `finSuccEquiv` (line 645):
   polynomials in `n + 1` variables are one-variable polynomials over
   polynomials in `n` variables; `isEmptyAlgEquiv` (line 261): in no
   variables they are `R`. Mathlib's `MvPolynomial` (`Basic.lean`,
   line 80) is a monoid algebra on finitely supported exponents, for
   any type `σ` of variables.
2. CCH, Definition 1.3.9, p. 6: `𝔸ⁿ`, the spectrum of
   `R[X₁, …, Xₙ]`, is in bijection with `Rⁿ` by the universal property
   of the polynomial ring. This is the only use the paper makes of
   polynomials in several variables in what was read.
3. Bernard, Bertot, Rideau and Strub, section 3.2, PDF p. 6. Three
   representations are compared for Coq with canonical structures. The
   iterated one, a `Fixpoint` returning a `ringType`, is reported to
   work as a definition but, in their words, it "triggers a complexity
   explosion in the Coq unification algorithm", and they report never
   having given it an integral domain structure. Of a quotient of ring
   expressions they expect the proofs that functions respect the
   quotient to be harder than necessary. They choose a monoid algebra: formal sums over a free
   commutative monoid on `n` generators, and prove it isomorphic as a
   ring to the iterated form.
4. Lamiaux, Ljungström and Mörtberg, section 4.3, p. 9. They grant the
   iterated form one benefit: a property is proved for
   `R[X₁, …, Xₙ]` by proving that it passes from `R` to `R[X]`. For
   Cubical Agda they instead index a direct sum, a higher inductive
   type, by vectors of `n` naturals. They report that proving
   `R[X₁, …, Xₙ]/(X₁, …, Xₙ) ≅ R` "would be very cumbersome" with
   iterated one-variable polynomials.
5. Zeuner and Mörtberg, PDF p. 8: the type of `R`-algebras is
   equivalent to the type of commutative rings with a ring homomorphism
   from `R`, and an algebra homomorphism is a ring homomorphism that
   commutes with the two structure maps. The paper has nothing on
   polynomials in several variables or on presented algebras.

The forms to prove.

- M1 (the ring). For `k : CommutativeRing` and `n : nat`, a commutative
  ring `mpoly k n`, with `mpoly k 0 = k` and
  `mpoly k (n + 1) = poly (mpoly k n)` by computation; a ring
  homomorphism `mpoly_const : k → mpoly k n`; elements `mpoly_var i`
  for `i : Fin n`.
- M2 (evaluation). For a commutative ring `B`, a ring homomorphism
  `f : k → B` and `b : Fin n → B`, a ring homomorphism
  `mpoly_eval f b : mpoly k n → B` with value `f a` at the constant `a`
  and `b i` at the variable `i`.
- M3 (uniqueness). A ring homomorphism with those values is
  `mpoly_eval f b`. So two ring homomorphisms out of `mpoly k n` that
  agree on constants and variables agree.
- M4 (consequences). A ring homomorphism after an evaluation is an
  evaluation; evaluating at the constants and variables is the
  identity; change of coefficients along `φ : k → k'` and renaming
  along `s : Fin n → Fin n'` are evaluations, and evaluation after
  either is an evaluation. Over the integers, a ring homomorphism out
  of `mpoly Int n` is determined by its values on the variables.

Departure from Mathlib: the variables are `Fin n`, not an arbitrary
type, and coefficients are a commutative ring, not a semiring. The
statements are those of items 1 and 2 in this form.

**Route.**

The representation. Four were considered.

- Iterated one-variable polynomials, by recursion on `n` through a
  bundled `CommutativeRing`. **Recommended.** It compiles as written
  below; Rocq finds `IsCommutativeRing (mpoly k n)` by instance search;
  the universal property M2 and M3 follows from `peval` and
  `peval_unique` by induction, with no `Funext` in any statement;
  `mpoly k 1` is `poly` by computation; and over the integers the
  carrier stays in `Set`. The explosion of item 3 does not occur with
  Quince's type classes: no scratch build was slow, and the two that
  were timed took two seconds each.
  What it gives up is item 4's point: nothing here speaks of monomials,
  coefficients or degrees, and a statement about them would go through
  the nested structure. Section 29 needs none: its three rows use maps
  out of polynomial rings and out of their quotients, and identify
  rings by matching universal properties.
- Coefficient functions on multi-indices. Quince's multi-indices,
  `Analysis/MultiIndex.v`, are over the reals and in a layer `Algebra/`
  may not import, so this needs finitely supported functions on
  `Fin n → nat`, a product by finite sums over decompositions, and the
  ring laws for it: a development the size of `Algebra/PolyList.v`,
  `PolyCongruence.v`, `Polynomial.v` and `PolyRing.v` again. It would
  pay only if a later row needs coefficients.
- A quotient of terms. `Hierarchy/CRingNormal.v` has ring expressions
  `cexpr` in variables indexed by `nat` with integer constants, and
  `Algebra/CRingNormalComplete.v` has the provable-equality relation
  `cx_equiv` on them. That is the free commutative ring on countably
  many generators as a setoid, over `Int` only, with no ring structure
  on a quotient type. Generalising the constants to `k` and building
  the quotient ring is more work than the recursion, and item 3
  reports the same of the Coq attempt.
- The symmetric algebra of a free module. `Tensor/SymmetricAlgebra.v`
  and `SymmetricAlgebraRec.v` have the free commutative algebra on a
  module (`salg_carrier`, `salg_rec`, `salg_rec_unique`), so the one on
  `fvec n` is a polynomial ring in `n` variables. `Algebra/` and
  `Synthetic/` may not import `Tensor/`, so section 29 cannot use it.
  Not recommended for that reason alone.

Steps.

1. `poly_cring A`: the polynomial ring over a bundled commutative ring,
   bundled. `PolyRing.v` has `poly_ring`, a bundled `Ring`; the
   `CommutativeRing` is one line from `iscommutativering_poly`.
2. `mpoly_cring k n` by recursion on `n`, and `mpoly k n` for its
   carrier.
3. `mpoly_const` and `mpoly_var` by recursion. The last index of
   `Fin (n + 1)` is the outermost variable.
4. `mpoly_eval`, with its homomorphism proof carried through the
   recursion as a pair: at `n + 1` it is `peval` of the evaluation at
   `n`, and `peval` takes the homomorphism proof of its coefficient
   map as an instance.
5. `mpoly_eval_const`, `mpoly_eval_var` and `mpoly_eval_unique` by
   induction on `n`, from `peval_const`, `peval_var` and
   `peval_unique`.
6. M4: each is one application of `mpoly_eval_unique`.

**Lemmas in build order.** From a scratch file; all proved there.

```coq
Definition poly_cring (A : CommutativeRing) : CommutativeRing
  := Build_CommutativeRing (poly (R := A)) _ _ _ _ _ _.

Fixpoint mpoly_cring (k : CommutativeRing) (n : nat) : CommutativeRing
  := match n with
     | O => k
     | S n => poly_cring (mpoly_cring k n)
     end.

Notation mpoly k n := (cring_carrier (mpoly_cring k n)).

Example mpoly_cring_iscring (k : CommutativeRing) (n : nat)
  : IsCommutativeRing (mpoly k n) := _.
Example mpoly_succ (k : CommutativeRing) (n : nat)
  : mpoly k (S n) = poly (R := mpoly k n) := idpath.

Fixpoint mpoly_const (k : CommutativeRing) (n : nat) : k -> mpoly k n
  := match n with
     | O => idmap
     | S n => fun a => const (mpoly_const k n a)
     end.

Global Instance isringhom_mpoly_const (k : CommutativeRing) (n : nat)
  : IsRingHom (mpoly_const k n).

Fixpoint mpoly_var (k : CommutativeRing) (n : nat) : Fin n -> mpoly k n
  := match n with
     | O => fun i => Empty_rec i
     | S n => fun i => match i with
                       | inl j => const (mpoly_var k n j)
                       | inr _ => var
                       end
     end.

Section Eval.
  Context (k : CommutativeRing) {B : Type} `{IsCommutativeRing B}
    (f : k -> B) `{hf : !IsRingHom f}.

  Fixpoint mpoly_eval_hom (n : nat) : (Fin n -> B) -> {g : mpoly k n -> B & IsRingHom g}
    := match n with
       | O => fun _ => (f; hf)
       | S n => fun b =>
           let g := mpoly_eval_hom n (fun i => b (inl i)) in
           (peval g.1 (IsRingHom0 := g.2) (b (inr tt));
            isringhom_peval g.1 (IsRingHom0 := g.2) (b (inr tt)))
       end.

  Definition mpoly_eval {n : nat} (b : Fin n -> B) : mpoly k n -> B
    := (mpoly_eval_hom n b).1.

  Global Instance isringhom_mpoly_eval {n : nat} (b : Fin n -> B)
    : IsRingHom (mpoly_eval b) := (mpoly_eval_hom n b).2.

  Example mpoly_eval_succ {n : nat} (b : Fin (S n) -> B) (P : mpoly k (S n))
    : mpoly_eval b P = peval (mpoly_eval (fun i => b (inl i))) (b (inr tt)) P := idpath.

  Theorem mpoly_eval_const {n : nat} (b : Fin n -> B) (a : k)
    : mpoly_eval b (mpoly_const k n a) = f a.

  Theorem mpoly_eval_var {n : nat} (b : Fin n -> B) (i : Fin n)
    : mpoly_eval b (mpoly_var k n i) = b i.

  Theorem mpoly_eval_unique {n : nat} (b : Fin n -> B) (g : mpoly k n -> B)
    `{!IsRingHom g} (hc : forall a, g (mpoly_const k n a) = f a)
    (hv : forall i, g (mpoly_var k n i) = b i) (P : mpoly k n)
    : g P = mpoly_eval b P.
End Eval.

Corollary mpoly_hom_ext (k : CommutativeRing) {B : Type} `{IsCommutativeRing B} {n : nat}
  (g g' : mpoly k n -> B) `{!IsRingHom g} `{!IsRingHom g'}
  (hc : forall a, g (mpoly_const k n a) = g' (mpoly_const k n a))
  (hv : forall i, g (mpoly_var k n i) = g' (mpoly_var k n i)) (P : mpoly k n)
  : g P = g' P.
```

Outside the section the evaluation is called as `mpoly_eval k f b P`.
From a scratch file; all proved there.

```coq
Lemma mpoly_eval_ext (k : CommutativeRing) {B : Type} `{IsCommutativeRing B}
  (f f' : k -> B) `{!IsRingHom f} `{!IsRingHom f'} {n : nat} (b b' : Fin n -> B)
  (hf : forall a, f a = f' a) (hb : forall i, b i = b' i) (P : mpoly k n)
  : mpoly_eval k f b P = mpoly_eval k f' b' P.

Lemma mpoly_eval_natural (k : CommutativeRing) {B C : Type} `{IsCommutativeRing B}
  `{IsCommutativeRing C} (f : k -> B) `{!IsRingHom f} (h : B -> C) `{!IsRingHom h}
  {n : nat} (b : Fin n -> B) (P : mpoly k n)
  : h (mpoly_eval k f b P) = mpoly_eval k (h o f) (fun i => h (b i)) P.

Lemma mpoly_eval_eta (k : CommutativeRing) {n : nat} (P : mpoly k n)
  : mpoly_eval k (mpoly_const k n) (mpoly_var k n) P = P.

Definition mpoly_map {k k' : CommutativeRing} (phi : k -> k') `{!IsRingHom phi} (n : nat)
  : mpoly k n -> mpoly k' n
  := mpoly_eval k (mpoly_const k' n o phi) (mpoly_var k' n).

Global Instance isringhom_mpoly_map {k k' : CommutativeRing} (phi : k -> k')
  `{!IsRingHom phi} (n : nat) : IsRingHom (mpoly_map phi n) := _.

Lemma mpoly_eval_map {k k' : CommutativeRing} (phi : k -> k') `{!IsRingHom phi}
  {B : Type} `{IsCommutativeRing B} (f : k' -> B) `{!IsRingHom f} {n : nat}
  (b : Fin n -> B) (P : mpoly k n)
  : mpoly_eval k' f b (mpoly_map phi n P) = mpoly_eval k (f o phi) b P.

Definition mpoly_rename (k : CommutativeRing) {n n' : nat} (s : Fin n -> Fin n')
  : mpoly k n -> mpoly k n'
  := mpoly_eval k (mpoly_const k n') (fun i => mpoly_var k n' (s i)).

Global Instance isringhom_mpoly_rename (k : CommutativeRing) {n n' : nat} (s : Fin n -> Fin n')
  : IsRingHom (mpoly_rename k s) := _.

Lemma mpoly_eval_rename (k : CommutativeRing) {B : Type} `{IsCommutativeRing B}
  (f : k -> B) `{!IsRingHom f} {n n' : nat} (s : Fin n -> Fin n') (b : Fin n' -> B)
  (P : mpoly k n)
  : mpoly_eval k f b (mpoly_rename k s P) = mpoly_eval k f (fun i => b (s i)) P.

Definition int_cring : CommutativeRing := Build_CommutativeRing Int _ _ _ _ _ _.

Check (fun n : nat => (mpoly int_cring n : Set)).

Lemma mpoly_int_hom_ext {B : Type} `{IsCommutativeRing B} {n : nat}
  (g g' : mpoly int_cring n -> B) `{!IsRingHom g} `{!IsRingHom g'}
  (hv : forall i, g (mpoly_var int_cring n i) = g' (mpoly_var int_cring n i))
  (P : mpoly int_cring n) : g P = g' P.

Example mpoly_one (k : CommutativeRing) : mpoly k 1 = poly (R := k) := idpath.
Example mpoly_one_var (k : CommutativeRing) : mpoly_var k 1 (inr tt) = var := idpath.
```

Small cases: `mpoly_succ`, `mpoly_eval_succ`, `mpoly_one` and
`mpoly_one_var` hold by `idpath`, so in one variable the row's
definitions are `poly`, `var` and `peval`.

**Already in Quince.**

- `Algebra/Polynomial.v`: `poly` (a quotient of lists), `const`, `var`.
- `Algebra/PolyRing.v`: `iscommutativering_poly`, `isringhom_const`,
  and `poly_ring`, which bundles a `Ring`, not a `CommutativeRing`.
- `Algebra/PolyEval.v`: `peval`, `isringhom_peval`, `peval_const`,
  `peval_var`, `peval_unique`. The uniqueness lemma exists; M3 is its
  iterate.
- `Algebra/RingHom.v`: `IsRingHom`, `isringhom_id`,
  `isringhom_compose`.
- `Algebra/IntInitial.v`: `ringhom_int_agree`, used for
  `mpoly_int_hom_ext`. `Numbers/Int.v`: `iscommutativering_int`. No
  bundled commutative ring of integers exists; `int_cring` is proposed.
- `Hierarchy/AlgebraStructures.v`: the record `CommutativeRing`, whose
  projections are instances. `Hierarchy/Fin.v`: `Fin`, with
  `Fin (S n) = Fin n + Unit`.
- Not found at `2c4ebfcd` (`git grep -w` in `theories/`): `mpoly`,
  `poly_cring`, `mpoly_cring`.

**Obstacles.**

- No `ExcludedMiddle`, no choice, no `Univalence`, and no `Funext` in
  any statement of this row.
- The recursion and its ring structure. `docs/standards/hierarchy.md`
  keeps structure records for forming or quantifying over structures;
  a recursion whose value is a ring is such a use. Instance search
  then finds the ring structure of `mpoly k n` through the record's
  projections. With `mpoly` a `Definition` for the carrier in place of
  the `Notation`, search still finds it (in a scratch file,
  `mpoly_def_iscring`).
- `mpoly_cring` has one universe level, shared by `k` and the result.
  `mpoly int_cring n : Set` typechecks, so the integers' polynomials
  stay in `Set`; pitfall `universes-diagnosis.md` (`IsRing` is not
  cumulative with `Int`'s in `Set`) did not bite here.
- Instance search does not fill the `IsRingHom` proofs inside
  `mpoly_eval_hom`: with `_` in their place Rocq reports unresolved
  type-class evars. Name the section's hypothesis
  (`` `{hf : !IsRingHom f} ``) and give `peval` its instance by name,
  `(IsRingHom0 := g.2)`, as above.
- `Empty_rec _` in `mpoly_var` fails with "Cannot infer this
  placeholder of type Empty"; write `fun i => Empty_rec i`.
- Peeling the innermost variable instead
  (`mpoly k (S n) = mpoly (poly_cring k) n`) would avoid the pair in
  step 4 but loses `mpoly_succ` by computation, which the proofs by
  induction use. Not tried.
- Pitfall `instances-missing.md`: `srapply Quotient_ind_hprop` on a
  polynomial needs `IsHSet R` through `Hierarchy/Monoid`. No proof of
  this row inducts on the quotient; they go through `peval_unique`.

**Split.** One batch. Proposed files: `Algebra/MPoly.v` for M1 to M3
and `Algebra/MPolyMap.v` for M4. Mathlib `Eval.lean` lines 158 to 222;
CCH p. 6.

**Faults in the source.** None found in the passages read. Item 3's
report is about Coq with canonical structures and was not reproduced
here; it is not a fault.

**Checked against.** Mathlib (lines of the files named above); Cherubini,
Coquand and Hutzler, p. 6 (rendered pages); Bernard, Bertot, Rideau and
Strub; Lamiaux, Ljungström and Mörtberg, p. 9 (rendered pages); Zeuner and
Mörtberg; agda-unimath; Quince's own documents. The Quince declarations
named were found by `git grep` at `2c4ebfcd`, and the statements typecheck
there in scratch files outside the repository; the hint says which have a
proof that compiled and which are `Admitted`.

## Presented commutative rings

Landed 2026-11-19: P1 to P5 in `Algebra/RingPresentation.v`;
`rpres_free`, `rpres_free_equiv`, `rpres_trunc` and
`rpres_trunc_sol_iff` (now proved, by `ringhom_npow` and
`mpoly_eval_var`) in `Algebra/RingPresentationFree.v`. `rpres_eval` and
`IsSQC` were left to section 29's row (e).

**Statements.**

1. Kock, I.12, p. 43. With `k` a commutative ring, a finitely presented
   `k`-algebra is one of the form
   `B = k[X₁, …, Xₙ]/(f₁(X₁, …, Xₙ), …, f_m(X₁, …, Xₙ))` (12.1), the
   `f_i` polynomials with coefficients in `k`. Examples: `k[X]`;
   `k[X]/(X²)`, written `k[ε]`; `k[X, Y]/(X² + Y² − 1)`. A presentation
   carves out of `Cⁿ`, for a commutative `k`-algebra `C`, the solutions
   of the `f_i`: all of `C`, the `c` with `c² = 0`, and the unit
   circle. The object carved out is written `Spec_C(B)`.
2. CCH, section 8.1.2, p. 31. A presentation over a ring `L` is
   `ξ = (n, m, q₁, …, q_m)` with the `q_i` in `L[X₁, …, Xₙ]`. It has
   an extension `ι : L → L_ξ = L[X₁, …, Xₙ]/(q₁, …, q_m)` in which the
   system has a solution `s_ξ`. For another extension `f : L → M` and
   a solution `s` in `Mⁿ` there is exactly one map
   `i(f, s) : L_ξ → M` with `i(f, s) s_ξ = s` and `i(f, s) ∘ ι = f`;
   and `i(ι, s_ξ)` is the identity.
3. CCH, Definition 1.3.9, p. 6: the spectrum of a finitely presented
   `R`-algebra `A` is `Spec A :≡ Hom_{R-Alg}(A, R)`. Myers,
   Definition 4.1.5 and Remark 4.1.6, p. 31: the same definition, and
   for a presented algebra the spectrum is the set of solutions of the
   relations in `Rⁿ`, by the universal properties of quotients and
   polynomial algebras.

The forms to prove.

- P1. A presentation over `k`: numbers `n` and `m` and
  `q : Fin m → mpoly k n`.
- P2. The presented ring `rpres_cring ξ`, a commutative ring, with a
  ring homomorphism `rpres_const` from `k`, elements `rpres_gen i`,
  and every relation zero in it.
- P3. For a ring `B` under `k` by `f`, a solution is `b : Fin n → B`
  with every `q j` evaluating to `0` along `f` at `b`. A solution gives
  a ring homomorphism `rpres_rec ξ f b` over `f` that takes
  `rpres_gen i` to `b i`. This is item 2's `i(f, s)`.
- P4. It is the only one; two homomorphisms that agree on constants
  and generators agree; a homomorphism over `f` is `rpres_rec` at the
  solution it gives.
- P5. Under `Funext`, the ring homomorphisms over `f` are equivalent to
  the solutions. At `f` the identity of `k` this is item 3: the
  spectrum is the type of solutions in `k`.
- P6. The presentation with no relations presents `mpoly k n`: the
  quotient map is an equivalence.

Departure from Kock and CCH: the statements are over a ring under `k`
given by a ring homomorphism, not over a `k`-algebra with a scalar
action; item 5 of the previous row is why the two agree, and the next
row has the bridge to `IsAlgebra`. Departure from section 29's sketch:
presentations are over any `k`, not over `Int` only, since row (e)
needs them over its ring `R`.

**Route.**

1. The relations as a predicate on `mpoly k n`, the ideal they
   generate, the quotient ring, bundled.
2. `rpres_rel_zero` from `qr_class_ideal` and `ideal_generated_in`.
3. An evaluation at a solution vanishes on the ideal: the kernel of
   `mpoly_eval k f b` is an ideal containing the relations, so
   `ideal_generated_rec` applies. Then `qr_rec`.
4. Uniqueness from `qr_rec_unique` and `mpoly_eval_unique`. The
   extensionality lemma by `Quotient_ind_hprop` and `mpoly_hom_ext`.
5. P5 by `equiv_adjointify`; both round trips are paths in a sigma type
   over a proposition, by `path_sigma_hprop`.
6. P6: the inverse is `rpres_rec` at the variables; one round trip is
   `rpres_hom_ext`, the other `mpoly_eval_eta`.

**Lemmas in build order.** From a scratch file; all proved there.

```coq
Record RingPresentation (k : CommutativeRing) := {
  rpres_gens : nat ;
  rpres_rels : nat ;
  rpres_rel : Fin rpres_rels -> mpoly k rpres_gens }.

Arguments rpres_gens {k} _.
Arguments rpres_rels {k} _.
Arguments rpres_rel {k} _ _.

Section Presented.
  Context {k : CommutativeRing} (xi : RingPresentation k).

  Local Notation n := (rpres_gens xi).
  Local Notation P := (mpoly k (rpres_gens xi)).

  Definition rpres_relators (p : P) : Type := {j : Fin (rpres_rels xi) & rpres_rel xi j = p}.
  Definition rpres_ideal : P -> Type := ideal_generated rpres_relators.
  Global Instance isideal_rpres_ideal : IsIdeal rpres_ideal := isideal_generated _.
  Definition rpres_carrier : Type := qr_carrier rpres_ideal.
  Definition rpres_cring : CommutativeRing
    := Build_CommutativeRing rpres_carrier _ _ _ _ _ (iscommutativering_qr rpres_ideal).
  Definition rpres_class : P -> rpres_cring := qr_class rpres_ideal.
  Global Instance isringhom_rpres_class : IsRingHom rpres_class := isringhom_qr_class rpres_ideal.
  Definition rpres_const (a : k) : rpres_cring := rpres_class (mpoly_const k n a).
  Global Instance isringhom_rpres_const : IsRingHom rpres_const
    := isringhom_compose (mpoly_const k n) rpres_class.
  Definition rpres_gen (i : Fin n) : rpres_cring := rpres_class (mpoly_var k n i).

  Lemma rpres_rel_zero (j : Fin (rpres_rels xi)) : rpres_class (rpres_rel xi j) = 0.

  Context {B : Type} `{IsCommutativeRing B} (f : k -> B) `{!IsRingHom f}.

  Definition rpres_sol : Type
    := {b : Fin n -> B & forall j, mpoly_eval k f b (rpres_rel xi j) = 0}.

  Lemma rpres_vanish (b : rpres_sol) (p : P) : rpres_ideal p -> mpoly_eval k f b.1 p = 0.

  Definition rpres_rec (b : rpres_sol) : rpres_cring -> B
    := qr_rec rpres_ideal (mpoly_eval k f b.1) (rpres_vanish b).
  Global Instance isringhom_rpres_rec (b : rpres_sol) : IsRingHom (rpres_rec b)
    := isringhom_qr_rec rpres_ideal _ _.

  Theorem rpres_rec_const (b : rpres_sol) (a : k) : rpres_rec b (rpres_const a) = f a.
  Theorem rpres_rec_gen (b : rpres_sol) (i : Fin n) : rpres_rec b (rpres_gen i) = b.1 i.

  Theorem rpres_rec_unique (b : rpres_sol) (g : rpres_cring -> B) `{!IsRingHom g}
    (hc : forall a, g (rpres_const a) = f a) (hv : forall i, g (rpres_gen i) = b.1 i)
    (x : rpres_cring) : g x = rpres_rec b x.

  Definition rpres_sol_of_hom (g : rpres_cring -> B) `{!IsRingHom g}
    (hc : forall a, g (rpres_const a) = f a) : rpres_sol.
End Presented.

Theorem rpres_hom_ext {k : CommutativeRing} (xi : RingPresentation k) {B : Type}
  `{IsCommutativeRing B} (g g' : rpres_cring xi -> B) `{!IsRingHom g} `{!IsRingHom g'}
  (hc : forall a, g (rpres_const xi a) = g' (rpres_const xi a))
  (hv : forall i, g (rpres_gen xi i) = g' (rpres_gen xi i)) (x : rpres_cring xi)
  : g x = g' x.

Lemma rpres_rec_sol_of_hom {k : CommutativeRing} (xi : RingPresentation k) {B : Type}
  `{IsCommutativeRing B} (f : k -> B) `{!IsRingHom f} (g : rpres_cring xi -> B)
  `{!IsRingHom g} (hc : forall a, g (rpres_const xi a) = f a) (x : rpres_cring xi)
  : rpres_rec xi f (rpres_sol_of_hom xi f g hc) x = g x.

Theorem rpres_hom_equiv `{Funext} {k : CommutativeRing} (xi : RingPresentation k)
  {B : Type} `{IsCommutativeRing B} (f : k -> B) `{!IsRingHom f}
  : {g : rpres_cring xi -> B & (IsRingHom g * (forall a, g (rpres_const xi a) = f a))%type}
    <~> rpres_sol xi f.
```

Outside the section the recursor is called as `rpres_rec xi f b x`.
From a scratch file; proved there.

```coq
Definition rpres_free (k : CommutativeRing) (n : nat) : RingPresentation k
  := {| rpres_gens := n ; rpres_rels := 0 ; rpres_rel := fun j : Empty => Empty_rec j |}.

Definition rpres_free_sol (k : CommutativeRing) (n : nat)
  : rpres_sol (rpres_free k n) (B := mpoly k n) (mpoly_const k n)
  := (mpoly_var k n; fun j : Empty => Empty_rec j).

Theorem rpres_free_equiv (k : CommutativeRing) (n : nat)
  : IsEquiv (rpres_class (rpres_free k n)).
```

From the scratch files: the presentation
of `k[X]/(X^(m+1))` and what section 29 reads off. `rpres_trunc`,
`rpres_eval` and `IsSQC` are definitions and typecheck;
`rpres_trunc_sol_iff` is `Admitted`.

```coq
Definition rpres_trunc (k : CommutativeRing) (m : nat) : RingPresentation k
  := {| rpres_gens := 1 ; rpres_rels := 1 ;
        rpres_rel := fun _ => npow (mpoly_var k 1 (inr tt)) (S m) |}.

Lemma rpres_trunc_sol_iff (k : CommutativeRing) (m : nat) {C : Type} `{IsCommutativeRing C}
  (g : k -> C) `{!IsRingHom g} (c : Fin 1 -> C)
  : (forall j, mpoly_eval k g c (rpres_rel (rpres_trunc k m) j) = 0)
    <-> npow (c (inr tt)) (S m) = 0.

Definition rpres_eval {k : CommutativeRing} (xi : RingPresentation k)
  (x : rpres_cring xi) : rpres_sol xi (B := k) idmap -> k
  := fun c => rpres_rec xi idmap c x.

Definition IsSQC (k : CommutativeRing) : Type
  := forall xi : RingPresentation k, IsEquiv (rpres_eval xi).
```

`rpres_eval` and `IsSQC` belong to section 29's row (e), not to this
row; they are here to show that the row's interface carries them.

**Already in Quince.**

- `Algebra/Ideal.v`: `IsIdeal`, `isideal_kernel`.
  `Algebra/IdealGenerated.v`: `ideal_generated`, `isideal_generated`,
  `ideal_generated_in`, `ideal_generated_rec`.
- `Algebra/QuotientRing.v`: `qr_carrier`, `qr_class`,
  `isringhom_qr_class`, `qr_class_ideal`, `qr_rec`, `isringhom_qr_rec`,
  `qr_rec_unique`, `iscommutativering_qr`. `kernel_qr_class` needs
  `Univalence`; the route does not use it.
- `Algebra/RingHom.v`: `ringhom_zero`; `ishprop_isringhom` under
  `Funext`, for P5.
- `Algebra/Presentation.v` presents groups, not rings: a record
  `Presentation` of generators and relators in a free group, with
  `presented_group` and `pres_rec`. Its names `Presentation`, `pres_*`,
  `presented_*` and `relators` are taken, so this row uses
  `RingPresentation` and `rpres_*`.
- `Algebra/RingPrecategory.v`: `cring_precategory`, `cring_object`.
  With `Categories/Category.v`'s `induced_precategory` they give the
  category of presentations, which typechecks (in a scratch file):

```coq
Definition fp_site `{Funext} (k : CommutativeRing) : PreCategory
  := induced_precategory cring_precategory
       (fun xi : RingPresentation k => cring_object (rpres_cring xi)).
```

  It belongs to section 29's row (c). Its morphisms are all ring
  homomorphisms, not those over `k`; at `k` the integers the two agree.
- Not found at `2c4ebfcd` (`git grep -w` in `theories/`):
  `RingPresentation`, any name beginning `rpres_`.

**Obstacles.**

- No `ExcludedMiddle`, no choice, no `Univalence`. `Funext` only in
  `rpres_hom_equiv`. Do not read `Print Assumptions` as evidence here:
  on `rpres_rec_unique` it lists `isequiv_apD10`, which takes `Funext`
  as an argument, although no `Funext` hypothesis is in the statement.
- Without `Univalence` the route cannot say that a polynomial zero in
  the presented ring lies in the ideal. Nothing in this row or in
  section 29's sketches needs that.
- `RingPresentation int_cring : Set` typechecks, so the category of
  presentations over the integers has a set of objects.
- Pitfall `instances-looping.md`: `ismodulehom_qr_rec _ _ _` against a
  recursor defined as `qr_rec` ran for minutes. Give the ideal:
  `isringhom_qr_rec rpres_ideal _ _` is immediate.
- `ideal_generated_rec` names its ideal instance `IsIdeal0`; pass
  `(IsIdeal0 := isideal_kernel (mpoly_eval k f b.1))`.
- Pitfall `instances-missing.md`: `srapply Quotient_ind_hprop` needs
  the target a set through `Hierarchy/Monoid`; with that import
  `rpres_hom_ext` goes through.
- Elements of a presented ring have no normal form. Identify presented
  rings by `rpres_rec` in both directions and `rpres_hom_ext`, never by
  representatives.

**Split.** One batch. Proposed file `Algebra/RingPresentation.v` for P1
to P5, with `rpres_free` and `rpres_trunc` in it or in a second file.
Kock p. 43; CCH pp. 6 and 31; Myers p. 31.

**Faults in the source.**

- Myers, Remark 4.1.6, p. 31, writes the presented algebra as
  `R[x₁, …, xₙ](f₁, …, f_m)`, without the quotient sign, and its
  equations as `f₁, …, fₙ` for `m` relations. Read in the TeX source.

**Checked against.** Kock, p. 43 (rendered pages); Cherubini, Coquand and
Hutzler, pp. 6, 31 (rendered pages); Myers, p. 31 (LaTeX source); Quince's
own documents. The Quince declarations named were found by `git grep` at
`2c4ebfcd`, and the statements typecheck there in scratch files outside the
repository; the hint says which have a proof that compiled and which are
`Admitted`.

## Finitely presented algebras

Landed 2026-11-19 as one batch, not the two sub-nodes the "Split"
below proposes: C1 in `Algebra/RingPresentationSum.v`, C2 in
`Algebra/RingPresentationBase.v`, C3 to C5 in
`Algebra/FinitelyPresented.v`. `rpres_sum_base_equiv` and
`isalgebra_ringhom`, `Admitted` in the scratch files, are proved; added
are `isfinitelypresented_equiv` and `isfinitelypresented_self`
(Mathlib's `equiv` and `self`) and `rpres_base_sol_equiv`.

**Statements.**

1. Kock, III.1, p. 131. `⊗_k` is the coproduct of `k`-algebras, and in
   the proof of Lemma 1.1,
   `hom_{k-Alg}(B′ ⊗_k B, B″) ≅ hom_{k-Alg}(B′, B″) × hom_{k-Alg}(B, B″)`.
   An algebra `B` is stable with respect to a class `𝓡` of algebras
   when `B′ ∈ 𝓡` implies `B′ ⊗_k B ∈ 𝓡` (pp. 130–131). Corollary 1.3, p. 133, is proved from the finitely
   presented `k`-algebras being closed under `⊗_k`.
   Proposition 1.4 and (1.5), p. 133: where the coproduct `B + B′`
   exists, `(F^{yB})(B′) = F(B + B′)`.
2. Kock, I.16, p. 62: for a `k`-algebra `R` and a Weil algebra
   `W = (kⁿ, μ)`, `R ⊗ W := (Rⁿ, μ_R)`, the same structure constants
   read in `R`. This is base change, and the Weil row states it.
3. CCH, Definition 1.3.2, p. 5: an `R`-algebra `A` is finitely
   presented when there merely are `n`, `m`, polynomials
   `f₁, …, f_m : R[X₁, …, Xₙ]` and an equivalence of `R`-algebras
   `A ≃ R[X₁, …, Xₙ]/(f₁, …, f_m)`. Lemma 3.2.1, p. 10:
   `Spec A × Spec B = Spec(A ⊗_R B)`, by the universal property of the
   tensor product.
4. Mathlib, `Mathlib/RingTheory/FinitePresentation.lean`.
   `Algebra.FinitePresentation` (line 44): a property of an algebra.
   `equiv` (line 77): it passes along an algebra isomorphism. `self`
   (line 195): `R` over `R` has it. `trans` (line 181): it composes.
   `Mathlib/RingTheory/FiniteStability.lean`, `baseChange` (line 56):
   it passes to `B ⊗[R] A` over `B`.

The forms to prove.

- C1 (sum). For presentations `ξ`, `η` over `k`, the presentation
  `rpres_sum ξ η` with the generators of both and the relations of
  both, renamed. Its ring receives homomorphisms `rpres_inl` and
  `rpres_inr` over `rpres_const`. A pair of solutions of `ξ` and `η`
  in `B` is a solution of the sum; the homomorphism it gives restricts
  to the two given ones; two homomorphisms out of the sum that agree
  after `rpres_inl` and `rpres_inr` agree. Under `Funext`:
  homomorphisms out of the sum over `f` are pairs of homomorphisms
  over `f`, and solutions of the sum are pairs of solutions. This is
  item 1's coproduct and item 3's Lemma 3.2.1.
- C2 (base change). For a ring homomorphism `φ : k → k'`, the
  presentation `rpres_base φ ξ` over `k'` with the relations mapped by
  `mpoly_map φ`. Its solutions along `f : k' → B` are the solutions of
  `ξ` along `f ∘ φ`. Its ring receives `rpres_base_map` from that of
  `ξ`, over `φ`, and is the pushout: a ring homomorphism `f` out of
  `k'` and one `g` out of `rpres_cring ξ` that agree on `k` give
  exactly one homomorphism out of the base change.
- C3. The sum is the base change of `η` along `rpres_const ξ`.
- C4. A ring `A` under `k` is finitely presented when it is merely
  isomorphic under `k` to a presented ring. Presented rings and their
  base changes are.
- C5 (bridge). A ring under `R` by `ι` is an `IsAlgebra R` for the
  action `r • x = ι r * x`, and a ring homomorphism under `R` is linear
  for these actions.

Departure from Kock, CCH and Mathlib: there is no tensor product of
algebras here. `rpres_sum` is the coproduct of two presented rings
only, which is all section 29 uses. Quince's tensor product of modules
is `Tensor/TensorProduct.v`, in a layer that `Algebra/` and
`Synthetic/` may not import, so section 29's `A ⊗ W` and
`A ⊗ presented_cring ξ` must be read as `rpres_sum`.

**Route.** Every equation between homomorphisms is `rpres_hom_ext` or
`rpres_sum_hom_ext` after computing both sides on constants and
generators with `rpres_rec_const` and `rpres_rec_gen`.

1. `rpres_sum` with `fin_app` for the relations and `mpoly_rename`
   along `fin_l` and `fin_r`. The two inclusions are `rpres_rec` at the
   solutions `rpres_gen ∘ fin_l` and `rpres_gen ∘ fin_r`; that these
   are solutions is `mpoly_eval_natural` and `rpres_rel_zero`.
2. `rpres_sum_sol` by `fin_split_ind`, `fin_app_l`, `fin_app_r`,
   `mpoly_eval_rename` and `mpoly_eval_ext`.
3. `rpres_base` and its solutions by `mpoly_eval_map`.
4. C3 by the two universal properties. Not proved in a scratch file.

**Lemmas in build order.** From a scratch file; proved there
unless marked.

```coq
Definition rpres_sum {k : CommutativeRing} (xi eta : RingPresentation k) : RingPresentation k
  := {| rpres_gens := rpres_gens xi + rpres_gens eta ;
        rpres_rels := rpres_rels xi + rpres_rels eta ;
        rpres_rel := fin_app (rpres_rels xi) (rpres_rels eta)
          (fun j => mpoly_rename k (fin_l (rpres_gens xi) (rpres_gens eta)) (rpres_rel xi j))
          (fun j => mpoly_rename k (fin_r (rpres_gens xi) (rpres_gens eta)) (rpres_rel eta j)) |}.

Section Sum.
  Context {k : CommutativeRing} (xi eta : RingPresentation k).

  Definition rpres_inl_sol
    : rpres_sol xi (B := rpres_cring (rpres_sum xi eta)) (rpres_const (rpres_sum xi eta)).
  Definition rpres_inr_sol
    : rpres_sol eta (B := rpres_cring (rpres_sum xi eta)) (rpres_const (rpres_sum xi eta)).

  Definition rpres_inl : rpres_cring xi -> rpres_cring (rpres_sum xi eta)
    := rpres_rec xi _ rpres_inl_sol.
  Definition rpres_inr : rpres_cring eta -> rpres_cring (rpres_sum xi eta)
    := rpres_rec eta _ rpres_inr_sol.
  Global Instance isringhom_rpres_inl : IsRingHom rpres_inl := _.
  Global Instance isringhom_rpres_inr : IsRingHom rpres_inr := _.

  Context {B : Type} `{IsCommutativeRing B} (f : k -> B) `{!IsRingHom f}.

  Definition rpres_sum_sol (b : rpres_sol xi f) (c : rpres_sol eta f)
    : rpres_sol (rpres_sum xi eta) f.

  Definition rpres_copair (b : rpres_sol xi f) (c : rpres_sol eta f)
    : rpres_cring (rpres_sum xi eta) -> B
    := rpres_rec (rpres_sum xi eta) f (rpres_sum_sol b c).

  Theorem rpres_copair_inl (b : rpres_sol xi f) (c : rpres_sol eta f) (x : rpres_cring xi)
    : rpres_copair b c (rpres_inl x) = rpres_rec xi f b x.
  Theorem rpres_copair_inr (b : rpres_sol xi f) (c : rpres_sol eta f) (y : rpres_cring eta)
    : rpres_copair b c (rpres_inr y) = rpres_rec eta f c y.

  Theorem rpres_sum_hom_ext (g g' : rpres_cring (rpres_sum xi eta) -> B)
    `{!IsRingHom g} `{!IsRingHom g'}
    (hl : forall x, g (rpres_inl x) = g' (rpres_inl x))
    (hr : forall y, g (rpres_inr y) = g' (rpres_inr y))
    (z : rpres_cring (rpres_sum xi eta)) : g z = g' z.
End Sum.

Theorem rpres_sum_hom_equiv `{Funext} {k : CommutativeRing} (xi eta : RingPresentation k)
  {B : Type} `{IsCommutativeRing B} (f : k -> B) `{!IsRingHom f}
  : {g : rpres_cring (rpres_sum xi eta) -> B
     & (IsRingHom g * (forall a, g (rpres_const (rpres_sum xi eta) a) = f a))%type}
    <~> {g : rpres_cring xi -> B & (IsRingHom g * (forall a, g (rpres_const xi a) = f a))%type}
        * {g : rpres_cring eta -> B & (IsRingHom g * (forall a, g (rpres_const eta a) = f a))%type}.

Definition rpres_sum_sol_equiv `{Funext} {k : CommutativeRing} (xi eta : RingPresentation k)
  {B : Type} `{IsCommutativeRing B} (f : k -> B) `{!IsRingHom f}
  : rpres_sol (rpres_sum xi eta) f <~> rpres_sol xi f * rpres_sol eta f.

Definition rpres_base {k k' : CommutativeRing} (phi : k -> k') `{!IsRingHom phi}
  (xi : RingPresentation k) : RingPresentation k'
  := {| rpres_gens := rpres_gens xi ;
        rpres_rels := rpres_rels xi ;
        rpres_rel := fun j => mpoly_map phi (rpres_gens xi) (rpres_rel xi j) |}.

Section Base.
  Context {k k' : CommutativeRing} (phi : k -> k') `{!IsRingHom phi} (xi : RingPresentation k).

  Definition rpres_base_sol {B : Type} `{IsCommutativeRing B} (f : k' -> B) `{!IsRingHom f}
    (b : rpres_sol xi (f o phi)) : rpres_sol (rpres_base phi xi) f
    := (b.1; fun j => mpoly_eval_map phi f b.1 (rpres_rel xi j) @ b.2 j).

  Definition rpres_base_sol_inv {B : Type} `{IsCommutativeRing B} (f : k' -> B) `{!IsRingHom f}
    (b : rpres_sol (rpres_base phi xi) f) : rpres_sol xi (f o phi)
    := (b.1; fun j => (mpoly_eval_map phi f b.1 (rpres_rel xi j))^ @ b.2 j).

  Definition rpres_base_map : rpres_cring xi -> rpres_cring (rpres_base phi xi)
    := rpres_rec xi (rpres_const (rpres_base phi xi) o phi)
         (rpres_base_sol_inv (rpres_const (rpres_base phi xi))
            (rpres_sol_of_hom (rpres_base phi xi) (rpres_const (rpres_base phi xi)) idmap
               (fun _ => idpath))).
  Global Instance isringhom_rpres_base_map : IsRingHom rpres_base_map := _.

  Theorem rpres_base_map_const (a : k)
    : rpres_base_map (rpres_const xi a) = rpres_const (rpres_base phi xi) (phi a).

  Context {B : Type} `{IsCommutativeRing B} (f : k' -> B) `{!IsRingHom f}
    (g : rpres_cring xi -> B) `{!IsRingHom g}
    (hg : forall a, g (rpres_const xi a) = f (phi a)).

  Definition rpres_base_rec : rpres_cring (rpres_base phi xi) -> B
    := rpres_rec (rpres_base phi xi) f
         (rpres_base_sol f (rpres_sol_of_hom xi (f o phi) g hg)).
  Global Instance isringhom_rpres_base_rec : IsRingHom rpres_base_rec := _.

  Theorem rpres_base_rec_const (a' : k')
    : rpres_base_rec (rpres_const (rpres_base phi xi) a') = f a'.
  Theorem rpres_base_rec_map (x : rpres_cring xi) : rpres_base_rec (rpres_base_map x) = g x.
  Theorem rpres_base_rec_unique (h : rpres_cring (rpres_base phi xi) -> B) `{!IsRingHom h}
    (hc : forall a', h (rpres_const (rpres_base phi xi) a') = f a')
    (hm : forall x, h (rpres_base_map x) = g x) (y : rpres_cring (rpres_base phi xi))
    : h y = rpres_base_rec y.
End Base.

(* Admitted in a scratch file. *)
Theorem rpres_sum_base_equiv {k : CommutativeRing} (xi eta : RingPresentation k)
  : {e : rpres_cring (rpres_sum xi eta) <~> rpres_cring (rpres_base (rpres_const xi) eta)
     & (IsRingHom e * (forall x, e (rpres_inl xi eta x) = rpres_const _ x)
        * (forall y, e (rpres_inr xi eta y) = rpres_base_map (rpres_const xi) eta y))%type}.

Definition IsFinitelyPresented (k : CommutativeRing) {A : Type} `{IsCommutativeRing A}
  (iota : k -> A) : Type
  := merely {xi : RingPresentation k & {e : rpres_cring xi <~> A
       & (IsRingHom e * (forall a, e (rpres_const xi a) = iota a))%type}}.

Lemma isfinitelypresented_rpres {k : CommutativeRing} (xi : RingPresentation k)
  : IsFinitelyPresented k (rpres_const xi).

Lemma isfinitelypresented_base {k k' : CommutativeRing} (phi : k -> k') `{!IsRingHom phi}
  (xi : RingPresentation k)
  : IsFinitelyPresented k' (rpres_const (rpres_base phi xi)).
```

From a scratch file. `isalgebra_ringhom` is `Admitted`;
`ismodulehom_ringhom_under` is proved.

```coq
Definition scalar_ringhom {R A : Type} `{Mult A} (iota : R -> A) : Scalar R A
  := fun r x => iota r * x.

Lemma isalgebra_ringhom {R A : Type} `{IsCommutativeRing R} `{IsCommutativeRing A}
  (iota : R -> A) `{!IsRingHom iota}
  : @IsAlgebra R A _ _ _ _ _ _ _ _ (scalar_ringhom iota).

Lemma ismodulehom_ringhom_under {R A B : Type} `{IsCommutativeRing A} `{IsCommutativeRing B}
  (iota : R -> A) (iota' : R -> B) (g : A -> B) `{!IsRingHom g}
  (h : forall r, g (iota r) = iota' r)
  : @IsModuleHom R A B _ (scalar_ringhom iota) _ (scalar_ringhom iota') g.
```

Not typechecked, mathematical only, and not needed by section 29:
finite presentation passes along an isomorphism under `k`; it composes
(Mathlib's `trans`), which needs lifts of finitely many coefficients
along a surjection, so finite choice; the sum of two finitely
presented rings, which needs a coproduct of arbitrary commutative
rings under `k` that Quince does not have.

**Already in Quince.**

- `Hierarchy/FinBlocks.v`: `fin_app`, `fin_l`, `fin_r`, `fin_app_l`,
  `fin_app_r`, `fin_split_ind`, for `Fin (a + b)`.
- `Algebra/AlgebraOver.v`: `IsAlgebra R A` over a `Scalar R A`
  operation, and `algebra_map`. `Algebra/Module.v`: `Scalar`.
  `Algebra/ModuleHom.v`: `IsModuleHom`. `Algebra/QuotientAlgebra.v`:
  `isalgebra_qa`, the algebra structure on a quotient of an algebra,
  an alternative to C5 for presented rings.
- Not found at `2c4ebfcd` (`git grep -w` in `theories/`):
  `IsFinitelyPresented`. No coproduct, pushout or tensor product of
  commutative rings exists in `theories/Algebra/`; `Algebra/ProductRing.v`
  is the product.

**Obstacles.**

- No `ExcludedMiddle`, no choice, no `Univalence`. `Funext` only in
  `rpres_sum_hom_equiv` and `rpres_sum_sol_equiv`.
- `scalar_ringhom` must stay a definition, not an instance: a ring
  under `k` can carry several actions, and `isalgebra_self` already
  gives `R` its own.
- In `rpres_base_rec_unique` the term
  `rpres_rec_gen (rpres_base phi xi) f _ i` with `_` for the solution
  did not elaborate when read right to left; give the solution.
- `isringhom_rpres_inl := _` and the like resolve through
  `isringhom_rpres_rec`; if a batch restates `rpres_rec` with other
  implicit arguments, give them.
- `IsFinitelyPresented` quantifies over nothing large: a presentation
  over `k` lives in `k`'s universe.

**Split.** Two sub-nodes. (1) Sums: C1; Kock p. 131, CCH p. 10. (2)
Base change and the property: C2 to C5; Kock p. 62, CCH p. 5, Mathlib
`FinitePresentation.lean` lines 44 to 195. Proposed files
`Algebra/RingPresentationSum.v`, `Algebra/RingPresentationBase.v`,
`Algebra/FinitelyPresented.v`.

**Faults in the source.** None found in the passages read.

**Checked against.** Kock, pp. 62, 130–131, 133 (rendered pages); Cherubini,
Coquand and Hutzler, pp. 5, 10 (page text); Mathlib (lines of the files
named above). The Quince declarations named were found by `git grep` at
`2c4ebfcd`, and the statements typecheck there in scratch files outside the
repository; the hint says which have a proof that compiled and which are
`Admitted`.

## Weil algebras

Ready after "Presented commutative rings" for the algebra, its
homomorphisms, its presentation and the instances; the two stability
statements need "Finitely presented algebras". The statements
typecheck with proofs `Admitted`, except the two marked "proved" or
"by `idpath`".

**Statements.**

1. Kock, I.16, p. 61. For a commutative ring `k`, a Weil algebra
   structure on `kⁿ` is a `k`-bilinear `μ : kⁿ × kⁿ → kⁿ` making `kⁿ`
   a commutative `k`-algebra with unit `(1, 0, …, 0)`, such that the
   set `I` of elements with first coordinate zero is an ideal and
   `Iⁿ = 0`: the product of any `n` elements of `I` is zero. A Weil
   algebra over `k` is a `k`-algebra `(kⁿ, μ)` of this form. Its
   augmentation `π : W → k` is the first coordinate, with kernel `I`.
   The basic examples are `k` and `k[ε] = k × k`. The structure
   constants are given by `μ(e_j, e_k) = Σ_{i=1}^{n} γ_ijk e_i`.
2. Kock, p. 62. (16.1): `μ` in coordinates. For a commutative
   `k`-algebra `R`, the same constants give `R ⊗ W := (Rⁿ, μ_R)`, with
   augmentation ideal `R ⊗ I`; (16.2): the `n`-fold product is zero on
   `(R ⊗ I)ⁿ`. Each Weil algebra is a finitely presented `k`-algebra,
   with `n` generators. Objects `Spec_R(W)` are called infinitesimal;
   each has a base point, from the augmentation. (16.3):
   `hom_{R-Alg}(R ⊗ W, C) ≅ Spec_C(W)`.
3. Kock, p. 63. The left side of (16.3) is the `(c₁, …, cₙ) ∈ Cⁿ` with
   `c_j c_k = Σ γ_ijk c_i` for all `j, k`; `W` is presented by
   `k[X₁, …, Xₙ] → W`, `X_i ↦ e_i`, with kernel generated by the
   `X_j X_k − Σ_i γ_ijk X_i`. Both omit the unit; see Faults. (16.4):
   the map `α̌ : (R ⊗ W) × Spec_R(W) → R` is evaluation.
4. Kock, p. 64. Axiom 1^W_k: for every Weil algebra `W` over `k`, the
   `R`-algebra homomorphism `α : R ⊗ W → R^{Spec_R(W)}` is an
   isomorphism. Theorem 16.1: Axiom 2_k implies it. It gives Axiom 1 at
   `W = k[ε]` and Axiom 1′ at `W = k[X]/(X^{k+1})`. (16.5) gives
   `α̌` as `((t₁, …, tₙ), d) ↦ Σ_j t_j φ_j(d)` for polynomials `φ_j`
   that represent the basis.
5. Myers, Definition 4.1.1, p. 31: a Weil algebra over `R` is an
   augmented finitely presented `R`-algebra `π : W → R` whose
   augmentation ideal `ker π` is finitely generated and nilpotent.
   Lemma 4.1.3, p. 31: an augmented finitely presented algebra is
   merely equivalent to one of the form `R[x₁, …, xₙ]/(f₁, …, f_m)`
   with augmentation `x_i ↦ 0`. Remark 4.1.4: the canonical example is
   `R[x]/(x²)` with `x ↦ 0`. Definition 4.2.1, p. 33: an infinitesimal
   variety is a pointed type merely equivalent to the spectrum of a
   Weil algebra, pointed by the augmentation.

The forms to prove. `γ : Fin r → Fin r → Fin r → A` are constants in a
commutative ring `A`, read as `e_j e_l = Σ_i γ i j l · e_i` on `Aʳ`.

- W1 (structure). `IsWeilStructure γ`: `γ i j l = γ i l j`; the
  associativity equation
  `Σ_m γ m j l · γ i m p = Σ_m γ m l p · γ i j m`; and every product of
  `r + 1` basis vectors is zero. Then every product of `r + 1`
  elements of `Aʳ` is zero.
- W2 (algebra). `weil_carrier γ` is `A × Aʳ` with
  `(a, x)(b, y) = (ab, a·y + b·x + x·y)` and unit `(1, 0)`. Under
  `Funext` it is a commutative ring. `weil_iota a = (a, 0)` and
  `weil_aug (a, x) = a` are ring homomorphisms; `weil_gen i = (0, e_i)`;
  `weil_gen j * weil_gen l = (0, γ · j l)`; every element is
  `ι a + Σ_i ι (x i) · e_i`.
- W3 (homomorphisms). For a ring `C` under `A` by `g`, a point is
  `c : Fin r → C` with `c j · c l = Σ_i g (γ i j l) · c i`. A point
  gives the ring homomorphism `(a, x) ↦ g a + Σ_i g (x i) · c i` over
  `g`, with `weil_gen i ↦ c i`, and it is the only one. Any `r + 1`
  coordinates of a point multiply to zero. This is (16.3), corrected.
- W4 (base change). A ring homomorphism `f : A → B` takes a Weil
  structure `γ` to the Weil structure `f ∘ γ`, and
  `(a, x) ↦ (f a, f ∘ x)` is a ring homomorphism between the two
  algebras. This is Kock's `R ⊗ W := (Rⁿ, μ_R)`.
- W5 (presentation). Over a bundled `k`, `weil_pres γ` has `r`
  generators and the `r · r` relations `X_j X_l − Σ_i γ i j l · X_i`.
  Its solutions are the points; its ring is isomorphic to
  `weil_carrier γ` over `k`, generators to `weil_gen`.
- W6 (Weil presentations). `IsWeilPresentation ξ`: every relation of
  `ξ` vanishes at the origin, and there merely is `N` with every
  product of `N` generators zero in `rpres_cring ξ`. Then
  `rpres_aug ξ`, the homomorphism sending the generators to `0`, is an
  augmentation. `weil_pres γ` is one.
- W7 (instances). The zero constants are a Weil structure for every
  `r`: `r = 0` is `A`, `r = 1` the dual numbers, and `r = n` the
  algebra whose points are the `c` with `c j · c l = 0`, section 29's
  `D(n)`. The constants `γ i j l = 1` when `i = j + l + 1`, else `0`,
  on `Fin m` are a Weil structure: `e_i` is `X^(i+1)` in
  `A[X]/(X^(m+1))`, and that presented ring is isomorphic to the
  algebra.
- W8 (stability). The base change of `weil_pres γ` along `φ` presents
  the algebra of `φ ∘ γ`; the sum of a presentation `ξ` with
  `weil_pres γ` presents the algebra of `rpres_const ξ ∘ γ` over
  `rpres_cring ξ`. This is Kock's stability of Weil algebras,
  `A ⊗ W ≅ (Aⁿ, μ_A)`.

Departure from Kock, worked out here. Kock's `n` is `r + 1`. His unit
`e₁` and his ideal `I` fix every constant with an index `1`:
`γ_i1k` and `γ_ij1` are Kronecker deltas, and `γ_1jk = 0` for
`j, k ≥ 2`. What is left is `γ` on the indices `2, …, n`, a
commutative, associative, nilpotent product on `I = k^(n−1)`, and `W`
is `k × I` with the product of W2. The two forms carry the same data.
In this form the unit needs no generator and no equation, which
removes the fault below; `Iⁿ = 0` is W1's third field word for word;
and `k[ε] = k × k` is the case `r = 1`, `γ = 0`.

Departure from Myers. W6 states his definition on a presentation in
the standard form of Lemma 4.1.3, as data, not on an abstract
augmented algebra. With the relations vanishing at the origin the
augmentation ideal is generated by the generators, so it is finitely
generated without a hypothesis, and it is nilpotent exactly when some
`N`-fold products of generators all vanish.

The two definitions differ over a ring that is not a field; worked out
here, not in a source. Kock's algebras are free of finite rank as
modules. `Z[x]/(x², 2x)` satisfies Myers's definition and is not free,
since `2x = 0`. And Kock's bound is part of his definition: over
`Z/4`, `r = 1` and `e·e = 2e` give `e·e·e = 0` but `e·e ≠ 0`, a
nilpotent product that is not a Weil structure. Section 29's row (c)
follows Kock and wants W1 to W5 and W8; rows (b) and (e) follow Myers
and want W6.

**Route.**

1. W1 and W2. The ring laws of `weil_carrier γ` are those of `A` in
   the first coordinate and, in the second, bilinearity of the product
   with `weil_comm` and `weil_assoc`. Associativity of the product on
   all of `Aʳ` follows from the equation on constants by expanding the
   double sums. Nilpotency is not used for the ring laws.
2. W3. That `weil_rec c` is multiplicative is the point equation
   applied under a double sum. Uniqueness is `weil_decompose`. The
   nilpotency of a point's coordinates is the image of W1's under
   `weil_rec c`.
3. W5. `weil_pres_sol_iff` is `mpoly_eval` computed on the relator.
   The isomorphism is by the two universal properties: `rpres_rec` at
   the point `weil_gen` one way, `weil_rec` at the point `rpres_gen`
   the other, and `rpres_hom_ext` and `weil_rec_unique` for the round
   trips. No normal form of the presented ring is needed.
4. W7's truncated polynomials the same way: `rpres_rec` at
   `weil_gen fin_zero`, whose `(m + 2)`nd power is zero, and
   `weil_rec` at the point `i ↦ X^(i+1)`. Division with remainder is
   not needed.
5. W8 from W5, C1 and C2: both sides have the same homomorphisms out.

**Lemmas in build order.** From a scratch file. `Admitted` there
unless marked.

```coq
Section Structure.
  Context {A : Type} `{IsCommutativeRing A} {r : nat}.

  Definition weil_nu (gam : Fin r -> Fin r -> Fin r -> A) (x y : Fin r -> A) : Fin r -> A
    := fun i => sum_fin r (fun j => sum_fin r (fun l => gam i j l * (x j * y l))).

  (* The product of x 0, ..., x m: m + 1 factors. *)
  Fixpoint weil_nu_prod (gam : Fin r -> Fin r -> Fin r -> A) (x : nat -> Fin r -> A) (m : nat)
    : Fin r -> A
    := match m with
       | O => x O
       | S m => weil_nu gam (weil_nu_prod gam x m) (x (S m))
       end.

  Class IsWeilStructure (gam : Fin r -> Fin r -> Fin r -> A) := {
    weil_comm : forall i j l : Fin r, gam i j l = gam i l j ;
    weil_assoc : forall i j l p : Fin r,
      sum_fin r (fun m => gam m j l * gam i m p) = sum_fin r (fun m => gam m l p * gam i j m) ;
    weil_nilpotent : forall (w : nat -> Fin r) (i : Fin r),
      weil_nu_prod gam (fun m => fbasis r (w m)) r i = 0 }.

  Lemma weil_nu_prod_zero (gam : Fin r -> Fin r -> Fin r -> A) `{!IsWeilStructure gam}
    (x : nat -> Fin r -> A) (i : Fin r) : weil_nu_prod gam x r i = 0.
End Structure.

Record weil_carrier {A : Type} {r : nat} (gam : Fin r -> Fin r -> Fin r -> A) := {
  weil_re : A ;
  weil_nil : Fin r -> A }.

Arguments Build_weil_carrier {A r} gam _ _.
Arguments weil_re {A r gam} _.
Arguments weil_nil {A r gam} _ _.

Section Algebra.
  Context {A : Type} `{IsCommutativeRing A} {r : nat} (gam : Fin r -> Fin r -> Fin r -> A).

  Local Notation W := (weil_carrier gam).

  Global Instance plus_weil : Plus W
    := fun u v => Build_weil_carrier gam (weil_re u + weil_re v)
                    (fun i => weil_nil u i + weil_nil v i).
  Global Instance zero_weil : Zero W := Build_weil_carrier gam 0 (fun _ => 0).
  Global Instance neg_weil : Neg W
    := fun u => Build_weil_carrier gam (- weil_re u) (fun i => - weil_nil u i).
  Global Instance one_weil : One W := Build_weil_carrier gam 1 (fun _ => 0).
  Global Instance mult_weil : Mult W
    := fun u v => Build_weil_carrier gam (weil_re u * weil_re v)
         (fun i => weil_re u * weil_nil v i + weil_re v * weil_nil u i
                   + weil_nu gam (weil_nil u) (weil_nil v) i).

  Lemma path_weil `{Funext} (u v : W) (p : weil_re u = weil_re v)
    (q : forall i, weil_nil u i = weil_nil v i) : u = v.

  Global Instance iscommutativering_weil `{Funext} `{!IsWeilStructure gam}
    : IsCommutativeRing W.

  Definition weil_iota (a : A) : W := Build_weil_carrier gam a (fun _ => 0).
  Definition weil_gen (i : Fin r) : W := Build_weil_carrier gam 0 (fbasis r i).
  Definition weil_aug (u : W) : A := weil_re u.

  (* Proved: every law holds by idpath. *)
  Global Instance isringhom_weil_aug : IsRingHom weil_aug
    := Build_IsRingHom _ _ _ _ _ _ _ _ weil_aug (fun _ _ => idpath) (fun _ _ => idpath) idpath.

  Lemma isringhom_weil_iota `{Funext} : IsRingHom weil_iota.

  Lemma weil_gen_mult `{Funext} (j l : Fin r)
    : weil_gen j * weil_gen l = Build_weil_carrier gam 0 (fun i => gam i j l).

  Lemma weil_decompose `{Funext} (u : W)
    : u = weil_iota (weil_re u) + sum_fin r (fun i => weil_iota (weil_nil u i) * weil_gen i).

  Context {C : Type} `{IsCommutativeRing C} (g : A -> C) `{!IsRingHom g}.

  Definition weil_spec : Type
    := {c : Fin r -> C & forall j l : Fin r,
          c j * c l = sum_fin r (fun i => g (gam i j l) * c i)}.

  Definition weil_rec (c : weil_spec) (u : W) : C
    := g (weil_re u) + sum_fin r (fun i => g (weil_nil u i) * c.1 i).

  Lemma isringhom_weil_rec (c : weil_spec) : IsRingHom (weil_rec c).
  Theorem weil_rec_iota (c : weil_spec) (a : A) : weil_rec c (weil_iota a) = g a.
  Theorem weil_rec_gen (c : weil_spec) (i : Fin r) : weil_rec c (weil_gen i) = c.1 i.

  Theorem weil_rec_unique `{Funext} `{!IsWeilStructure gam} (c : weil_spec) (h : W -> C)
    `{!IsRingHom h} (hi : forall a, h (weil_iota a) = g a) (hg : forall i, h (weil_gen i) = c.1 i)
    (u : W) : h u = weil_rec c u.

  Theorem weil_spec_nilpotent `{!IsWeilStructure gam} (c : weil_spec) (w : nat -> Fin r)
    : prod_range (fun m => c.1 (w m)) (S r) = 0.
End Algebra.

Section Base.
  Context {A B : Type} `{IsCommutativeRing A} `{IsCommutativeRing B} (f : A -> B)
    `{!IsRingHom f} {r : nat} (gam : Fin r -> Fin r -> Fin r -> A).

  Global Instance isweilstructure_map `{!IsWeilStructure gam}
    : IsWeilStructure (fun i j l => f (gam i j l)).

  Definition weil_map (u : weil_carrier gam) : weil_carrier (fun i j l => f (gam i j l))
    := Build_weil_carrier _ (f (weil_re u)) (fun i => f (weil_nil u i)).

  Lemma isringhom_weil_map : IsRingHom weil_map.
End Base.

Section Presentation.
  Context {k : CommutativeRing} {r : nat} (gam : Fin r -> Fin r -> Fin r -> k).

  Definition weil_relator (j l : Fin r) : mpoly k r
    := mpoly_var k r j * mpoly_var k r l
       - sum_fin r (fun i => mpoly_const k r (gam i j l) * mpoly_var k r i).

  Definition weil_pres : RingPresentation k
    := {| rpres_gens := r ;
          rpres_rels := r * r ;
          rpres_rel := fun p => weil_relator (fst ((equiv_fin_mul r r)^-1 p))
                                  (snd ((equiv_fin_mul r r)^-1 p)) |}.

  Lemma weil_pres_sol_iff {C : Type} `{IsCommutativeRing C} (g : k -> C) `{!IsRingHom g}
    (c : Fin r -> C)
    : (forall p, mpoly_eval k g c (rpres_rel weil_pres p) = 0)
      <-> (forall j l : Fin r, c j * c l = sum_fin r (fun i => g (gam i j l) * c i)).

  Theorem weil_pres_equiv `{Funext} `{!IsWeilStructure gam}
    : {e : rpres_cring weil_pres <~> weil_carrier gam
       & (IsRingHom e * (forall a, e (rpres_const weil_pres a) = weil_iota gam a)
          * (forall i, e (rpres_gen weil_pres i) = weil_gen gam i))%type}.
End Presentation.

Class IsWeilPresentation {k : CommutativeRing} (xi : RingPresentation k) := {
  weilpres_origin : forall j, mpoly_eval k idmap (fun _ => 0) (rpres_rel xi j) = 0 ;
  weilpres_nilpotent : merely {N : nat & forall w : nat -> Fin (rpres_gens xi),
      prod_range (fun m => rpres_gen xi (w m)) N = 0} }.

Definition rpres_aug {k : CommutativeRing} (xi : RingPresentation k) `{!IsWeilPresentation xi}
  : rpres_cring xi -> k
  := rpres_rec xi idmap ((fun _ => 0); weilpres_origin).

Global Instance isweilpresentation_weil_pres `{Funext} {k : CommutativeRing} {r : nat}
  (gam : Fin r -> Fin r -> Fin r -> k) `{!IsWeilStructure gam}
  : IsWeilPresentation (weil_pres gam).

Definition weil_zero_consts (A : Type) `{Zero A} (r : nat) : Fin r -> Fin r -> Fin r -> A
  := fun _ _ _ => 0.

Global Instance isweilstructure_zero {A : Type} `{IsCommutativeRing A} (r : nat)
  : IsWeilStructure (weil_zero_consts A r).

Lemma weil_zero_spec_iff {A C : Type} `{IsCommutativeRing A} `{IsCommutativeRing C}
  (g : A -> C) `{!IsRingHom g} (r : nat) (c : Fin r -> C)
  : (forall j l : Fin r, c j * c l = sum_fin r (fun i => g (weil_zero_consts A r i j l) * c i))
    <-> (forall j l : Fin r, c j * c l = 0).

Definition weil_trunc_consts (A : Type) `{Zero A, One A} (m : nat) : Fin m -> Fin m -> Fin m -> A
  := fun i j l => match dec_paths (fin_to_nat i) (fin_to_nat j + fin_to_nat l + 1)%nat with
                  | inl _ => 1
                  | inr _ => 0
                  end.

Global Instance isweilstructure_trunc {A : Type} `{IsCommutativeRing A} (m : nat)
  : IsWeilStructure (weil_trunc_consts A m).

Theorem rpres_trunc_equiv `{Funext} (k : CommutativeRing) (m : nat)
  : {e : rpres_cring (rpres_trunc k (S m)) <~> weil_carrier (weil_trunc_consts k (S m))
     & (IsRingHom e * (forall a, e (rpres_const _ a) = weil_iota _ a)
        * (e (rpres_gen (rpres_trunc k (S m)) (inr tt)) = weil_gen _ fin_zero))%type}.
```

`rpres_trunc` is in the row "Presented commutative rings" above.
`rpres_trunc_equiv` is stated at `S m` so that the algebra has a first
basis vector: it says `k[X]/(X^(m+2))` is the algebra on
`weil_trunc_consts k (S m)`, with `X` at `e₀`.

From a scratch file, for W8 and for what section 29 reads off.
The two theorems are `Admitted`; `weil_eval_at` holds by `idpath`.

```coq
Theorem weil_base_equiv `{Funext} {k k' : CommutativeRing} (phi : k -> k') `{!IsRingHom phi}
  {r : nat} (gam : Fin r -> Fin r -> Fin r -> k) `{!IsWeilStructure gam}
  : {e : rpres_cring (rpres_base phi (weil_pres gam))
         <~> weil_carrier (fun i j l => phi (gam i j l))
     & (IsRingHom e * (forall a, e (rpres_const _ a) = weil_iota _ a)
        * (forall i, e (rpres_gen (rpres_base phi (weil_pres gam)) i) = weil_gen _ i))%type}.

Theorem weil_sum_equiv `{Funext} {k : CommutativeRing} (xi : RingPresentation k)
  {r : nat} (gam : Fin r -> Fin r -> Fin r -> k) `{!IsWeilStructure gam}
  : {e : rpres_cring (rpres_sum xi (weil_pres gam))
         <~> weil_carrier (fun i j l => rpres_const xi (gam i j l))
     & (IsRingHom e * (forall x, e (rpres_inl xi (weil_pres gam) x) = weil_iota _ x)
        * (forall i, e (rpres_inr xi (weil_pres gam) (rpres_gen (weil_pres gam) i))
                     = weil_gen _ i))%type}.

Definition weil_eval {A : Type} `{IsCommutativeRing A} {r : nat}
  (gam : Fin r -> Fin r -> Fin r -> A) (u : weil_carrier gam)
  : weil_spec gam (C := A) idmap -> A
  := fun c => weil_rec gam idmap c u.

Example weil_eval_at {A : Type} `{IsCommutativeRing A} {r : nat}
  (gam : Fin r -> Fin r -> Fin r -> A) (u : weil_carrier gam) (c : weil_spec gam (C := A) idmap)
  : weil_eval gam u c = weil_re u + sum_fin r (fun i => weil_nil u i * c.1 i)
  := idpath.
```

`weil_eval` is Kock's `α̌` of (16.4) and (16.5) with the basis `1` and
the `X_i`; Axiom 1^W for `γ` says it is an equivalence. It belongs to
section 29.

Not typechecked: `dualnum_weil_equiv`, a ring isomorphism between
section 29's `dualnum A` and `weil_carrier (weil_zero_consts A 1)`
taking `dualnum_eps` to `weil_gen (inr tt)`. `dualnum` does not exist
at `2c4ebfcd`; section 29's sub-node (a1) proposes it in
`Algebra/DualNumbers.v`. Whichever of the two lands second states the
isomorphism.

Tested (a script in exact integer arithmetic, kept outside the repository; all passed):

- T1. `weil_trunc_consts` for `m = 0, …, 4`: commutativity, the
  associativity equation, every product of `m + 1` basis vectors
  zero, the product `e₀ᵐ` of `m` factors not zero for `m ≥ 1`, and W2's
  product equal to multiplication in `Z[X]/(X^(m+1))` on 50 random
  pairs for each `m`.
- T2. On 4000 random symmetric constants modulo 3 with `r = 2`, of
  which 579 were associative: W1's associativity equation holds
  exactly when the product is associative on basis vectors.
- T3 and T4. For `m = 1, …, 4` and the points `c_i = (tX)^(i+1)` in
  `Z[X]/(X^(m+1))`, `t ∈ {0, 1, 2, −3}`: the point equation, `weil_rec`
  multiplicative on 30 random pairs, and every product of `m + 1`
  coordinates zero.
- T5. `k[X, Y]/(X², Y²)` with basis `X, Y, XY`, `r = 3`: a Weil
  structure.

**Already in Quince.**

- `Algebra/FreeModule.v`: `fvec` (`Fin n → R`), `kronecker`, `fbasis`.
  `Algebra/FreeModuleRec.v`: `fvec_rec`, and `fvec_rec_unique` under
  `Funext`, the shape `weil_rec_unique` follows.
- `Combinatorics/ListSum.v`: `sum_fin`, `sum_fin_ext`, `sum_fin_hom`.
  `Combinatorics/FinArith.v`: `equiv_fin_mul`, which indexes the
  `r · r` relations.
- `Hierarchy/RangeSum.v`: `prod_range`. `Hierarchy/Power.v`: `npow`.
  `Hierarchy/Fin.v`: `fin_to_nat`, `fin_zero`.
- `Algebra/PolyDivision.v`: `division`, by a monic polynomial, under
  `Funext`. Section 29's sketch for `R[X]/(X^(k+1))` uses it; route
  step 4 does not.
- Not found at `2c4ebfcd` (`git grep -w -i` in `theories/`): `weil`,
  `IsWeilStructure`, `IsWeilPresentation`. `IsNilpotent` is taken, for
  groups (`Algebra/Nilpotent.v`).

**Obstacles.**

- No `ExcludedMiddle`, no choice, no `Univalence`. `Funext` is needed
  for every path in `weil_carrier γ`, whose second component is a
  function, so for its ring laws and all that uses them; `weil_rec`,
  its homomorphism proof and `weil_rec_gen` need none.
- `weil_carrier` is its own record with `γ` as a parameter, so that
  instance search finds the product from the type. On `A * (Fin r → A)`
  it would collide with the product ring's instances; section 29's
  hint says the same of `dualnum`. Pitfall `instances-looping.md`
  (a record of equations at `prod A B`'s ring structure): prove the
  laws by `constructor`, then `path_weil`, then one equation per
  component.
- `IsWeilStructure` is a class of equations in a set, so a
  proposition under `Funext`; the instances for `f ∘ γ`, zero and the
  truncated constants are then safe as instances.
- The nilpotency field is on basis vectors, so that a ring
  homomorphism preserves it term by term (`isweilstructure_map`);
  `weil_nu_prod_zero` extends it by multilinearity.
- `weil_trunc_consts` compares `fin_to_nat` values with `dec_paths` on
  `nat`. A proof about it inducts on `m` or goes through the
  isomorphism with the presented ring; expect the direct check of
  associativity to be the longest proof of the row.
- `weil_pres` indexes relations through `(equiv_fin_mul r r)^-1`, so
  `weil_pres_sol_iff` needs both round trips of that equivalence.
- Section 29's row (a) states its axiom on an unbundled ring `R`;
  `weil_pres` and `IsWeilPresentation` take a bundled
  `k : CommutativeRing`. Use `Build_CommutativeRing R _ _ _ _ _ _`.

**Split.** Three sub-nodes. (1) W1 to W4 and W7's zero constants:
landed 2026-11-19 as map row (a), in three files rather than one:
`Algebra/WeilStructure.v` (W1, `isweilstructure_map`, the zero
constants), `WeilAlgebra.v` (W2, `weil_map`) and `WeilAlgebraRec.v`
(W3, `weil_zero_spec_iff`); Kock pp. 61–63. Departures from the
statements above: `isringhom_weil_map` takes `Funext`; `weil_spec_nilpotent`
needs neither `Funext` nor `weil_nu_prod_zero`, through
`weil_spec_prod`, which writes `m + 1` coordinates of a point as the image
of a product of basis vectors; `weil_nu_prod_zero` is proved by
linearity in one factor at a time (`weil_nu_prod_slot`). (2) was split
on 2026-11-19: W5 and W6 landed as row (b1) in
`Algebra/WeilPresentation.v`, with `weil_relator_eval` and the
conversions `weil_spec_of_sol`, `weil_sol_of_spec`; the isomorphism's maps
are `weil_pres_to` and `weil_pres_from`, and `isweilpresentation_weil_pres`
needs no `Funext`, its nilpotency being `weil_spec_nilpotent` at the
presented ring's generators. W7's truncated constants landed
2026-11-19 as row (b2) in `Algebra/WeilTruncated.v`, Kock p. 64. Departures:
`weil_trunc_consts` is `nat_delta i (S (j + l))`, a Kronecker delta on
`nat`, so the shifts `S a + p = S (a + p)` hold by conversion; every
computation is `sum_fin_delta` (a sum against a delta picks out one
value), and associativity needed no induction on `m`. The point in the
presented ring is `rpres_trunc_spec`, `X^(i+1)`. W8 landed 2026-11-19
as row (c) in `Algebra/WeilStability.v`, with the statements above; the
points are carried by `weil_spec_map` (a ring homomorphism takes a
point to a point) and `weil_spec_ext`, and the sum's maps are
`rpres_copair` one way and `weil_rec` over `rpres_inl` the other. (2) W5, W6 and the
truncated polynomials: proposed `Algebra/WeilPresentation.v`; Kock
p. 63, Myers p. 31. (3) W8, after "Finitely presented algebras": Kock
p. 62 and III.1, p. 131.

**Faults in the source.**

- Kock, I.16, p. 63. The set given for `hom_{R-Alg}(R ⊗ W, C)`, the
  `(c₁, …, cₙ)` with `c_j c_k = Σ γ_ijk c_i`, and the presentation of
  `W` by the generators `X_j X_k − Σ_i γ_ijk X_i` both omit the unit:
  an algebra homomorphism has `c₁ = 1`, and `X₁ − 1` is in the kernel
  of `X_i ↦ e_i` but not in the stated ideal, whose generators all
  vanish at `X = 0`. For `n = 1`, `W = k`, the stated presentation is
  `k[X]/(X² − X)`, and the stated set is the idempotents of `C`.
  Section 29's hint for row (c) records this fault at `2c4ebfcd` and
  corrects it by adding `c₁ = 1` and `X₁ − 1`. W3 and W5 correct it
  by leaving out the index `1`, which is equivalent. Read on the
  rendered p. 63.
- Myers, Lemma 4.1.3, p. 31: the proof writes the two quotients as
  `(f₁, …, fₙ)` and `(g₁, …, gₙ)` where the statement has `m`
  relations. Read in the TeX source.

**Checked against.** Kock, pp. 61–64, 131 (rendered pages); Myers, pp. 31,
33 (LaTeX source); Quince's own documents. Not read: the hint's own
examples. The Quince declarations named were found by `git grep` at
`2c4ebfcd`, and the statements typecheck there in scratch files outside the
repository; the hint says which have a proof that compiled and which are
`Admitted`.
