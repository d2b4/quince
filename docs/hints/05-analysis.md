# Hints: 5. Analysis

Hints for three absent original nodes of section 5 of the concept map,
[05-analysis.md](../concept-map/05-analysis.md): the rows "Power series
(c)", "(d)" and "(e)", on power series in several variables.
[README.md](README.md) says what a hint holds. The rows are the
prerequisites of section 28's Cauchy–Kowalevski row, whose hint is in
[28-pde.md](28-pde.md). **Nothing below was typechecked.** No built tree
was available when these hints were written (2026-11-16), so every lemma
is a mathematical statement with a proposed name, not a Rocq statement;
the first batch on a node turns its lemmas into Rocq and fixes whatever
does not typecheck. The Quince declarations named were read at `e7e53031`
and found again by `git grep` at `1fdfd005`. Declarations marked
"proposed" do not exist yet. Steps marked "written here" or "worked out
here" are in no work read.

Works read for these hints, each cited by printed page:

- Gantumur, "MATH 580 Lecture Notes 2: The Cauchy-Kovalevskaya theorem",
  17 pages, dated October 3, 2011 in the footnote of p. 1, cited as
  "Gantumur". Pages 1–11 were read; sections 5–6 (pp. 12–17) were not.
- Lebl, *Tasty Bits of Several Complex Variables*, version 4.4 (May 31,
  2026), cited as "Lebl". Read: pp. 1, 2, 13, 18–22, 25, 104, 105. Its
  p. 2 licenses it under CC BY-NC-SA 4.0 or CC BY-SA 4.0, at the reader's
  choice.

Both works state their results over `C`. The rows are over `R`, and each
statement below says where its form departs from the source's.

Three choices shape all three hints.

**Section.** The rows belong in section 5 (`theories/Analysis/`),
directly after the row "Power series (b): continuity and termwise
differentiation inside the radius of convergence" (line 26 of
`05-analysis.md` at `1fdfd005`) and before "The exponential as a power
series".

- The one-variable rows they extend, "Power series (a)" and "(b)", are
  there, and the proofs below reduce every infinite sum to those rows'
  theorems (`cauchy_product`, `abel_lemma`, `derivable_pt_lim_cvu`).
- `Analysis/` is below every layer that will use them:
  `docs/standards/imports-and-layers.md` lets `Differential/`,
  `Complex/`, `PDE/` and `AnalyticCombinatorics/` import `Analysis/`.
- Section 25 (`Complex/`) starts at holomorphic functions and is about
  `C`; `Analysis/` and `Differential/` may not import `Complex/`, so a
  row there could not serve the ordinary differential equations of
  section 23.
- Section 23 (`Differential/`) is calculus in normed spaces. Its
  Picard–Lindelöf rows are where Cauchy's theorem for analytic
  ordinary differential equations lands (a sub-node of the
  Cauchy–Kowalevski row), not where series are defined.
- Points of `R`ⁿ are section 5's already: `fvec` and `rpartial` come
  from the rows "Calculus on `R`ⁿ (a)" and "(b)".

**Scalars.** Real coefficients, with the complex case left as a later
"rest of" row.

- Real. The Cauchy–Kowalevski row is about real analytic data
  (Warnick's Theorem 1 says "real analytic"). Quince's real series
  files are the developed ones: `Analysis/Series`, `AbsoluteSeries`,
  `CauchyProduct`, `Radius`, `PowerSeries`, `UniformDerivative`. The
  cost is that Gantumur and Lebl's chapter 1 state everything over `C`;
  each statement is cited as "over `C` there, over `R` here", as the
  Gamma rows of section 5 cite Flajolet and Sedgewick. Lebl, pp. 104–105,
  states the real case directly: a real power series converging
  absolutely on a polydisc of `R`ⁿ, and (Definition 3.1.1) real-analytic
  functions.
- Complex. The solution would be holomorphic, and the real theorem
  would follow only after showing that real data give real
  coefficients and that the real partial derivatives are the
  restrictions of the complex ones. The files would sit in `Complex/`.
  Quince's complex series are thinner: `Complex/CExpAdd` has
  `C_cauchy_coef` and a Cauchy product; there is no complex
  `derivable_pt_lim_cvu`.
- One statement over both. Quince has no interface that `R` with `Rabs`
  and `C` with `Cmod` both instantiate (`git grep` for a normed field
  class finds none), so a common statement means building that
  interface first. It is not worth it for these rows: the majorant
  side of every proof (the comparison family, the geometric majorant,
  the a priori bounds, the majorant equation) is real and non-negative
  whatever the scalars, and can be reused unchanged; only the lemmas
  that evaluate a series would need a complex twin.

**Indexing.** Multi-indices are `Fin n → nat`, and a series is summed
by total degree: `f (x) = Σ_d (Σ_{|α| = d} a_α x^α)`, one
`infinite_sum` over `d` of finite sums.

- Quince has the finite side: `sum_fin` over `Fin n`
  (`Combinatorics/ListSum`, with `Fin (S n)` unfolding to `Fin n + Unit`),
  `prod_fin` (`LinearAlgebra/PermSum`), `fin_snoc`
  (`Hierarchy/FinSnoc`), `binomial_theorem` (`Combinatorics/Binomial`),
  and points `fvec n = Fin n → R` (`Algebra/FreeModule`). `git grep`
  finds no multi-index, multinomial or several-variable polynomial
  declaration in `theories/Combinatorics/`, `Algebra/` or `Hierarchy/`
  (the "monomials" of `Hierarchy/CRingNormal` are lists of variable
  numbers inside the ring tactic, not this).
- Quince has no infinite sum over anything but `nat`: `infinite_sum`
  is over `nat`, and `git grep` finds no double series, no unordered
  sum and no exchange of two infinite sums in `Analysis/`, `Measure/`
  or `Complex/`.
- Iterating one-variable series (a series in `n + 1` variables as a
  series in the last variable whose coefficients are series in `n`)
  makes the formal algebra easy; it is section 30's formal power
  series over a ring, applied `n` times. But every analytic statement
  (evaluation, product, derivative, substitution) then needs the
  exchange of two infinite sums, which is absent.
- Summing by total degree needs no such exchange. The product of two
  series is `cauchy_product` (Mertens) applied to their degree parts;
  the partial derivative is `derivable_pt_lim_cvu` applied to the
  partial sums over degree; the identity theorem is the one-variable
  one along each line through the centre; substitution is the
  one-variable argument of the Cauchy–Kowalevski hint
  ([28-pde.md](28-pde.md), route step 3) with the degree in place of
  the exponent. The price is three finite rearrangement lemmas
  (`mhom_mult`, `mhom_deriv`, the finite exchange inside
  `mps_subst_sum`), each by induction on `n`.
- The sources sum differently, and the hint says so at each statement:
  Gantumur (23), p. 6, writes an iterated sum and (24) a sum over
  `|α| ≥ 0`; Lebl, p. 19, says the sum has no natural ordering, that
  convergence means absolute convergence, and that by Fubini for sums
  it equals the iterated sum. Under absolute convergence all agree
  with the sum by degree; Quince can state the sum by degree today.
  The equality with the iterated sum is not needed by the
  Cauchy–Kowalevski row and is left out of the rows.

Notation for the three hints. `n` is the number of variables;
`α, β, γ : Fin n → nat` are multi-indices; `|α| = α_1 + … + α_n`;
`x^α = x_1^{α_1} ⋯ x_n^{α_n}`; `α ≤ γ` and `γ − α` are coordinatewise;
`e_i` is the multi-index with `1` at `i` and `0` elsewhere; a
"family" is a map `a` from multi-indices to `R`. The diamond of
radius `r` is `{x : |x_1| + … + |x_n| < r}`; it contains the cube
`{|x_i| < r / n}` and lies in the cube `{|x_i| < r}`.

## Power series (c)

**Statements.** The sources are over `C`; the forms here are over `R`.

- S1, multi-index notation. Gantumur, p. 6, after (23):
  `α = (α_1, …, α_n) ∈ N_0^n`, `|α| = α_1 + … + α_n`,
  `z^α = z_1^{α_1} ⋯ z_n^{α_n}`; p. 7, at (25):
  `α! = α_1! ⋯ α_n!`. Lebl, section 1.2, p. 18, defines the same
  `z^α`, `|α|`, `α!`, and `|z|^α = |z_1|^{α_1} ⋯ |z_n|^{α_n}`.
- S2, the series. Gantumur (23), p. 6: a power series in `C`ⁿ is
  `f (z) = Σ_{α_1 = 0}^∞ … Σ_{α_n = 0}^∞ a_{α_1, …, α_n}
  (z_1 − c_1)^{α_1} ⋯ (z_n − c_n)^{α_n}`, with coefficients in `C` and
  centre `c ∈ C`ⁿ; (24): `f (z) = Σ_{|α| ≥ 0} a_α (z − c)^α`.
  Lebl, p. 19: the series `Σ_{α ∈ N_0^n} c_α z^α` has no natural
  ordering; "converges" means converges absolutely; the sum is the
  limit of the partial sums along any ordering of the multi-indices,
  and by the Fubini theorem for sums it equals the iterated sum.
- S3, convergence from a bound. Gantumur, pp. 6–7, the paragraph
  before Exercise 11 (its proof is that exercise): if the series
  converges at some `z` then `|a_α| |z_1 − c_1|^{α_1} ⋯
  |z_n − c_n|^{α_n} ≤ M` for all `α`, for some `M < ∞`; if it
  converges in a neighbourhood of `c` then `|a_α| ≤ M r^{−|α|}` for
  all `α`, for some `M < ∞` and `r > 0`; and if `r ∈ R`ⁿ and `M < ∞`
  satisfy `|a_α| r_1^{α_1} ⋯ r_n^{α_n} ≤ M` for all `α`, then the
  series converges absolutely for all `z` with `|z_i − c_i| < r_i` for
  each `i`. Lebl, Definition 1.1.1, p. 13, calls that set the polydisc
  `Δ_ρ (a)` with polyradius `ρ`.
- S4, the geometric series. Lebl, p. 20: for `z` in the unit polydisc,
  `1 / ((1 − z_1) (1 − z_2) ⋯ (1 − z_n)) = Σ_α z^α`, converging
  uniformly absolutely on compact subsets.
- S5, products. Gantumur, Exercise 3, p. 2, in one variable: the
  product of two analytic functions is analytic. Neither work states
  the product of two series in several variables; the form below is
  this hint's.
- S6, majorants. Gantumur (28), p. 7: `G` majorizes `g` at `c ∈ C`ⁿ
  if `|∂^α g (c)| ≤ ∂^α G (c)` for all `α`; the next sentence says
  this bounds the Taylor coefficients of `g` at `c` by those of `G`.
  (29): for `f_j` analytic at `0` there are `M > 0`, `r > 0` with
  `|∂^α f_j (0)| / α! ≤ M / r^{|α|}` for all `α` and all `j`.
  Exercise 14, (30), p. 8: each of four functions majorizes `f_j` at
  `0`, among them `M / (1 − (z + v_1 + … + v_m) / r)` and
  `M / (1 − (z / ρ + v_1 + … + v_m) / r)` with a constant
  `ρ ∈ (0, 1]`.

Forms here. A series is its family `a`; the centre is `0`.

- F1 (the sum). `mhom a d x = Σ_{|α| = d} a_α x^α`, the part of degree
  `d`; the series has sum `s` at `x` when `Σ_d mhom a d x = s`.
  Departure from S2: the sum is taken by total degree, not iterated
  and not over an arbitrary ordering. What is proved under the bound
  is the strong form `Σ_d Σ_{|α| = d} |a_α| |x^α| < ∞`, which is Lebl's
  absolute convergence with the terms grouped by degree.
- F2 (convergence on the diamond). If `|a_α| r^{|α|} ≤ M` for all `α`,
  with `r > 0`, and `|x_1| + … + |x_n| < r`, then
  `Σ_{|α| = d} |a_α| |x^α| ≤ M ((|x_1| + … + |x_n|) / r)^d`, so the
  series converges absolutely at `x`, with
  `Σ_d Σ_{|α| = d} |a_α| |x^α| ≤ M r / (r − (|x_1| + … + |x_n|))`.
  Departure from S3: the diamond in place of the cube `|x_i| < r`.
  The diamond gives a geometric bound on each degree part, which the
  later proofs use, and it is all the Cauchy–Kowalevski row needs.
- F3 (convergence on the polydisc; S3 and S4 as stated). If `ρ_i > 0`,
  `|a_α| ρ^α ≤ M` for all `α`, and `|x_i| < ρ_i` for each `i`, then the
  series converges absolutely at `x`, with
  `Σ_d Σ_{|α| = d} |a_α| |x^α| ≤ M / Π_i (1 − |x_i| / ρ_i)`; and for
  `0 ≤ q_i < 1`, `Σ_d Σ_{|α| = d} q^α = Π_i 1 / (1 − q_i)`.
- F4 (product). `(a · b)_γ = Σ_{α ≤ γ} a_α b_{γ − α}`. If both series
  converge absolutely at `x` in the sense of F1, the series of `a · b`
  converges absolutely at `x` to the product of the two sums.
- F5 (majorants). `A ≫ a` when `|a_α| ≤ A_α` for all `α`. By (25)
  this is (28) divided by `α!`; it needs no function. Sums and
  products of majorants majorise sums and products. If `A ≫ a` and
  the series of `A` converges at a point `y` with `y_i ≥ 0`, the
  series of `a` converges absolutely at every `x` with `|x_i| ≤ y_i`,
  and `|Σ_d mhom a d x| ≤ Σ_d mhom A d y`.
- F6 (the series of a function of one linear form). For
  `v : nat → R` and weights `λ : Fin n → R`, the family
  `(mlin v λ)_α = v_{|α|} · (|α|! / α!) · λ^α` has
  `mhom (mlin v λ) d x = v_d · (λ_1 x_1 + … + λ_n x_n)^d`.
  With `v_k = M / r^k` and `λ_i ≥ 1`: if `|a_α| r^{|α|} ≤ M` then
  `mlin v λ ≫ a`, and `Σ_d mhom (mlin v λ) d x
  = M r / (r − (λ_1 x_1 + … + λ_n x_n))` when
  `|λ_1 x_1 + … + λ_n x_n| < r`. This is Exercise 14's third function
  (`λ = 1`) and fourth function (`λ = 1 / ρ` at `z`, `1` elsewhere).
  Its first two functions are products of geometric series: the
  first in each variable separately (F3), the second in `z` and in
  `v_1 + … + v_m` (F6 and F4). Neither is needed.

**Route.** Written here. S3 and S4 are stated without proof in
Gantumur (Exercise 11) and by reduction to one variable in Lebl.

1. Multi-indices are `Fin n → nat`; `|α|` is `sum_fin n α` and `x^α`
   is `prod_fin n (fun i => pow (x i) (α i))`. Since `Fin (S n)` is
   `Fin n + Unit`, a multi-index in `n + 1` variables is
   `fin_snoc α' k`, and `x^α` splits as `x'^{α'} · t^k` by computation.
2. The sum over one degree, `msum n d F = Σ_{|α| = d} F α`, is defined
   by recursion on `n`: for `n = 0` it is `F` at the empty index when
   `d = 0` and `0` otherwise; for `n + 1` it is
   `Σ_{k ≤ d} msum n (d − k) (fun α' => F (fin_snoc α' k))`, a
   `sum_range`. No finite type of multi-indices of degree `d` is
   needed.
3. Two finite identities by induction on `n`, each through
   `binomial_theorem` on the last variable. With the multinomial
   coefficient `|α|! / α!` defined by the same recursion
   (`mnom (fin_snoc α' k) = mnom α' · C (|α'| + k, k)`):
   `Σ_{|α| = d} (|α|! / α!) x^α = (x_1 + … + x_n)^d`; and for
   `y_i ≥ 0`, `Σ_{|α| = d} y^α ≤ (y_1 + … + y_n)^d`, since
   `C (d, k) ≥ 1`.
4. F2 follows: bound `|a_α|` by `M / r^d` inside `msum`, apply step 3,
   and compare with a geometric series (`GP_infinite`,
   `sum_cv_compare`).
5. F3: `Σ_{|α| = d} q^α` in `n + 1` variables is the Cauchy
   coefficient of `k ↦ t^k` and `j ↦ Σ_{|α'| = j} q'^{α'}`, by step 2's
   recursion, so by induction on `n` and `cauchy_product` its sum over
   `d` is the product of the `n + 1` geometric sums. Then compare.
6. F4: prove the finite identity
   `mhom (a · b) d x = Σ_{i + j = d} mhom a i x · mhom b j x`, that
   is `cauchy_coef (fun i => mhom a i x) (fun j => mhom b j x) d`, by
   induction on `n`; then `cauchy_product` gives the sum. Absolute
   convergence of the product comes from the same identity for the
   families `|a|`, `|b|` at `|x|`.
7. F5 is termwise. F6 is step 3's multinomial identity at the point
   `(λ_1 x_1, …, λ_n x_n)` and one geometric series.

**Lemmas in build order.** All proposed; `x, y : fvec n`.

1. `mdeg α` (`|α|`), `mpow x α` (`x^α`). `mpow_snoc`:
   `mpow (fin_snoc x t) (fin_snoc α k) = mpow x α · t^k`.
   `mpow_abs`: `|x^α| = |x|^α` with `|x|` the vector of absolute
   values. `mpow_le`: `0 ≤ x_i ≤ y_i` for all `i` gives `x^α ≤ y^α`.
   `mpow_scal`: `(t x)^α = t^{|α|} x^α`.
2. `msum` (step 2). `msum_ext`: if `F α = G α` for every `α` with
   `|α| = d`, then `msum n d F = msum n d G`. `msum_plus`,
   `msum_scal`, `msum_le` (termwise `≤`), `msum_abs_le`:
   `|msum n d F| ≤ msum n d (fun α => |F α|)`.
3. `mnom α` (a natural number). `mnom_pos`: `1 ≤ mnom α`.
   `msum_multinomial`: `msum n d (fun α => INR (mnom α) · x^α)
   = (sum_fin n x)^d`. `msum_mpow_le`: for `y_i ≥ 0`,
   `msum n d (mpow y) ≤ (sum_fin n y)^d`. Test at `n = 2`, `d = 2`:
   `x_1² + 2 x_1 x_2 + x_2² = (x_1 + x_2)²`.
4. `mhom a d x`. `mhom_scal`: `mhom a d (t x) = t^d · mhom a d x`.
   `mhom_abs_le`: if `|a_α| r^{|α|} ≤ M` for all `α` and `r > 0`, then
   `|mhom a d x| ≤ msum n d (fun α => |a_α| · |x|^α)
   ≤ M · ((|x_1| + … + |x_n|) / r)^d`.
5. `mps_bounded a r`: merely an `M` with `|a_α| · r^{|α|} ≤ M` for all
   `α` (the shape of `ps_bounded`). `mps_sum a x s`:
   `infinite_sum (fun d => mhom a d x) s`. `mps_cv`: F2.
   `msum_mpow_geom` and `mps_cv_polydisc`: F3.
6. `mps_plus_sum`, `mps_scal_sum`: the sum is linear.
   `mps_mult a b` (F4's family; the inner sum over `α ≤ γ` by
   recursion on `n`, a `sum_range` in each coordinate).
   `cauchy_coef_diag`: for `A, B : nat → nat → R`,
   `Σ_{k ≤ d} Σ_{k_1 + k_2 = k} Σ_{i + j = d − k} A k_1 i · B k_2 j
   = Σ_{p + q = d} (Σ_{k_1 + i = p} A k_1 i) (Σ_{k_2 + j = q} B k_2 j)`;
   both sides sum `A k_1 i · B k_2 j` over `k_1 + k_2 + i + j = d`.
   `mhom_mult`: step 6's identity. `mps_mult_sum`: F4.
7. `mps_majorises A a` (`A ≫ a`). `mps_majorises_plus`,
   `mps_majorises_mult`. `mps_majorises_cv`: F5's convergence and
   bound. `mps_cv_bounded`: if `A_α ≥ 0` for all `α` and the series
   of `A` converges at the point `(s, …, s)`, `s > 0`, to `K`, then
   `A_α s^{|α|} ≤ K`.
8. `mlin v λ` and `mhom_mlin` (F6). `mlin_majorises`: if
   `|a_α| r^{|α|} ≤ M`, `r > 0` and `λ_i ≥ 1`, then
   `mlin (fun k => M / r^k) λ ≫ a`. `mlin_geom_sum`: F6's sum.

**Already in Quince.**

- `Combinatorics/ListSum.sum_fin` (by recursion on `n`, the last
  member at `inr tt`), `sum_fin_ext`, `sum_fin_range`.
  `Combinatorics/FiniteSum.sum_fin_plus`, `sum_fin_swap`.
  `Combinatorics/FiniteSumRing.sum_fin_mult_l`, `sum_fin_le`,
  `sum_fin_nonneg`. `Analysis/AbsoluteSeries.Rabs_sum_fin_le`.
- `LinearAlgebra/PermSum.prod_fin` (`sum_fin` in the multiplicative
  monoid of a commutative ring), `prod_fin_succ` (an `Example`, by
  `idpath`), `prod_fin_ext`, `prod_fin_zero`. `Analysis/` may import
  `LinearAlgebra/`. Non-negativity and monotonicity of `prod_fin`
  over `R` exist only as `Probability/PairHistory.prod_fin_nonneg_R`
  and `prod_fin_le_R`, which `Analysis/` may not import; `mpow_le`
  needs them below that layer.
- `Hierarchy/FinSnoc.fin_snoc`, `fin_snoc_ext`, `fin_snoc_eta` (under
  `Funext`).
- `Combinatorics/Binomial.binomial_theorem`:
  `npow (a + b) n = sum_range (binom_term a b n) (S n)` over a
  commutative semiring, with
  `binom_term a b n k = of_nat (nat_choose n k) * (npow a k * npow b (n - k))`;
  `Reals/Pow.pow` is `npow` by definition.
  `Combinatorics/BinomialCoefficient.nat_choose`.
- `Hierarchy/RangeSum.sum_range`, `sum_range_ext`. An exchange of two
  `sum_range`s exists only as `DeepLearning/StageResidual.sum_range_swap`
  and the triangular `DeepLearning/StageQPoint.sum_range_tri`, above
  `Analysis/`; `cauchy_coef_diag` needs one below.
- `Analysis/CauchyProduct.cauchy_coef`, `cauchy_reindex`,
  `cauchy_product` (Mertens: one series absolutely convergent, the
  other convergent). `Analysis/GeometricSeries.GP_infinite`.
  `Analysis/Series.infinite_sum`; `Analysis/AbsoluteSeries.sum_cv_compare`,
  `sum_cv_abs`, `sum_abs_le`. `Analysis/Radius.ps_bounded`,
  `abel_lemma`.
- `Algebra/FreeModule.fvec`, `fbasis`.

Absent: every declaration of this row. `git grep` at `1fdfd005` finds
no `msum`, `mpow`, `mdeg`, `mnom`, `mhom`, `mlin` or `mps_` name in
`theories/`, so the proposed names are free.

**Obstacles.**

- `Funext`. A multi-index in `n + 1` variables equals
  `fin_snoc (its restriction) (its last entry)` only by `fin_snoc_eta`,
  which needs `Funext`. Define `msum` and `mps_mult` so that they
  apply the family to `fin_snoc` forms, prove every lemma about them
  for families applied that way, and state `msum_ext` with a
  hypothesis on all `α` of degree `d` (its proof meets only `fin_snoc`
  forms). Then only statements that fix an arbitrary `α` (row (d)'s
  identity theorem) need `Funext`.
- The degree hypothesis inside `msum`. In `msum_multinomial` the
  factor `C (|α'| + k, k)` becomes `C (d, k)` only for `|α'| = d − k`;
  this is why `msum_ext` asks for agreement on degree `d` only.
- Truncated subtraction. `d − k` and `γ − α` are `nat` subtractions;
  keep `k ≤ d` and `α ≤ γ` in the ranges of the sums, as
  `cauchy_coef` does with `n - k`.
- No classical step. F2–F6 use comparison with a convergent series
  (`sum_cv_compare`), not monotone convergence
  (`Analysis/MonotoneConvergence.growing_cv` takes `ExcludedMiddle`).
- `mps_bounded` is a mere existence, as `ps_bounded` is. Lemmas whose
  conclusion is not a proposition (a radius, a sum) should take the
  witness `M` explicitly; the Cauchy–Kowalevski row's last sub-node
  needs radii that are values.
- Pitfalls: "Notations" (numerals and `INR`), "Instance search:
  missing or wrong instances" (`prod_fin` is stated in a section over
  an `IsCommutativeRing`; `sum_fin` at `nat` and at `R` picks its
  `Plus` and `Zero` by instance search), "Other tactics: cbn, rewrite,
  change and apply" (`sum_range f (S n)` under `cbn`).

**Split.**

1. (c1) Multi-indices, monomials, the sum over a degree, the
   multinomial identities: lemmas 1–3. S1; Lebl, p. 18.
2. (c2) Degree parts, the sum, convergence on the diamond and the
   polydisc: lemmas 4–5. S2–S4; Gantumur, pp. 6–7; Lebl, pp. 19–20.
3. (c3) Sums and the Cauchy product: lemma 6. S5.
4. (c4) Majorants and the linear-form family: lemmas 7–8. S6;
   Gantumur (28)–(30), pp. 7–8.

**Faults in the source.** None found in the passages this row uses.
Gantumur leaves S3 as Exercise 11 and the majorants of (30) as
Exercise 14; that the third and fourth functions of (30) majorise was
checked here through the coefficient `M (|α|! / α!) ρ^{−α_z} / r^{|α|}
≥ M / r^{|α|}` (F6).

**Checked against.** Gantumur, pp. 2, 6–8 (rendered pages); Lebl, pp. 13,
18–20 (rendered pages). The bounds of F2 and F6 were re-derived by hand.
Tested in exact rational arithmetic: the recursion for the multinomial
coefficient and the two identities of route step 3, and `mhom_mult` for `n ≤
3` and degree at most 4. The Quince declarations named were found by `git
grep` at `1fdfd005`; nothing was typechecked.

## Power series (d)

**Statements.** The sources are over `C`; the forms here are over `R`.

- S1, the coefficients are Taylor coefficients. Gantumur, p. 7, (25)
  and the sentence before it ("one can show", without proof): if `f`
  is analytic at `c` then the series (24) is its Taylor series,
  `a_α = ∂^α f (c) / α! ≡ ∂_1^{α_1} … ∂_n^{α_n} f (c) / (α_1! ⋯ α_n!)`.
  Lebl, Proposition 1.2.2, p. 22: for `f` continuous on the closed
  polydisc `Δ_ρ (a)` and holomorphic inside, given by the series
  (1.3), `c_α = (1 / α!) ∂^{|α|} f / ∂z^α (a)`, and the Cauchy
  estimates `|c_α| ≤ ‖f‖_Γ / ρ^α`, `Γ` the distinguished boundary;
  the paragraph after it concludes that the coefficients depend only
  on the derivatives of `f` at `a`. Lebl proves it from Cauchy's
  integral formula, which is not available over `R`.
- S2, termwise differentiation. Lebl, p. 21, the paragraph before
  Exercise 1.2.1 and the exercise: first show that the term-by-term
  derivative of a power series converging uniformly absolutely on
  compact subsets of a polydisc converges in the same way; then apply
  the theorem that if a sequence of functions and the sequence of
  their derivatives converge uniformly, the derivatives converge to
  the derivative of the limit. Gantumur, Theorem 5, p. 3, is the
  one-variable statement: `g (z) = Σ_{n=0}^∞ n a_n (z − c)^{n−1}` has
  the convergence radius `R` of `f`, and `f' = g` in `D_R (c)`.
- S3, uniqueness of the expansion. Lebl, p. 20, in the remarks
  between the statement of Theorem 1.2.1 and its proof, says the
  power series will be proved unique; Proposition 1.2.2 (S1) does it.
  Gantumur, Theorem 7 (a), p. 4 (one variable) and Theorem 13, p. 7
  (several variables, on a connected open set; row (e)): a function
  analytic on a connected open set all of whose derivatives vanish at
  one point is zero.
- S4, substitution. No work read states the substitution of one
  power series in another in several variables. Gantumur uses it
  twice without a statement: p. 5, where `v = u' − f (u)` is said to
  be analytic at `0` with zero Maclaurin series "by construction",
  and (26)–(27), p. 7. Exercise 3, p. 2, covers products and
  quotients in one variable only. Section 30's formal power series
  row has the formal composition in one variable (its hint cites
  Flajolet and Sedgewick, appendix A.5, which was not read for this
  hint). From memory, not available, not read: Krantz and Parks, *A
  Primer of Real Analytic Functions*, proves that composites of real
  analytic functions are real analytic.

Forms here. Families and degree parts are row (c)'s.

- G1 (partial derivative). `(∂_i a)_α = (α_i + 1) · a_{α + e_i}`. If
  `|a_α| r^{|α|} ≤ M` for all `α`, with `r > 0`, then for `0 < s < r`,
  `|(∂_i a)_α| s^{|α|} ≤ M r / (r − s)²` for all `α`. If moreover
  `f, g : fvec n → R` satisfy `Σ_d mhom a d x = f x` and
  `Σ_d mhom (∂_i a) d x = g x` at every `x` of the diamond of radius
  `r`, then at every such `x` the map `f` has partial derivative
  `g x` in the `i`-th coordinate (`rpartial f x i (g x)`).
  Departure from S2: the diamond in place of compact subsets of a
  polydisc, and one coordinate at a time on an interval, which is
  what `derivable_pt_lim_cvu` takes.
- G2 (the coefficients are determined). If `|a_α| r^{|α|} ≤ M`,
  `r > 0`, and `Σ_d mhom a d x = 0` at every `x` of the diamond of
  some radius `s > 0`, then `a_α = 0` for all `α`. So two bounded
  families with the same sum on a diamond are equal. Departure from
  S1 and S3: proved along lines through the centre from the
  one-variable identity theorem, not from derivatives or Cauchy's
  formula. S1 itself, `α! · a_α` as the iterated partial derivative
  at `0`, follows from G1 by induction on `|α|` and is optional.
- G3 (substitution). Let `a` be a family in `N` variables and
  `g_1, …, g_N` families in `n` variables with `(g_i)_0 = 0`. The
  composite family is
  `(a ∘ g)_γ = Σ_{|β| ≤ |γ|} a_β · (g^β)_γ`, with
  `g^β = g_1^{β_1} ⋯ g_N^{β_N}` the product of row (c)'s F4; the sum
  is finite because `(g^β)_γ = 0` when `|γ| < |β|`. Let `A ≫ a` and
  `G_i ≫ g_i` with `(G_i)_0 = 0`; let `y ∈ R`ⁿ with `y_j ≥ 0`,
  `0 < θ < 1`, and suppose `Σ_d mhom G_i d y = ρ_i` for each `i` and
  that `Σ_e mhom A e ρ` converges, `ρ = (ρ_1, …, ρ_N)`. Then for every
  `x` with `|x_j| ≤ θ y_j` for all `j`: the sums
  `u_i = Σ_d mhom g_i d x` exist, with `|u_i| ≤ θ ρ_i`; the series of
  `a` converges absolutely at `u = (u_1, …, u_N)`; and
  `Σ_d mhom (a ∘ g) d x = Σ_e mhom a e u`. Written here.

**Route.** Written here; step 2 follows Lebl, p. 21.

1. The derivative of one degree part is finite algebra: along
   `t ↦ y + t e_i`, the polynomial `mhom a (d + 1)` has derivative
   `mhom (∂_i a) d` at the same point, and `mhom a 0` is constant.
2. G1. Fix `x` in the diamond of radius `r`; take `δ > 0` and `s` with
   `|x_1| + … + |x_n| + δ < s < r`. On `[−δ, δ]` the partial sums over
   degree of `t ↦ f (x + t e_i)` are polynomials whose derivatives
   are the partial sums of the series of `∂_i a` at `x + t e_i`; these
   converge uniformly by `weierstrass_m`, since by the bound of G1 at
   a radius between `s` and `r` each degree part is at most a constant
   times a geometric term. `derivable_pt_lim_cvu` gives the
   derivative at `t = 0`.
3. G2. For `x` in the diamond of radius `s` and `|t| < 1`, the point
   `t x` is in the diamond and `mhom a d (t x) = t^d · mhom a d x`
   (`mhom_scal`), so the one-variable series with coefficients
   `d ↦ mhom a d x` sums to `0` for `|t| < 1`; the one-variable
   identity theorem (`ps_identity` of the Cauchy–Kowalevski hint)
   gives `mhom a d x = 0`. By `mhom_scal` again this holds at every
   `x ∈ R`ⁿ. A polynomial `mhom a d` that vanishes identically has
   zero coefficients, by induction on `n`: in `n + 1` variables it is
   `Σ_{k ≤ d} t^k · mhom a_k (d − k) x'`, with `a_k` the family
   `α' ↦ a (fin_snoc α' k)`; as a polynomial in `t` vanishing for all
   `t` its coefficients vanish for every `x'`, and the induction
   hypothesis applies to each `a_k`.
4. G3, formal part. `g^β` by recursion on `N` from `mps_mult`; the
   order lemma (a product of `k` families without constant term
   vanishes below degree `k`); locality (`(a ∘ g)_γ` reads `g_i` only
   at indices `δ ≤ γ`); monotonicity (`|(a ∘ g)_γ| ≤ (A ∘ G)_γ`,
   termwise, from the same inequality at indices `δ ≤ γ`).
5. G3, the sum. As in route step 3 of the Cauchy–Kowalevski hint
   ([28-pde.md](28-pde.md)), with the degree `e` of `β` in place of the
   exponent. Let `S_D = Σ_{d ≤ D} mhom (a ∘ g) d x`. A finite exchange
   and the order lemma give
   `S_D = Σ_{e ≤ D} Σ_{|β| = e} a_β · Σ_{d ≤ D} mhom (g^β) d x`. By
   `mhom_mult` and Mertens, `Σ_d mhom (g^β) d x = u^β` and
   `Σ_d mhom (G^β) d y = ρ^β`. The tail is small:
   `Σ_{d > D} |mhom (g^β) d x| ≤ Σ_{d > D} θ^d · mhom (G^β) d y
   ≤ θ^{D+1} ρ^β`. So `S_D` differs from `Σ_{e ≤ D} mhom a e u` by at
   most `θ^{D+1} · Σ_e mhom A e ρ`, which tends to `0`.

**Lemmas in build order.** All proposed.

1. `mps_deriv i a` (G1's family). `mps_deriv_majorises`: `A ≫ a`
   gives `mps_deriv i A ≫ mps_deriv i a`. `mps_deriv_bounded`: G1's
   bound. `mps_deriv_comm`: `∂_i ∂_j a = ∂_j ∂_i a`, coefficientwise.
2. `mhom_deriv`: for every `y`, `t ↦ mhom a (S d) (y + t e_i)` has
   derivative `mhom (mps_deriv i a) d y` at `0`. `mhom_deriv_zero`:
   `mhom a 0` is constant. Test: `a = ` the family of `x_1² x_2`,
   `i = 1`, gives `2 x_1 x_2`.
3. `mps_partial` (G1), under `ExcludedMiddle`.
4. `ps_identity`: if `Σ_n d_n tⁿ = 0` for all `|t| < s`, `s > 0`, then
   `d_n = 0` for all `n` (one variable; listed in the
   Cauchy–Kowalevski hint too; one declaration, in `Analysis/`,
   landed by whichever comes first). `mhom_zero_coef`: if
   `mhom a d x = 0` for all `x` then `a_α = 0` for every `α` of
   degree `d`. `mps_identity`: G2. `mps_unique`: two bounded families
   with equal sums on a diamond are equal.
5. Optional, S1 as stated: `mps_taylor_coef`, the `α`-th iterated
   partial derivative of the sum at `0` is `α! · a_α`.
6. `mvar i` (the family of the coordinate `x_i`: `1` at `e_i`, `0`
   elsewhere); `mps_pow a k` and `mps_mpower g β` (`g^β`).
   `mps_mpower_low`: if `(g_i)_0 = 0` for all `i` then
   `(g^β)_γ = 0` whenever `|γ| < |β|`. `mps_mpower_majorises`.
   `mhom_mpower_sum`: under absolute convergence of each `g_i` at
   `x`, `Σ_d mhom (g^β) d x = u^β`.
7. `mps_subst a g` (G3's family, the outer sum a `sum_range` over
   `e ≤ |γ|` of `msum N e`). `mps_subst_trunc`: for zero constant
   terms, summing `e` up to any `E ≥ |γ|` gives the same value.
   `mps_subst_local`: if `g_i` and `g'_i` agree at every `δ ≤ γ`,
   for all `i`, then `(a ∘ g)_γ = (a ∘ g')_γ`.
   `mps_subst_majorises`: if `A ≫ a` and `|(g_i)_δ| ≤ (G_i)_δ` for
   all `i` and all `δ ≤ γ`, then `|(a ∘ g)_γ| ≤ (A ∘ G)_γ`.
   `mps_subst_var`: `a ∘ (mvar_1, …, mvar_N) = a`.
8. `mps_subst_sum`: G3. `mps_subst_bounded`: under G3's hypotheses
   with `y = (s, …, s)`, the family `a ∘ g` is bounded at radius
   `θ s`, with bound `Σ_e mhom A e ρ` (from `mps_cv_bounded` applied
   to `A ∘ G`).

**Already in Quince.**

- `Analysis/PartialIncrement.rpartial`: for `f : fvec n → R`,
  `rpartial f y j l` is
  `derivable_pt_lim (fun t => f (y + scalar t (fbasis n j))) 0 l`.
  `Analysis/DirectionalDerivative.partial` is the same for
  vector-valued maps.
- `Analysis/UniformDerivative.derivable_pt_lim_cvu` (under
  `ExcludedMiddle`): `f_n' → g` uniformly and `f_n → f` pointwise on
  `[lo, hi]` give `f' = g` inside. `Analysis/UniformConvergence.cvu`,
  `weierstrass_m`.
- `Analysis/ChainRule.derivable_pt_lim_pow`, `derivable_pt_lim_comp`;
  `Analysis/Derivatives.derivable_pt_lim_plus`,
  `derivable_pt_lim_scal`, `derivable_pt_lim_mult`,
  `derivable_pt_lim_local`.
- `Analysis/PowerSeriesTerms.ps_deriv`, `deriv_term_bound` (the
  one-variable bound on a derived term); `Analysis/PowerSeries`:
  `ps_derivative` (under `ExcludedMiddle`), whose shape G1 copies: the
  sum functions `f` and `g` are total and are passed in with their
  convergence hypotheses.
- `Algebra/FreeModule.fbasis` (`fbasis j i = kronecker i j`, by
  `dec_paths` on `Fin n`).
- `Complex/CPsIdentity.C_ps_identity` and `C_ps_unique`: the identity
  theorem and uniqueness of coefficients for complex power series in
  one variable, the model for `ps_identity`. `Analysis/` may not
  import `Complex/`; the real version is `Analysis/PsIdentity`
  (landed with (d2), 2026-11-17).

Absent: substitution of power series in any number of
variables.

**Obstacles.**

- `ExcludedMiddle` enters through `derivable_pt_lim_cvu` in G1, and
  through `ps_identity` if that is proved by `ps_continuity` or
  `ps_derivative`. G3 needs none.
- The derivative of a monomial along `e_i`. There is no product rule
  over `prod_fin`. Prove `mhom_deriv` by induction on `n` with the
  two cases of `i : Fin (S n)` (`inl i'` and `inr tt`), not from a
  general product rule: in the first case the last variable is a
  constant factor, in the second the first `n` are.
- `α + e_i` and the point `y + t e_i` use `dec_paths` on `Fin n`
  (through `kronecker`). State `mps_deriv` by cases on `Fin (S n)`
  too, so that it computes on `fin_snoc` forms.
- `Funext`. `mhom_zero_coef` concludes about an arbitrary `α`; its
  induction yields the statement for `fin_snoc` forms, and
  `fin_snoc_eta` (under `Funext`) converts.
- The outer variables of a substitution. In the Cauchy–Kowalevski row
  the outer series has `n + m + (n − 1) m` variables in three blocks.
  Keep G3 over `Fin N` with the inner tuple a function
  `Fin N → (family in n variables)`, and let the user build that
  function by cases; do not index families by a sum type, since
  `msum` recurses on `Fin N`.
- G3's hypotheses are at the larger point `y` and its conclusion at
  `|x_j| ≤ θ y_j`: the factor `θ^d` on the degree-`d` part is what
  makes the tail small. Do not try to state it at `y` itself.
- G3 with a constant term in some `g_i` is a different theorem: the
  coefficients of the composite are then infinite sums. Row (e)'s
  recentring is the case the Cauchy–Kowalevski row needs.
- Pitfalls: "Other tactics: truncations, destruct and induction"
  (mere existence in `mps_bounded`), "ring_paths and field_paths"
  (the factors `INR (S (α i))`).

**Split.**

1. (d1) Termwise partial derivatives: lemmas 1–3. S2; Lebl, p. 21;
   Gantumur, Theorem 5, p. 3.
2. (d2) The coefficients are determined: lemmas 4–5. S1, S3;
   Gantumur (25), p. 7; Lebl, Proposition 1.2.2, p. 22.
3. (d3) Formal substitution: lemmas 6–7. S4.
4. (d4) The sum of a composite: lemma 8. S4.

(d3) landed 2026-11-17 as `Analysis/MultiPower` (`mle`, `mone`,
`mps_pow`, `mps_mpower`; `mconv_low`, `mps_mpower_low`; `mconv_local`,
`mps_mpower_local`; `mps_mpower_le`, majorants at the indices `δ ≤ γ`
only) and `Analysis/MultiSubst` (`mps_subst`, `mps_subst_trunc`,
`mps_subst_local`, `mps_subst_le`). The map row (d4) takes the rest of
lemmas 6 and 7: `mvar`, `mhom_mpower_sum` and `mps_subst_var`, with
lemma 8. (d4) landed 2026-11-17 as `Analysis/MultiDelta` (the monomial
families `mdelta`, with `mone_mdelta`, `mconv_mdelta`, `msum_mdelta`),
`Analysis/MultiVar` (`mvar`, `mps_mpower_mvar`, `mps_subst_var` under
`Funext`), `Analysis/MultiPowerSum` (`mps_sum_mone`, `mps_pow_sum`,
`mhom_mpower_sum`, each with absolute convergence),
`Analysis/MultiSumExchange` (`msum_msum`, `infinite_sum_tail_theta`),
`Analysis/MultiSubstSum` (`mps_subst_inner_cv`, `mps_subst_inner_le`,
`mps_subst_outer_cv`, `mps_subst_partial`, `mps_subst_sum`) and
`Analysis/MultiSubstBound` (`mps_subst_coef_le`, `mps_subst_bounded`,
under `Funext`). `mps_subst_sum` takes the inner sums `u_i` as
hypotheses. `mps_subst_bounded` reads the bound off the sum of `A ∘ G`
at `(θ s, …, θ s)` with `MultiMajorant.mps_coef_bound`,
not from `mps_cv_bounded`, which goes the other way.

**Faults in the source.** None in the passages used. Gantumur gives
(25) without proof and uses substitution without stating it; both are
gaps this row fills, not errors.

**Checked against.** Gantumur, pp. 3–5, 7 (rendered pages); Lebl, pp. 20–22
(rendered pages). Not read: Flajolet and Sedgewick; Krantz and Parks. The
substitution theorem is written here and was not tested by any computation.
The Quince declarations named were found by `git grep` at `1fdfd005`;
nothing was typechecked.

## Power series (e)

Only the last sub-node of the Cauchy–Kowalevski row needs this row.

**Statements.** The sources are over `C` except where said.

- S1, recentring. Gantumur, Lemma 4, pp. 2–3 (one variable): for
  `f (z) = Σ a_n (z − c)^n` with convergence radius `R > 0` and
  `d ∈ D_R (c)`,
  `f (z) = Σ_{j=0}^∞ (Σ_{n=j}^∞ C (n, j) a_n (d − c)^{n−j}) (z − d)^j`,
  with convergence radius at least `R − |d − c|`; in particular `f`
  is analytic on `D_R (c)`. The proof, p. 3, rests on
  `Σ_{j=0}^n C (n, j) |z − d|^j |d − c|^{n−j}
  = (|z − d| + |d − c|)^n ≤ ρ^n` for `|z − d| ≤ ρ − |d − c|`,
  `ρ < R`. Neither work proves the several-variable case by
  rearrangement: Lebl's proof of Theorem 1.2.7, p. 25, expands a
  holomorphic function in a power series around any point of its
  domain, which is Theorem 1.2.1, p. 20, from Cauchy's formula.
- S2, analytic functions. Gantumur, Definition 12, p. 7: for `Ω` open
  in `C`ⁿ, `f : Ω → C` is analytic at `c ∈ Ω` if there are
  coefficients `a_α` such that the series (24) converges in a
  neighbourhood of `c`, and analytic on `Ω` if it is analytic at each
  point of `Ω`. Lebl, Definition 3.1.1, p. 104, the real case: for
  `U ⊂ R`ⁿ open, `f : U → C` is real-analytic if at each `p ∈ U` it
  admits a power series that converges (absolutely) to `f` in some
  neighbourhood of `p`. Lebl, pp. 104–105: a real power series
  `Σ_α c_α (x − a)^α` that converges absolutely whenever
  `|x_k − a_k| < r_k` for all `k`.
- S3, the identity theorem. Gantumur, Theorem 13, p. 7: for `f`
  analytic on a connected open `Ω ⊂ C`ⁿ, if `∂^α f (b) = 0` for all
  `α` at some `b ∈ Ω`, then `f ≡ 0` in `Ω`; in particular if `f`
  vanishes on some open subset of `Ω`. Lebl, Theorem 1.2.7, p. 25:
  the same for `f` holomorphic on a domain and vanishing on a
  nonempty open subset. Lebl, Exercise 3.1.1, p. 105, the real case:
  for a domain `U ⊂ R`ⁿ and `f : U → R` real-analytic, if `f` is zero
  on a nonempty open subset of `U` then `f` is identically zero.
  Both proofs show that the set where all derivatives vanish is open,
  closed and nonempty.

Forms here, over `R`.

- H1 (recentring). Let `|a_α| r^{|α|} ≤ M` for all `α`, `r > 0`, and
  `κ = |c_1| + … + |c_n| < r`. With
  `C (α, β) = Π_i C (α_i, β_i)`, the series
  `b_β = Σ_d Σ_{|α| = d, α ≥ β} C (α, β) a_α c^{α − β}` converges
  absolutely for each `β`; for `0 < s < (r − κ) / n`,
  `|b_β| s^{|β|} ≤ M r / (r − κ − n s)`; and for
  `|h_1| + … + |h_n| < r − κ`,
  `Σ_d mhom a d (c + h) = Σ_e mhom b e h`. Departure from S1: several
  variables, real, the diamond in place of the disc.
- H2 (real analytic). `f : fvec n → R` is real analytic at `p` when
  there merely are a family `a` and `r > 0` with `a` bounded at
  radius `r` and `Σ_d mhom a d h = f (p + h)` for
  `|h_1| + … + |h_n| < r`; real analytic on a set `U` of points when
  it is so at each point of `U`. (Lebl's Definition 3.1.1 with real
  values. The function is total, as elsewhere in section 5.)
- H3. The sum of a family bounded at radius `r` is real analytic at
  every point of the diamond of radius `r`, by H1.
- H4 (identity theorem). Let `U` be open and convex in `R`ⁿ, `f` real
  analytic on `U`, `b ∈ U`, and `f = 0` on a diamond around `b`. Then
  `f = 0` on `U`. Departure from S3: convex in place of connected,
  as `Complex/CIdentityDisc` is on a disc where its source has a
  region. `Analysis/` may not import `Topology/`, where connected
  subsets are defined; the connected case can follow there, by the
  sources' open-and-closed argument.

**Route.** Written here; H1 follows the estimate of Gantumur's proof
of Lemma 4.

1. A triangular exchange for one double series over `nat`: if
   `T : nat → nat → R` has `T d e = 0` for `e > d` and
   `Σ_d Σ_{e ≤ d} |T d e|` converges, then each `Σ_d T d e`
   converges, and `Σ_e (Σ_d T d e) = Σ_d (Σ_{e ≤ d} T d e)`.
2. H1. Expand `(c + h)^α = Σ_{β ≤ α} C (α, β) c^{α − β} h^β`, one
   `binomial_theorem` per coordinate. Put
   `T d e = Σ_{|α| = d} Σ_{|β| = e, β ≤ α} C (α, β) a_α c^{α − β} h^β`.
   Then `Σ_{e ≤ d} T d e = mhom a d (c + h)`, and
   `Σ_{e ≤ d} |T d e| ≤ Σ_{|α| = d} |a_α| (|c| + |h|)^α
   ≤ M ((κ + |h_1| + … + |h_n|) / r)^d`, summable. Step 1 gives the
   equality; a finite sum of convergent series gives
   `Σ_d T d e = mhom b e h`. The bound on `b_β` is the same estimate
   at `h = (s, …, s)`.
3. H4. For `x ∈ U` let `φ (t) = f (b + t (x − b))`. At each
   `t_0 ∈ [0, 1]`, an expansion of `f` at `p = b + t_0 (x − b)` with
   family `a` gives, by `mhom_scal`,
   `φ (t) = Σ_d (mhom a d (x − b)) (t − t_0)^d` near `t_0`: a
   one-variable power series, with no substitution theorem. `φ = 0`
   near `0`. Let `t*` be the least upper bound of the `t ≤ 1` with
   `φ = 0` on `[0, t]`. The series of `φ` at `t*` vanishes at points
   accumulating at `t*` from the left, so its coefficients vanish
   (the identity theorem with accumulating zeros), so `φ = 0` near
   `t*`, so `t* = 1` and `φ (1) = f (x) = 0`.

**Lemmas in build order.** All proposed.

1. `tri_series_swap`: step 1.
2. `mchoose α β` (`Π_i C (α_i, β_i)`); `mpow_plus`: step 2's
   expansion of `(c + h)^α`. `mps_recentre a c b`: the relation "each
   `b_β` is the sum of its series". `mps_recentre_cv`,
   `mps_recentre_bounded`, `mps_recentre_sum`: H1's three parts.
   Test, `n = 1`: `a = (1, 1, 1, …)`, `r = 1`, `c = 1/2` gives
   `b_j = 2^{j+1}`, as `1 / (1 − x)` at `x = 1/2 + h` is
   `2 / (1 − 2 h)`.
3. `real_analytic_at`, `real_analytic_on` (H2);
   `real_analytic_at_sum` (H3); `real_analytic_at_plus`,
   `real_analytic_at_line` (step 3's series for `φ`).
4. `ps_identity_seq`: if `Σ_n d_n tⁿ = F (t)` for `|t| < s`, and
   `F (t_k) = 0` at points `t_k ≠ 0` with `t_k → 0`, then `d_n = 0`
   for all `n` (the real `C_ps_identity`; `ps_identity` is a
   corollary). Landed 2026-11-17 with (d2) as
   `Analysis/PsIdentity.ps_identity_seq` (zeros `u m` with
   `|u m| < s`), with `ps_identity` and `ps_unique`.
   `analytic_identity_interval`: step 3 for `φ`.
   `analytic_identity_convex`: H4.

**Already in Quince.**

- `Combinatorics/Binomial.binomial_theorem`,
  `Combinatorics/BinomialCoefficient.nat_choose`.
- `Analysis/AbsoluteSeries.sum_cv_compare`, `sum_cv_abs`,
  `infinite_sum_tail`; `Analysis/Series.infinite_sum_plus`.
- `Reals/Completeness.completeness` (the least upper bound axiom).
- `Complex/CPsIdentity.C_ps_identity`: the complex model of
  `ps_identity_seq`, with zeros `u n ≠ c` converging to the centre.
  `Complex/CIdentityDisc.identity_disc`: the identity theorem on a
  disc of `C`, by a chain of balls along a segment; its header says
  why it is not on a region.
- `Topology/Connected.IsPreconnected`, `IsConnectedSubset`;
  `Topology/IntervalConnected.IsPathConnected`,
  `path_connected_connected`: what the connected form of H4 would
  use, in a layer above `Analysis/`.

Absent: every declaration of this row; any exchange of two infinite
sums.

**Obstacles.**

- `tri_series_swap` is the only exchange of infinite sums in the three
  rows. Prove it for the triangular shape only, by comparing partial
  sums; a general Fubini theorem for double series is not needed.
- `ExcludedMiddle` and completeness in step 3 (the least upper bound,
  and deciding whether `t* < 1`).
- H2 is a mere existence. H4's conclusion `f x = 0` is a proposition,
  so the truncation can be stripped; a statement that returns a
  radius cannot use H2 and must take the family and radius as data.
- Convexity. State H4 with the hypothesis that the segment from `b`
  to `x` lies in `U`; diamonds and intersections of diamonds satisfy
  it, and nothing else is needed downstream.
- Pitfalls: "Other tactics: truncations, destruct and induction".

**Split.**

1. (e1) The triangular exchange and recentring: lemmas 1–2. S1;
   Gantumur, Lemma 4, pp. 2–3.
2. (e2) Real analytic functions; sums are analytic: lemma 3. S2;
   Lebl, Definition 3.1.1, p. 104.
3. (e3) The identity theorem on a convex open set: lemma 4. S3; Lebl,
   Exercise 3.1.1, p. 105; Gantumur, Theorem 13, p. 7.

(e1) landed 2026-11-17 as `Analysis/TriSeries` (`infinite_sum_sum`,
`infinite_sum_msum`, `tri_series_col_cv`, `tri_series_row_cv`,
`tri_series_swap`), `Analysis/MultiBinomial` (`mchoose`, `mbinom`,
`pow_plus_expand`, `mpow_plus_expand`, `msum_mbinom_high`,
`mbinom_le`) and `Analysis/MultiRecentre` (`rterm`, `mps_recentre`,
`rterm_cv`, `mps_recentre_cv`, `mps_recentre_bounded`,
`mps_recentre_sum`). The bound is stated at any `y ≥ 0` with
`Σ_i (|c_i| + y_i) < r`; the hint's `(s, …, s)` is a case. The test
with `n = 1`, `a = (1, 1, …)`, `c = 1/2` was not run. (e2) starts from
`mps_recentre_cv` and `mps_recentre_sum` (H3), with `mps_bounded` of
`MultiPowerSeries` for the radius.

(e2) landed 2026-11-17 as `Analysis/RealAnalytic`: `expansion_at f p a r`
(the data of H2: `0 < r`, `mps_bounded a r`, and the sums on the
diamond of radius `r`), `real_analytic_at` (its mere existence),
`real_analytic_on`, `diamond`; `expansion_at_recentre` (H3 with the
data, radius `(r − κ) / (n + 1)`), `real_analytic_at_sum`,
`real_analytic_on_diamond`; `expansion_at_const`,
`real_analytic_at_const`, `expansion_at_plus`, `real_analytic_at_plus`;
`expansion_at_line` (for `|t| Σ_i |x_i| < r`,
`Σ_d (mhom a d x) t^d = f (p + t x)`) and `real_analytic_at_line`.
(e3) landed 2026-11-17 as `Analysis/AnalyticIdentity`:
`series_zero_coef`, `inv_INR_bounds`, `coef_zero_left` (zeros on
`[0, m)` kill the coefficients at `m`), `analytic_identity_interval`
(route step 3 for `φ`, with zeros on `[0, ε)`),
`analytic_identity_segment` (H4 with the segment hypothesis) and
`analytic_identity_convex`; `RealAnalytic` gained `line_radius` and
`sum_fin_abs_scal_le`. No `ExcludedMiddle`: `Rlt_trichotomy` decides
the order; `Funext` is a hypothesis.

**Faults in the source.** None found. Gantumur's Definition 12 asks
only that the series (24) converge in a neighbourhood of `c`; that it
converges to `f` there is carried by (24) itself, which is written as
an equation for `f (z)`.

**Checked against.** Gantumur, pp. 2–3, 7 (rendered pages); Lebl, pp. 25,
104–105 (rendered pages). Nothing in this hint was tested by a computation.
The Quince declarations named were found by `git grep` at `1fdfd005`;
nothing was typechecked.
