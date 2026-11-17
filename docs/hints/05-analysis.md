# Hints: 5. Analysis

Hints for three absent original nodes of section 5 of the concept map,
[05-analysis.md](../concept-map/05-analysis.md): the rows "Power series
(c)", "(d)" and "(e)", on power series in several variables.
[README.md](README.md) says what a hint holds. The rows are the
prerequisites of section 28's Cauchy–Kowalevski row, whose hint is in
[28-pde.md](28-pde.md). **The three power series hints were not typechecked.** (A hint for another row says under "Checked against" what was typechecked.) No built tree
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

## Integration (c2)

The source gives no proof to follow, and the proof it points to is in a
form Quince does not have, so this is a full hint, but a short one.

**Statements.**

- F1. Lebl II, Proposition 11.2.11, p. 148: if `f_n : [a, b] → C` are
  Riemann integrable and `{f_n}` converges uniformly to `f : [a, b] → C`,
  then `f` is Riemann integrable.
- F2. The same proposition: `∫_a^b f = lim_{n→∞} ∫_a^b f_n`.

Lebl II does not prove it: p. 149 says the integral of a complex-valued
function is that of its real and imaginary parts and "We leave the
details as an exercise." (Exercise 11.2.7, p. 152). The real case is
Lebl I, Theorem 6.2.4, p. 237, with the same two conclusions for
`f_n : [a, b] → R`, proved there through upper and lower Darboux
integrals.

**Route.**

1. Real values, F1. Quince's `Riemann_integrable` is the Darboux
   criterion (a lower and an upper sum within `ε`), and Quince has no
   upper or lower Darboux integral, so Lebl I's calculation with them is
   replaced by moving sums. If `|f_n − f| ≤ δ` on `[a, b]`, a lower sum
   `s` of `f_n` gives the lower sum `s − δ (b − a)` of `f`, and an upper
   sum `S` of `f_n` gives the upper sum `S + δ (b − a)` of `f` (L1, L2).
2. Given `ε`, take `δ = ε / (4 (b − a + 1))`, an index `n` from the
   uniform convergence at `δ`, and sums of `f_n` with `S − s < ε / 2`.
   The moved sums differ by `S − s + 2 δ (b − a) < ε` (L3). The
   denominator has `+ 1` because Quince allows `a = b`; Lebl I divides by
   `2 (b − a)`. `a ≤ b` comes from `integrable_le` at `f_0`, so L3 takes
   no such hypothesis.
3. Real values, F2: `RiemannInt_cvu` with L3 supplying its hypothesis
   `pf` (L4).
4. Complex values: uniform convergence in `Cmod` gives uniform
   convergence of both parts, by `Rabs_Re_le` and `Rabs_Im_le` (L5, L6);
   F1 is L3 on each part (L7); F2 is L4's limit on each part, joined by
   `C_cv_of_parts` (L8).

**Lemmas in build order.**

L1, L2: sums of `g` moved by `δ (b − a)` are sums of any `f` within `δ` of
`g`. L3: F1 over `R`. L4: F2 over `R` with no integrability hypothesis on
the limit.

```coq
Lemma lower_sum_near (g f : R -> R) (a b s delta : R)
  (h : forall y, a ≤ y -> y ≤ b -> g y - delta ≤ f y)
  : lower_sum g a b s -> lower_sum f a b (s - delta * (b - a)).
Lemma upper_sum_near (g f : R -> R) (a b S delta : R)
  (h : forall y, a ≤ y -> y ≤ b -> f y ≤ g y + delta)
  : upper_sum g a b S -> upper_sum f a b (S + delta * (b - a)).
Theorem Riemann_integrable_cvu (fn : nat -> R -> R) (f : R -> R) (a b : R)
  (h : cvu fn f a b) (pn : forall n, Riemann_integrable (fn n) a b)
  : Riemann_integrable f a b.
Corollary RiemannInt_cvu_limit (fn : nat -> R -> R) (f : R -> R) (a b : R)
  (h : cvu fn f a b) (pn : forall n, Riemann_integrable (fn n) a b)
  : {pf : Riemann_integrable f a b
     & Un_cv (fun n => RiemannInt (fn n) a b (pn n)) (RiemannInt f a b pf)}.
```

L5: uniform convergence of maps `[lo, hi] → C` (proposed shape). L6: its
parts. L7: F1 over `C`. L8: F2 over `C`.

```coq
Definition C_cvu_on (fn : nat -> R -> C) (f : R -> C) (lo hi : R) : Type
  := forall eps : R, 0 < eps
     -> merely {N : nat & forall n x, (N <= n)%nat -> lo ≤ x -> x ≤ hi
                        -> Cmod (fn n x - f x) < eps}.
Lemma C_cvu_on_Re (fn : nat -> R -> C) (f : R -> C) (lo hi : R) (h : C_cvu_on fn f lo hi)
  : cvu (fun n x => Re (fn n x)) (fun x => Re (f x)) lo hi.
Lemma C_cvu_on_Im (fn : nat -> R -> C) (f : R -> C) (lo hi : R) (h : C_cvu_on fn f lo hi)
  : cvu (fun n x => Im (fn n x)) (fun x => Im (f x)) lo hi.
Theorem C_integrable_cvu (fn : nat -> R -> C) (f : R -> C) (a b : R)
  (h : C_cvu_on fn f a b) (pn : forall n, C_integrable (fn n) a b)
  : C_integrable f a b.
Theorem C_RiemannInt_cvu (fn : nat -> R -> C) (f : R -> C) (a b : R)
  (h : C_cvu_on fn f a b) (pn : forall n, C_integrable (fn n) a b)
  (pf : C_integrable f a b)
  : C_cv (fun n => C_RiemannInt (fn n) a b (pn n)) (C_RiemannInt f a b pf).
```

Tests, both with real proofs in a scratch file: the constant sequence
through L3, and `C_cvu_on` at a constant sequence.

```coq
Example Riemann_integrable_cvu_const (f : R -> R) (a b : R) (pf : Riemann_integrable f a b)
  : Riemann_integrable f a b
  := Riemann_integrable_cvu (fun _ => f) f a b (cvu_const f a b) (fun _ => pf).
Example C_cvu_on_const (f : R -> C) (lo hi : R) : C_cvu_on (fun _ => f) f lo hi.
Proof.
  intros eps he. apply tr. exists 0%nat. intros n x _ _ _.
  exact (Rlt_rewrite_l (Cmod_sub_self (f x))^ he).
Qed.
```

L1 was checked by hand on one piece: a lower sum `m (b − a)` with
`m ≤ g` gives `(m − δ)(b − a) = m (b − a) − δ (b − a)` with
`m − δ ≤ g − δ ≤ f`; `δ` may have either sign.

**Already in Quince.**

- `Analysis/IntegralUniform`: `RiemannInt_cvu`, F2 over `R` with the
  limit's integrability `pf` a hypothesis, and `a ≤ b` a hypothesis. The
  row's claim about it is right.
- `Analysis/UniformConvergence`: `cvu`, `cvu_const`.
- `Analysis/Integral`: `Riemann_integrable`, `RiemannInt`, `integrable_le`.
- For L1 and L2: `Analysis/DarbouxPlus`'s `lower_sum_plus` and
  `upper_sum_plus`, applied to `g` and the constant `∓δ`, whose sums are
  `Analysis/DarbouxSums`'s `lower_sum_const` and `upper_sum_one`; then
  `Analysis/DarbouxAlgebra`'s `lower_sum_mono` and `upper_sum_mono`, and
  `DarbouxSums`'s `lower_sum_eq` and `upper_sum_eq` for the value.
- `Complex/CIntegral`: `C_integrable` (a pair of real integrabilities),
  `C_RiemannInt` (built from the two real integrals).
- `Analysis/ComplexModulus`: `Rabs_Re_le`, `Rabs_Im_le`.
  `Analysis/ComplexCauchy`: `C_cv`, `C_cv_of_parts`.
- `Complex/CPowerSeriesCentre`'s `C_cvu` is uniform convergence of maps
  `C → C` on a set of `C`; it is not L5, whose maps are `R → C`.

Quince lacks L1–L8. Nothing else is missing.

**Obstacles.** None classical: no statement here takes `ExcludedMiddle`,
`Funext` or choice. `Analysis/` may not import `Complex/`, so L5–L8 go in
`Complex/`, where `C_integrable` is.

**Split.** One session.

- (c2) as one node: L1–L4 added to `Analysis/IntegralUniform`, L5–L8 in a
  new `Complex/CIntegralUniform`. Locators: Lebl II, Proposition 11.2.11,
  p. 148, and Exercise 11.2.7, p. 152; Lebl I, Theorem 6.2.4, p. 237.

**Checked against.** Lebl II, version 6.3, p. 148 (rendered pages), pp. 149,
152 (page text); Lebl I, version 6.3, p. 237 (rendered pages). The Quince
declarations named were found by `git grep` at `2c4ebfcd`, and the
statements typecheck there, with their proofs `Admitted` unless the hint
says a proof compiled, in a scratch file outside the repository.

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

## Bolzano–Weierstrass (b)

A full hint: the exercises have no proofs. Lebl I proves F2 for `lim sup`
in full (pp. 75–76), and step 6 follows that proof with Quince's search
in place of its induction.

**Statements.** All from Lebl I, for a bounded real sequence `{x_n}`.

- F1. Definition 2.3.1, p. 73: `a_n := sup {x_k : k ≥ n}`,
  `b_n := inf {x_k : k ≥ n}`, `lim sup x_n := lim a_n`,
  `lim inf x_n := lim b_n`. Proposition 2.3.2, p. 73: (i) `{a_n}` is
  bounded and decreasing, `{b_n}` bounded and increasing; (ii)
  `lim sup x_n = inf {a_n}` and `lim inf x_n = sup {b_n}`; (iii)
  `lim inf x_n ≤ lim sup x_n`.
- F2. Theorem 2.3.4, p. 75: some subsequence converges to `lim sup x_n`,
  and some, perhaps different, subsequence converges to `lim inf x_n`.
- F3. Exercise 2.3.6, p. 81: if `x_n ≤ y_n` for all `n`, then
  `lim sup x_n ≤ lim sup y_n` and `lim inf x_n ≤ lim inf y_n`.
- F4. Exercise 2.3.7, p. 81: a) `{x_n + y_n}` is bounded; b)
  `lim inf x_n + lim inf y_n ≤ lim inf (x_n + y_n)`; c) some explicit
  pair makes b) strict.
- F5. Exercise 2.3.8, p. 81: a)
  `lim sup x_n + lim sup y_n ≥ lim sup (x_n + y_n)`; b) some explicit pair
  makes a) strict.

The forms below depart from Lebl I in two ways. Sequences are indexed from
`0`. And `lim sup` is defined as `inf {a_n}`, Proposition 2.3.2 (ii), not
as `lim a_n`: the infimum exists with no `ExcludedMiddle`, while the
limit of the decreasing sequence `a_n` is `growing_cv`, which takes it.
L19 states that the two agree.

**Route.**

1. Bounded sequences. `seq_bounded u` is the mere existence of `M` with
   `|u n| ≤ M` (L1); negation and sums keep it (L2, which has F4 a).
2. Tail suprema. `sup_tail u hb n` is `completeness` applied to
   `EUn (fun k => u (n + k))`, the terms of the tail (L3, L4). Its two
   uses are L5: every later term is below it, and it is below every bound
   of the later terms. It decreases (L6, F1 (i)).
3. Infima by negation: `inf_tail u = − sup_tail (− u)` (L7), `lim sup`
   as the tail infimum at `0` of `sup_tail u` (L8), and
   `liminf u = − limsup (− u)`. So every statement about `lim inf` is the
   one about `lim sup` at `− u`, and only the `lim sup` half is proved by
   hand.
4. The order facts need no `ExcludedMiddle`. `limsup u` is below every
   `sup_tail u n` and above every lower bound of them (L9). From these:
   `limsup u ≤ c` when `u k ≤ c` from some index on, and `c ≤ limsup u`
   when `c ≤ u k` for some `k` beyond every index (L10); F1 (iii), since
   `inf_tail u n ≤ u (max n m) ≤ sup_tail u m` (L11); F3, since
   `sup_tail x n ≤ sup_tail y n` (L12).
5. F5 a) and F4 b), also with no `ExcludedMiddle`. First
   `sup_tail (x + y) n ≤ sup_tail x n + sup_tail y n` (L13). Then for all
   `n` and `m`, with `p = max n m`,
   `limsup (x + y) ≤ sup_tail x p + sup_tail y p ≤ sup_tail x n + sup_tail y m`;
   so `limsup (x + y) − sup_tail y m` is below every `sup_tail x n`,
   hence below `limsup x`, and then `limsup (x + y) − limsup x` is below
   every `sup_tail y m` (L14). F4 b) is L14 at `− x` and `− y`. This
   departs from Lebl I's hint to Exercise 2.3.7, which goes through two
   convergent subsequences and so through F2; the route here does not.
6. F5 b) and F4 c): `x n = (−1)ⁿ` and `y n = (−1)ⁿ⁺¹`. Every tail of `x`
   contains an even index and all terms are at most `1`, so
   `sup_tail x n = 1` and `limsup x = 1`; the same for `y`; `x + y = 0`
   has `limsup 0 = 0 < 2` (L15, L16). The `lim inf` case is the mirror
   image, `− 2 < 0`. No `ExcludedMiddle`.
7. F1's limits, under `ExcludedMiddle`: `− sup_tail u` grows and is
   bounded, so `growing_cv` gives it a limit, and that limit is the
   supremum of its terms, which is `− limsup u` (L19). With `lub_approx`
   in place of `growing_cv`: below any `c > limsup u` the terms stay
   from some index on, and above any `c < limsup u` there are terms
   beyond every index (L20).
8. F2, under `ExcludedMiddle`. L20 says `limsup u` is a cluster point of
   the sequence in the sense of `Topology/SeqCompact`'s `is_cluster`
   (L21). `cluster_subseq` then gives the subsequence, with indices
   `close_index`, increasing by `close_index_increasing`; `Un_cv_iff`
   turns its `is_lim` into `Un_cv` (L22). This is Lebl I's proof,
   pp. 75–76, whose inductive choice of `n_k` with
   `a_(n_(k−1)+1) − x_m < 1/k` is `close_index`'s search for the least
   index within `1 / (k + 1)`. `lim inf` is L22 at `− u` (L23).

**Lemmas in build order.**

L1, L2: bounded sequences, their negations and sums. L3: a tail is
bounded above.

```coq
Definition seq_bounded (u : nat -> R) : Type := merely {M : R & forall n, Rabs (u n) ≤ M}.
Lemma seq_bounded_opp (u : nat -> R) : seq_bounded u -> seq_bounded (fun n => - u n).
Lemma seq_bounded_plus (x y : nat -> R)
  : seq_bounded x -> seq_bounded y -> seq_bounded (fun n => x n + y n).
Lemma seq_bounded_tail (u : nat -> R) (hb : seq_bounded u) (n : nat)
  : bound (EUn (fun k => u (n + k)%nat)).
```

L4: `a_n`. L5: its two uses. L6: it decreases and is bounded.

```coq
Definition sup_tail (u : nat -> R) (hb : seq_bounded u) (n : nat) : R
  := (completeness (EUn (fun k => u (n + k)%nat)) (seq_bounded_tail u hb n)
        (tr (u (n + 0)%nat; tr (0%nat; idpath)))).1.
Lemma sup_tail_lub (u : nat -> R) (hb : seq_bounded u) (n : nat)
  : is_lub (EUn (fun k => u (n + k)%nat)) (sup_tail u hb n).
Lemma sup_tail_ge (u : nat -> R) (hb : seq_bounded u) (n k : nat)
  : (n <= k)%nat -> u k ≤ sup_tail u hb n.
Lemma sup_tail_le (u : nat -> R) (hb : seq_bounded u) (n : nat) (c : R)
  : (forall k, (n <= k)%nat -> u k ≤ c) -> sup_tail u hb n ≤ c.
Lemma sup_tail_decreasing (u : nat -> R) (hb : seq_bounded u) : Un_decreasing (sup_tail u hb).
Lemma sup_tail_bounded (u : nat -> R) (hb : seq_bounded u) : seq_bounded (sup_tail u hb).
```

L7: `b_n`, by negation, with the mirror images of L5 and L6.

```coq
Definition inf_tail (u : nat -> R) (hb : seq_bounded u) (n : nat) : R
  := - sup_tail (fun k => - u k) (seq_bounded_opp u hb) n.
Lemma inf_tail_le (u : nat -> R) (hb : seq_bounded u) (n k : nat)
  : (n <= k)%nat -> inf_tail u hb n ≤ u k.
Lemma inf_tail_ge (u : nat -> R) (hb : seq_bounded u) (n : nat) (c : R)
  : (forall k, (n <= k)%nat -> c ≤ u k) -> c ≤ inf_tail u hb n.
Lemma inf_tail_growing (u : nat -> R) (hb : seq_bounded u) : Un_growing (inf_tail u hb).
Lemma inf_tail_bounded (u : nat -> R) (hb : seq_bounded u) : seq_bounded (inf_tail u hb).
```

L8: `lim sup x_n = inf {a_n}` and `lim inf x_n = − lim sup (− x_n)`. The
value does not depend on the proof of boundedness, because `seq_bounded`
is a proposition.

```coq
Definition limsup (u : nat -> R) (hb : seq_bounded u) : R
  := inf_tail (sup_tail u hb) (sup_tail_bounded u hb) 0.
Definition liminf (u : nat -> R) (hb : seq_bounded u) : R
  := - limsup (fun n => - u n) (seq_bounded_opp u hb).
Example limsup_indep (u : nat -> R) (h1 h2 : seq_bounded u) : limsup u h1 = limsup u h2
  := ap (limsup u) (path_ishprop h1 h2).
```

L9: `limsup` is the greatest lower bound of the `a_n`, `liminf` the least
upper bound of the `b_n` (F1 (ii)). L10: the two bounds that need no
`ExcludedMiddle`. L11: F1 (iii).

```coq
Lemma limsup_le_sup_tail (u : nat -> R) (hb : seq_bounded u) (n : nat)
  : limsup u hb ≤ sup_tail u hb n.
Lemma limsup_ge (u : nat -> R) (hb : seq_bounded u) (c : R)
  : (forall n, c ≤ sup_tail u hb n) -> c ≤ limsup u hb.
Lemma inf_tail_le_liminf (u : nat -> R) (hb : seq_bounded u) (n : nat)
  : inf_tail u hb n ≤ liminf u hb.
Lemma liminf_le (u : nat -> R) (hb : seq_bounded u) (c : R)
  : (forall n, inf_tail u hb n ≤ c) -> liminf u hb ≤ c.
Lemma limsup_le_of_eventually (u : nat -> R) (hb : seq_bounded u) (c : R)
  : merely {N : nat & forall k, (N <= k)%nat -> u k ≤ c} -> limsup u hb ≤ c.
Lemma limsup_ge_of_infinitely (u : nat -> R) (hb : seq_bounded u) (c : R)
  : (forall N : nat, merely {k : nat & ((N <= k)%nat * (c ≤ u k))%type}) -> c ≤ limsup u hb.
Theorem liminf_le_limsup (u : nat -> R) (hb : seq_bounded u) : liminf u hb ≤ limsup u hb.
```

L12: F3. L13: the tail suprema of a sum. L14: F5 a) and F4 b).

```coq
Theorem limsup_mono (x y : nat -> R) (hx : seq_bounded x) (hy : seq_bounded y)
  (h : forall n, x n ≤ y n) : limsup x hx ≤ limsup y hy.
Theorem liminf_mono (x y : nat -> R) (hx : seq_bounded x) (hy : seq_bounded y)
  (h : forall n, x n ≤ y n) : liminf x hx ≤ liminf y hy.
Lemma sup_tail_plus (x y : nat -> R) (hx : seq_bounded x) (hy : seq_bounded y)
  (hxy : seq_bounded (fun n => x n + y n)) (n : nat)
  : sup_tail (fun n => x n + y n) hxy n ≤ sup_tail x hx n + sup_tail y hy n.
Theorem limsup_plus_le (x y : nat -> R) (hx : seq_bounded x) (hy : seq_bounded y)
  (hxy : seq_bounded (fun n => x n + y n))
  : limsup (fun n => x n + y n) hxy ≤ limsup x hx + limsup y hy.
Theorem liminf_plus_ge (x y : nat -> R) (hx : seq_bounded x) (hy : seq_bounded y)
  (hxy : seq_bounded (fun n => x n + y n))
  : liminf x hx + liminf y hy ≤ liminf (fun n => x n + y n) hxy.
```

L15: values, at a constant and at `(−1)ⁿ`. L16: F5 b) and F4 c).

```coq
Lemma limsup_const (c : R) (hb : seq_bounded (fun _ => c)) : limsup (fun _ => c) hb = c.
Lemma liminf_const (c : R) (hb : seq_bounded (fun _ => c)) : liminf (fun _ => c) hb = c.
Lemma limsup_alternating (hb : seq_bounded (fun n => pow (- (1 : R)) n))
  : limsup (fun n => pow (- (1 : R)) n) hb = 1.
Lemma liminf_alternating (hb : seq_bounded (fun n => pow (- (1 : R)) n))
  : liminf (fun n => pow (- (1 : R)) n) hb = - (1 : R).
Theorem limsup_plus_strict
  (hx : seq_bounded (fun n => pow (- (1 : R)) n))
  (hy : seq_bounded (fun n => pow (- (1 : R)) (S n)))
  (hxy : seq_bounded (fun n => pow (- (1 : R)) n + pow (- (1 : R)) (S n)))
  : limsup (fun n => pow (- (1 : R)) n + pow (- (1 : R)) (S n)) hxy
    < limsup (fun n => pow (- (1 : R)) n) hx + limsup (fun n => pow (- (1 : R)) (S n)) hy.
Theorem liminf_plus_strict
  (hx : seq_bounded (fun n => pow (- (1 : R)) n))
  (hy : seq_bounded (fun n => pow (- (1 : R)) (S n)))
  (hxy : seq_bounded (fun n => pow (- (1 : R)) n + pow (- (1 : R)) (S n)))
  : liminf (fun n => pow (- (1 : R)) n) hx + liminf (fun n => pow (- (1 : R)) (S n)) hy
    < liminf (fun n => pow (- (1 : R)) n + pow (- (1 : R)) (S n)) hxy.
```

L17, not asked by the row and with no `ExcludedMiddle`: a convergent
sequence has its limit as `lim sup` (one direction of Lebl I,
Proposition 2.3.5, p. 76), by L10 at `l + ε` and at `l − ε`.

```coq
Theorem limsup_of_cv (u : nat -> R) (hb : seq_bounded u) (l : R) : Un_cv u l -> limsup u hb = l.
```

L18 is the test, with a real proof in a scratch file: a tail's supremum
is at least its first term.

```coq
Example sup_tail_ge_self (u : nat -> R) (hb : seq_bounded u) (n : nat) : u n ≤ sup_tail u hb n.
Proof.
  refine (fst (sup_tail_lub u hb n) (u n) (tr (0%nat; _))).
  exact (ap u (nat_add_zero_r n)^).
Qed.
```

L19, L20, in a section with `` `{ExcludedMiddle} ``. L19: F1's limits.
L20: `lim sup` approached from both sides.

```coq
Theorem sup_tail_cv (u : nat -> R) (hb : seq_bounded u) : Un_cv (sup_tail u hb) (limsup u hb).
Theorem inf_tail_cv (u : nat -> R) (hb : seq_bounded u) : Un_cv (inf_tail u hb) (liminf u hb).
Lemma limsup_eventually_lt (u : nat -> R) (hb : seq_bounded u) (c : R)
  : limsup u hb < c -> merely {N : nat & forall k, (N <= k)%nat -> u k < c}.
Lemma limsup_infinitely_gt (u : nat -> R) (hb : seq_bounded u) (c : R)
  : c < limsup u hb -> forall N : nat, merely {k : nat & ((N <= k)%nat * (c < u k))%type}.
```

L21–L23, in `Topology/`, each with `` `{ExcludedMiddle} ``. L21:
`lim sup` is a cluster point of the sequence. L22, L23: F2, in the shape
of `bolzano_weierstrass`.

```coq
Lemma limsup_is_cluster `{ExcludedMiddle} (u : nat -> R) (hb : seq_bounded u)
  : is_cluster Rdist u (limsup u hb).
Theorem limsup_subseq `{ExcludedMiddle} (u : nat -> R) (hb : seq_bounded u)
  : {φ : nat -> nat & (increasing_index φ * Un_cv (fun k => u (φ k)) (limsup u hb))%type}.
Theorem liminf_subseq `{ExcludedMiddle} (u : nat -> R) (hb : seq_bounded u)
  : {φ : nat -> nat & (increasing_index φ * Un_cv (fun k => u (φ k)) (liminf u hb))%type}.
```

The strict examples were checked by hand: `(−1)ⁿ + (−1)ⁿ⁺¹ = 0`, the two
`lim sup` are `1` and the two `lim inf` are `−1`, so the inequalities read
`0 < 2` and `−2 < 0`.

**Already in Quince.**

- `Reals/Completeness`: `completeness`, `is_lub`, `bound`.
  `Hierarchy/CompleteField`: `is_lub_pred_unique`.
- `Analysis/MonotoneConvergence`: `EUn` (the terms of a sequence, as a
  predicate), `Un_growing`, `Un_decreasing`, `Un_decreasing_le`,
  `growing_cv` (under `ExcludedMiddle`).
- `Analysis/BolzanoWeierstrass`: `bound_EUn_abs`, which is L3 for a
  given `M`; `bolzano_weierstrass`, whose conclusion L22 sharpens.
- `Analysis/IntervalCover`: `lub_approx` (under `ExcludedMiddle`), for
  L20.
- `Analysis/MonotoneSubsequence`: `increasing_index`.
  `Analysis/LimitAlgebra`: `CV_opp`.
- `Topology/SeqCompact`: `is_cluster`, `close_index`,
  `close_index_increasing`, `cluster_subseq`. `Topology/RealMetric`:
  `ismetric_Rdist`, `Un_cv_iff`.
- `Measure/ExtendedSupSet`'s `liminf_e` is on the extended non-negative
  reals and in a layer above `Analysis/`; it is not this row's `liminf`,
  as the row says.

Quince lacks all of L1–L23. `git grep` at `2c4ebfcd` finds no real
`limsup`, `liminf`, `sup_tail` or `seq_bounded`; the names `limsup_event`
(`Probability/BorelCantelli`) and `liminf_e` do not clash.

**Obstacles.**

- `ExcludedMiddle` enters at L19 (through `growing_cv`) and at L20
  (through `lub_approx`), and so at L21–L23. L1–L18 take none: F1 (ii)
  and (iii), F3, F4 and F5 are all free of it. Do not put the whole file
  under one `Context` with `ExcludedMiddle`; give L19 and L20 the
  hypothesis themselves, as `Analysis/Radius` does for `radius_inside`.
- No choice of subsequence enters. `close_index` picks the least index
  that passes a decidable test (`Rle_lt_dec` on the distance), so L22
  returns the subsequence as data, as `bolzano_weierstrass` does.
- A constructive form of F2 without `ExcludedMiddle` is L10 read
  backwards: only "not eventually below" and "not eventually without"
  hold. The step from there to an index is the same one that
  `growing_cv` takes `ExcludedMiddle` for. `docs/standards/proofs.md`
  notes that `R`'s decidable order already implies the limited principle
  of omniscience, which is the strength needed here; Quince's files keep
  the `ExcludedMiddle` hypothesis all the same, and so should this row.
- Layers. `Analysis/` may not import `Topology/`, so L21–L23 go in
  `Topology/`, where `cluster_subseq` is. Re-running the search inside
  `Analysis/` would copy `close_index`.
- `sup_tail` and `limsup` carry the proof `hb`. Statements that relate
  two sequences take one proof for each, as L12–L14 do, so that a caller
  can pass whatever proof it has; `limsup_indep` moves between proofs.
- Section 18's row "Asymptotic notation (a2)" and section 30's row "Real
  asymptotics" speak of `lim sup` of sequences that need not be bounded.
  This row is the bounded case only, as Lebl I's Definition 2.3.1 is.

**Split.**

- (b1) the definitions and the order: L1–L12, L17, L18, in a new
  `Analysis/LimSup`. Lebl I, Definition 2.3.1 and Proposition 2.3.2,
  p. 73; Exercise 2.3.6, p. 81.
- (b2) sums and the strict examples: L13–L16, in a new
  `Analysis/LimSupSum`. Lebl I, Exercises 2.3.7 and 2.3.8, p. 81.
- (b3) limits and subsequences, under `ExcludedMiddle`: L19 and L20 in
  `Analysis/LimSup` or a new `Analysis/LimSupLimit`, L21–L23 in a new
  `Topology/LimSupSubsequence`. Lebl I, Definition 2.3.1, p. 73, and
  Theorem 2.3.4, pp. 75–76.

(b1) and (b2) fit one session together; (b3) is a second.

**Checked against.** Lebl I, version 6.3, pp. 73, 75–76, 81 (rendered
pages), p. 76 (page text). The Quince declarations named were found by `git
grep` at `2c4ebfcd`, and the statements typecheck there, with their proofs
`Admitted` unless the hint says a proof compiled, in a scratch file outside
the repository.

## Bolzano–Weierstrass (c)

A full hint, short: the source is an exercise.

**Statements.**

- F1. Lebl I, Exercise 2.3.9, p. 81, the definition: for `S ⊂ R`, a point
  `x ∈ R` is a cluster point of `S` if for every `ε > 0` the set
  `(x − ε, x + ε) ∩ S \ {x}` is not empty.
- F2. The same exercise, the theorem: a bounded infinite set `S ⊂ R` has
  at least one cluster point.

**Route.**

1. The definition, L1, with "not empty" as a mere existence.
2. Read "infinite" as: some sequence `x : nat → R` of points of `S` is
   injective. This is the exercise's own reduction (its hint ends with a
   sequence of distinct numbers in `S`), and it is the content of
   `OrderTheory/Injection`'s `infinite`.
3. `bolzano_weierstrass` gives an increasing `φ` and a limit `l` of
   `x ∘ φ`.
4. `l` is a cluster point (L2). Given `ε`, take `N` with
   `|x (φ k) − l| < ε` for `k ≥ N`. The points `x (φ N)` and
   `x (φ (N + 1))` differ, because `φ N < φ (N + 1)` and `x` is
   injective, so at most one is `l`. Decide `x (φ N) = l` with
   `R_decpaths` and take the other one in that case.
5. F2 is steps 3 and 4 (L3); L4 is the same from a mere sequence.

**Lemmas in build order.**

L1: F1. L2: step 4. L3: F2. L4: F2 from a merely given sequence; its
two-line proof is in a scratch file.

```coq
Definition is_cluster_point (S : R -> HProp) (x : R) : Type
  := forall eps : R, 0 < eps
     -> merely {y : R & (S y * (y <> x) * (Rdist y x < eps))%type}.
Lemma cluster_point_of_subseq (S : R -> HProp) (x : nat -> R) (hx : forall n, S (x n))
  (inj : IsInjective x) (φ : nat -> nat) (hφ : increasing_index φ) (l : R)
  (hl : Un_cv (fun k => x (φ k)) l)
  : is_cluster_point S l.
Theorem bounded_infinite_cluster_point `{Funext} `{ExcludedMiddle} (S : R -> HProp) (M : R)
  (hb : forall y, S y -> Rabs y ≤ M) (x : nat -> R) (hx : forall n, S (x n))
  (inj : IsInjective x)
  : {l : R & is_cluster_point S l}.
Corollary bounded_infinite_cluster_point_merely `{Funext} `{ExcludedMiddle} (S : R -> HProp)
  (M : R) (hb : forall y, S y -> Rabs y ≤ M)
  (hi : merely {x : nat -> R & ((forall n, S (x n)) * IsInjective x)%type})
  : merely {l : R & is_cluster_point S l}.
```

The test is the exercise's own example, `S = {1/n}` with cluster point
`0`, which is not in `S`. Its proof is real and takes no
`ExcludedMiddle`.

```coq
Example cluster_point_inv_nat
  : is_cluster_point (fun y => Build_HProp (merely {n : nat & y = / INR (S n)})) 0.
Proof.
  intros eps he. refine (Trunc_functor (-1) _ (archimedes_inv eps he)). intros [n hn].
  pose proof (Rinv_INR_S_pos n) as p.
  refine (/ INR (S n); (tr (n; idpath), fun e => Rlt_irrefl 0 (Rlt_rewrite_r e p), _)).
  unfold Rdist.
  assert (e0 : / INR (S n) - 0 = / INR (S n)) by cring_paths.
  rewrite e0, (Rabs_pos_eq _ (Rlt_le_incl _ _ p)). exact hn.
Qed.
```

**Already in Quince.**

- `Analysis/BolzanoWeierstrass`: `bolzano_weierstrass`, which takes
  `Funext` and `ExcludedMiddle` and the bound as
  `forall n, Rabs (u n) ≤ M`.
- `Analysis/MonotoneSubsequence`: `increasing_index`,
  `increasing_index_lt`.
- `Reals/Order`: `R_decpaths`. `Reals/Archimedean`: `archimedes_inv`.
  `Reals/Dist`: `Rdist`.
- `Topology/ClosedLimit`: `Rinv_INR_S_pos`, used by the test only. It is
  above `Analysis/`; a file in `Analysis/` uses `Rinv_pos` and
  `INR_S_pos` of `Reals/Inequalities` instead.
- `Topology/SeqCompact`'s `is_cluster` is the cluster point of a
  sequence, a different notion: a constant sequence has one, a one-point
  set has none. Hence the name `is_cluster_point` for sets.
- `OrderTheory/Injection`'s `infinite X` is `Injection nat X`. The layer
  table does not let `Analysis/` import `OrderTheory/`, so L3 states the
  injective sequence directly, with Coq-HoTT's `IsInjective`.

Quince lacks L1–L4. The prerequisite row "Bolzano–Weierstrass" is present.

**Obstacles.**

- `ExcludedMiddle` and `Funext` enter only through
  `bolzano_weierstrass`. L1 and L2 take neither.
- Choice. The exercise's hint says "If S is infinite, then S contains a
  countably infinite subset." Passing from "`S` is not finite" to an
  injective sequence needs a choice principle on top of
  `ExcludedMiddle`; countable choice is enough (from memory, not checked
  in a source). L3 avoids it by taking the sequence as its hypothesis,
  and L4 by taking it merely. A statement from "not finite" would be a
  separate lemma under `Hierarchy/DependentChoice`'s
  `HasDependentChoice` or `Hierarchy/Projective`'s `HasTrChoice 0 nat`;
  the row does not ask for it.
- L3 returns the cluster point as data, because `bolzano_weierstrass`
  does; L4's conclusion is a mere existence, because its sequence is.

**Split.** One session.

- (c) as one node: L1–L4 and the test, in a new `Analysis/ClusterPoint`.
  Lebl I, Exercise 2.3.9, p. 81.

**Checked against.** Lebl I, version 6.3, p. 81 (rendered pages). The Quince
declarations named were found by `git grep` at `2c4ebfcd`, and the
statements typecheck there, with their proofs `Admitted` unless the hint
says a proof compiled, in a scratch file outside the repository.

## Heine–Borel (b)

A full hint: the source says of its four claims "The proofs of the
statements above are either trivial or are relegated to the exercises
below." (Lebl I, p. 285).

**Statements.**

- F0. Lebl I, Example 7.1.7, p. 259: the discrete metric on a set `X` is
  `d (x, y) := 1` if `x ≠ y` and `0` if `x = y`. Exercise 7.1.1, p. 261,
  asks that it be a metric.
- F1. Example 7.4.15, p. 285, for `(X, d)` discrete and `X` infinite: (i)
  `(X, d)` is a complete metric space; (ii) every subset `K ⊂ X` is
  closed and bounded; (iii) a subset `K ⊂ X` is compact if and only if it
  is finite. Its (iv), on the Lebesgue covering lemma, is not in the row.
- F2. Exercise 7.4.3, p. 285: for `(X, d)` discrete, a) `X` is complete;
  b) `X` is compact if and only if `X` is finite.
- F3. Exercise 7.4.1, p. 285, used for (iii): a finite subset of a metric
  space is compact.

Complete and compact are Definitions 7.4.3, p. 279, and 7.4.7, p. 280.

**Route.**

1. The metric needs equality on `X` decidable, to choose between `0` and
   `1`: `discrete_dist x y := if dec (x = y) then 0 else 1` over
   `` `{DecidablePaths X} `` (L1). Two facts carry every proof:
   `d x y ≤ 1`, and `d x y < 1` gives `x = y` (L2). The metric laws are
   case splits on the three equalities (L3).
2. F1 (ii). The ball of radius `1` about `x` is `{x}`, so by
   `open_metric_iff` every subset is open, and every subset is closed
   because its complement is open (L4). Every subset lies in the ball of
   radius `2` about any point, the shape of `compact_bounded` (L4).
3. F1 (i), F2 a). A Cauchy sequence at `ε = 1` is constant from some
   index `N` on, by L2 (L5); it converges to `u N`, by
   `is_lim_sequence_metric_iff` (L6).
4. F1 (iii), left to right. `compact_totally_bounded` at `ε = 1` gives a
   list `l` of points of `K` such that each point of `K` is within `1`
   of a member of `l`, hence, by L2, is a member (L7).
5. F3 and F1 (iii), right to left. In any space the members of a list
   form a compact subset: induction on the list with `compact_bot`,
   `compact_point` and `compact_join`, then `compact_ext` (L8).
   `compact_ext` again moves from the list to `K` (L9).
6. F2 b), the half the row names: an infinite `X` is not compact. If it
   were, L7 would give a list holding every point. An injective sequence
   has `length l + 1` distinct terms in that list, which is impossible.
   One way to say so with what Quince has: the list makes `X`
   Kuratowski-finite, `finite_iskfinite_dec` makes it `Finite`, and
   `leq_inj_finite` applied to the first `fcard X + 1` terms of the
   sequence gives `fcard X + 1 ≤ fcard X` (L10).

**Lemmas in build order.**

L8 is stated first because it is about any space.

```coq
Lemma compact_inlist {X : Type} `{Open X} (l : list X)
  : IsCompact (fun x => Build_HProp (merely (InList x l))).
```

The rest is in a section with
``Context {X : Type} `{DecidablePaths X}``. L1–L3: the metric.

```coq
Definition discrete_dist (x y : X) : R := if dec (x = y) then 0 else 1.
Lemma discrete_dist_le_1 (x y : X) : discrete_dist x y ≤ 1.
Lemma discrete_dist_lt_1 (x y : X) : discrete_dist x y < 1 -> x = y.
Global Instance ismetric_discrete_dist : IsMetric discrete_dist.
```

After `#[local] Instance open_discrete_dist : Open X := open_metric discrete_dist.`,
L4: F1 (ii). L5, L6: F1 (i).

```coq
Lemma is_open_discrete (U : X -> HProp) : is_open U.
Lemma closed_discrete `{Funext} (K : X -> HProp) : closed K.
Lemma bounded_discrete (K : X -> HProp) (x0 : X) : subset K (ball discrete_dist x0 2).
Lemma cauchy_discrete_const (u : nat -> X) (c : IsCauchy discrete_dist u)
  : merely {N : nat & forall n, (N <= n)%nat -> u n = u N}.
Global Instance iscomplete_discrete_dist : IsComplete discrete_dist.
```

L7, L9: F1 (iii). L10: F2 b) for an infinite `X`.

```coq
Theorem compact_discrete_listed (K : X -> HProp) (cK : IsCompact K)
  : merely {l : list X & forall x, K x <-> merely (InList x l)}.
Theorem compact_discrete_iff (K : X -> HProp)
  : IsCompact K <-> merely {l : list X & forall x, K x <-> merely (InList x l)}.
Theorem not_compact_discrete_infinite (x : nat -> X) (inj : IsInjective x)
  : ~ IsCompact (⊤ : X -> HProp).
```

The test computes, since `Bool`'s `dec` does:

```coq
Example discrete_dist_bool : (discrete_dist true false = 1) * (discrete_dist true true = 0)
  := (idpath, idpath).
```

L7 was checked by hand on `X = Bool`, `K = ⊤`: the list `[true, false]`
holds every point. `Compact`'s `compact_bool` says `⊤` is compact for
`open_discrete Bool`, which by L4 has the same open sets as the metric.

**Already in Quince.**

- `Topology/Metric`: `IsMetric`, `ball`, `open_metric`,
  `open_metric_iff`, `open_ball`.
- `Topology/Compact`: `IsCompact`, `closed` (which takes `Funext`),
  `compact_bot`, `compact_point`, `compact_join`, `compact_bool`.
  `Topology/CompactBox`: `compact_ext`.
- `Topology/CompactMetric`: `IsTotallyBounded`,
  `compact_totally_bounded`, `inlist_map_pr1`.
- `Topology/MetricCompact`: `compact_bounded`, `compact_closed`.
- `Topology/CompleteMetric`: `IsCauchy`, `IsComplete`.
  `Topology/MetricLimit`: `is_lim_sequence_metric_iff`.
- `Combinatorics/KFiniteTypes`: `IsKFinite`.
  `Combinatorics/KFiniteDecidable`: `finite_iskfinite_dec`.
  `Combinatorics/FiniteInjSurj`: `leq_inj_finite`.
- `Topology/Space`'s `open_discrete` is the discrete topology, with no
  metric. L4 shows that `open_metric discrete_dist` has the same open
  sets.

Quince lacks L1–L10. `git grep` at `2c4ebfcd` finds no discrete metric
and no lemma that the members of a list are compact. The prerequisite
row "Heine–Borel in `R`ⁿ" is present, and nothing here uses it.

**Obstacles.**

- No statement here takes `ExcludedMiddle` or choice; `closed_discrete`
  takes `Funext` because `closed` does. The classical content is in the
  hypothesis `DecidablePaths X`: without it `discrete_dist` cannot be
  defined. Under `ExcludedMiddle` every set has it; the hint keeps the
  class so that `nat`, `Bool` and `R` (`R_decpaths`) are instances with
  no axiom.
- "Finite" is stated as "the members of a list": `K x` exactly when `x`
  is merely in `l`. This is the form that `compact_totally_bounded`
  produces and that L8 consumes. For a subset `K` with `K x` not
  decidable, a list that merely contains `K` is weaker and does not give
  compactness, so L9 is stated with the two-way condition.
- "Infinite" is an injective sequence, as in "Bolzano–Weierstrass (c)";
  `Topology/` may not import `OrderTheory/`, where `infinite` is.
- Lebl's (ii) says every subset is bounded; Quince has no general
  "bounded subset of a metric space", so L4 gives the ball, the shape in
  which `compact_bounded` states it.
- The row sits beside "Heine–Borel in `R`ⁿ" as its counterexample: L4
  and L10 together say a closed bounded subset need not be compact.

**Split.** One session.

- (b) as one node: L1–L10 and the test, in a new
  `Topology/DiscreteMetric`. Lebl I, Example 7.1.7, p. 259; Example
  7.4.15 and Exercises 7.4.1 and 7.4.3, p. 285.

**Checked against.** Lebl I, version 6.3, pp. 259, 261, 279–280 (page text),
p. 285 (rendered pages). The Quince declarations named were found by `git
grep` at `2c4ebfcd`, and the statements typecheck there, with their proofs
`Admitted` unless the hint says a proof compiled, in a scratch file outside
the repository.

## Complex numbers (a2)

A full hint: the source leaves the proof to its Exercise 7.5.11 (Beck,
p. 103; the exercise is on p. 115).

**Statements.** Beck, Proposition 7.1.10, p. 103:

- F1. (a) For any polynomial `p (n)` with complex coefficients and any
  `c ∈ C` with `|c| > 1`, `lim_{n→∞} p (n) / cⁿ = 0`.
- F2. (b) For any `c ∈ C`, `lim_{n→∞} cⁿ / n! = 0`.

**Route.**

1. The real monomial, `nᵏ / rⁿ → 0` for `r > 1` (L1). Quince has it in
   continuous form: `poly_exp_decay` at `λ = ln r` gives `B` with
   `xᵏ exp (− λ x) < ε` for `x ≥ B`. Put `x = INR n`, with `n` beyond a
   natural number above `B` (`archimedes`), and rewrite
   `exp (− (ln r · n)) = 1 / rⁿ` by `exp_Ropp`, `exp_nat_mult` and
   `exp_ln`. `0 < ln r` is `ln_increasing` at `1 < r` with `ln_1`.
2. Moduli. A complex sequence whose moduli tend to `0` tends to `0`
   (L2). So the complex monomial `nᵏ / cⁿ` tends to `0`, since its
   modulus is `nᵏ / |c|ⁿ` by `Cmod_mult`, `Cmod_inv`, `Cmod_npow` and
   `Cmod_C_of_R` (L3).
3. F1 on a coefficient list, by induction on the list with a spare
   power `nᵏ`, as `rpoly_exp_decay` does for the reals:
   `nᵏ (a + n q (n)) / cⁿ = a · nᵏ / cⁿ + nᵏ⁺¹ q (n) / cⁿ`, the first by
   L3 and `C_cv_scal`, the second by the induction hypothesis at `k + 1`,
   joined by `C_cv_plus` (L4). `leval idmap z p` is Horner evaluation,
   so the step is its definition.
4. F1 on `poly`, by `Quotient_ind_hprop` to a list and L4 at `k = 0`, as
   `poly_dominant` does (L5).
5. F2. `Cexp_abs c` says the moduli of the terms `cⁿ / n!` of the
   exponential series are summable, so they tend to `0`
   (`infinite_sum_cv_0`), and L2 applies (L6). `Cexp_term c n` is
   `C_of_R (/ Rfact n) * npow c n`, which is Beck's `cⁿ / n!` after
   `C_of_R` of an inverse is rewritten as an inverse (L7).

**Lemmas in build order.**

L1: step 1. L2, L3: step 2. L4: step 3. L5: F1.

```coq
Lemma pow_INR_over_pow_cv (k : nat) (r : R) (hr : 1 < r)
  : Un_cv (fun n => pow (INR n) k / pow r n) 0.
Lemma C_cv_0_of_Cmod (u : nat -> C) (h : Un_cv (fun n => Cmod (u n)) 0) : C_cv u 0.
Lemma npow_INR_over_npow_cv (k : nat) (c : C) (hc : 1 < Cmod c)
  : C_cv (fun n => npow (C_of_R (INR n)) k / npow c n) 0.
Lemma leval_over_npow_cv (c : C) (hc : 1 < Cmod c) (p : list C) (k : nat)
  : C_cv (fun n => npow (C_of_R (INR n)) k * leval idmap (C_of_R (INR n)) p / npow c n) 0.
Theorem poly_over_npow_cv `{Funext} (P : poly (R := C)) (c : C) (hc : 1 < Cmod c)
  : C_cv (fun n => eval P (C_of_R (INR n)) / npow c n) 0.
```

L6: the terms of the exponential series. L7: F2.

```coq
Lemma Cexp_term_cv_0 (c : C) : C_cv (Cexp_term c) 0.
Theorem npow_over_fact_cv (c : C) : C_cv (fun n => npow c n / C_of_R (Rfact n)) 0.
```

Tests in a scratch file: L1's term at `k = 0`, `n = 0` is `1 / 1` by
`idpath`, and F1 at the constant polynomial `1` and `c = 2` is stated as
an instance.

```coq
Example pow_INR_over_pow_at_0 (r : R) : pow (INR 0) 0 / pow r 0 = 1 / 1 := idpath.
Example poly_over_npow_cv_const `{Funext} (h2 : 1 < Cmod (C_of_R 2))
  : C_cv (fun n => eval (const (1 : C)) (C_of_R (INR n)) / npow (C_of_R 2) n) 0
  := poly_over_npow_cv (const 1) (C_of_R 2) h2.
```

F1 was checked by hand at `p (n) = n`, `c = 2`: `n / 2ⁿ` is `0, 1/2,
1/2, 3/8, 1/4, …`. The hypothesis `|c| > 1` cannot be weakened to
`|c| ≥ 1`: at `p = 1`, `c = 1` the sequence is constantly `1`.

**Already in Quince.**

- `Analysis/ExpPolyDecay`: `poly_exp_decay`, `exp_nat_mult`.
  `Analysis/Exp`: `exp_Ropp`. `Analysis/Ln`: `exp_ln`, `ln_increasing`,
  `ln_1`. `Reals/Axioms`: `archimedes`.
- `Analysis/RealPoly`: `rpoly_exp_decay`, the model for L4's induction.
- `Analysis/ComplexCauchy`: `C_cv`. `Complex/CSeriesAlgebra`: `C_cv_plus`,
  `C_cv_scal`, `C_cv_ext`.
- `Analysis/ComplexModulus`: `Cmod_mult`, `Cmod_inv`, `Cmod_C_of_R`.
  `Analysis/ComplexSeries`: `Cmod_npow`, `Cnpow_neq_0`.
- `Algebra/Polynomial`: `poly`. `Algebra/PolyEval`: `leval`, `eval`.
  `Complex/CPolyBound`: `poly_dominant`, the model for L5.
- `Analysis/ComplexExp`: `Cexp_term`, `Cexp_coef`, `Cexp_abs`.
  `Analysis/Series`: `infinite_sum_cv_0`. `Analysis/ExpSeries`:
  `exp_coef`. `Analysis/TaylorPoly`: `Rfact`.

Quince lacks L1–L7. The prerequisite row "Complex numbers (a)" is
present.

**Obstacles.**

- None classical: no `ExcludedMiddle`. L5 takes `Funext`, as every
  statement about `poly` over `C` in `Complex/CPolyBound` does.
- Layers. The statements typecheck with imports from `Analysis/` and
  `Algebra/` only, but L4's proof wants `C_cv_plus` and `C_cv_scal`,
  which are in `Complex/`. So L2–L7 go in `Complex/`; L1 is real and
  goes in `Analysis/`.
- Division. `cⁿ ≠ 0` (`Cnpow_neq_0`, from `|c| > 1`) is needed to take
  the modulus of the quotient with `Cmod_inv`.

**Split.** One session.

- (a2) as one node: L1 added to `Analysis/ExpPolyDecay`, L2–L7 in a new
  `Complex/CPolyDecay`. Beck, Proposition 7.1.10, p. 103.

**Checked against.** Beck, edition 1.6, p. 103 (rendered pages), p. 115
(page text). The Quince declarations named were found by `git grep` at
`2c4ebfcd`, and the statements typecheck there, with their proofs `Admitted`
unless the hint says a proof compiled, in a scratch file outside the
repository.

## Complex numbers (b4)

A short hint: the source leaves the proof to its Exercise 3.6.33 (Beck,
p. 48; the exercise is on p. 56), and each part is a few lines over
`Complex/CExpAdd`.

**Statements.** Beck, Proposition 3.4.2, p. 48, for all `z ∈ C`:

- F1. (e) `exp (z) ≠ 0`.
- F2. (c) `exp (z + 2πi) = exp (z)`.
- F3. (d) `|exp (z)| = exp (Re z)`.
- F4. (b) `1 / exp (z) = exp (−z)`, which Quince has only as a product.
  The row does not ask for it; it is one line from F1.

Its (a) and (f) are present: `Cexp_add` and
`Complex/CPowerDerivative`'s `C_derivable_pt_lim_Cexp`.

**Route.**

1. F1: if `exp z = 0`, then `Cexp_mult_neg z` reads `0 = 1` (L1). The
   proof in a scratch file is three lines.
2. F4: divide `Cexp_mult_neg` by `exp z`, using L1 (L2).
3. F3 without the trigonometric identity. Beck's definition gives
   `|eˣ (cos y + i sin y)|` and needs `sin² + cos² = 1`, which Quince has
   only under `ExcludedMiddle` (`sin2_cos2`). Instead:
   `exp z · conj (exp z) = exp z · exp (conj z) = exp (z + conj z) =
   exp (2 Re z)`, by `Cexp_conj`, `Cexp_add`, `Cplus_conj` and
   `Cexp_C_of_R`. With `Cmult_conj` the left side is `C_norm_sq (exp z)`,
   so `C_norm_sq (exp z) = exp (Re z) · exp (Re z)` by `exp_plus` (L3),
   and `Cmod` is its square root, `exp (Re z)`, by `sqrt_square` and
   `exp_pos` (L4).
4. F2: `exp (2πi) = exp (πi) · exp (πi) = (−1) (−1) = 1`, by `Cexp_add`
   and `Cexp_Ci_pi` (L5); then `Cexp_add` once more (L6).

**Lemmas in build order.**

L1: F1. L2: F4, oriented as `exp_Ropp` is. L3, L4: F3. L5, L6: F2.

```coq
Theorem Cexp_neq_0 (z : C) : Cexp z <> 0.
Corollary Cexp_neg (z : C) : Cexp (- z) = / Cexp z.
Lemma C_norm_sq_Cexp (z : C) : C_norm_sq (Cexp z) = exp (Re z) * exp (Re z).
Theorem Cmod_Cexp (z : C) : Cmod (Cexp z) = exp (Re z).
Lemma Cexp_Ci_two_pi `{ExcludedMiddle} : Cexp (Ci * C_of_R (2 * pi)) = 1.
Theorem Cexp_period `{ExcludedMiddle} (z : C) : Cexp (z + Ci * C_of_R (2 * pi)) = Cexp z.
```

The test has a real proof in a scratch file: at `z = 0` both sides of
F3 are `1`.

```coq
Example Cmod_Cexp_0 : Cmod (Cexp 0) = 1.
Proof. rewrite Cexp_0. exact Cmod_1. Qed.
```

**Already in Quince.**

- `Complex/CExpAdd`: `Cexp_add`, `Cexp_mult_neg`, `Cexp_conj`,
  `Cexp_Re_Im`. The row's claim about the file is right.
- `Analysis/ComplexExp`: `Cexp`, `Cexp_C_of_R` (stated with `exps`),
  `Cexp_0`, `Cexp_Ci_pi` (under `ExcludedMiddle`).
- `Analysis/Exp`: `exp_is_series` (`exp = exps` by `idpath`), `exp_plus`,
  `exp_pos`, `exp_Ropp`.
- `Analysis/ComplexModulus`: `Cmod`, `Cmult_conj`, `Cplus_conj`,
  `Cmod_1`. `Analysis/Complex`: `C_norm_sq`. `Analysis/Sqrt`:
  `sqrt_square`.
- `Analysis/TrigIdentities`'s `sin2_cos2` is under `ExcludedMiddle`;
  step 3 avoids it.

Quince lacks L1–L6. The prerequisite row "Complex numbers (b3)" is
present.

**Obstacles.**

- `ExcludedMiddle` enters only at L5 and L6, inherited from
  `Cexp_Ci_pi`: the values `cos π = −1` and `sin π = 0` are proved in
  `Analysis/Tan` under it. L1–L4 take none.
- A by-product worth a line in the file's header: step 3 gives
  `cos² t + sin² t = 1` with no `ExcludedMiddle`, at `z = i t`.
- Name. `Cexp_neg` reads "`Cexp` of a negative", as `Cmod_neg` and
  `exp_Ropp` do. `Cexp_inv` would read "`Cexp` of an inverse".

**Split.** One session, small.

- (b4) as one node: L1–L6 in a new `Complex/CExpModulus`, or added to
  `Complex/CExpAdd`. Beck, Proposition 3.4.2 (b)–(e), p. 48.

**Checked against.** Beck, edition 1.6, p. 48 (rendered pages), p. 56 (page
text). The Quince declarations named were found by `git grep` at `2c4ebfcd`,
and the statements typecheck there, with their proofs `Admitted` unless the
hint says a proof compiled, in a scratch file outside the repository.

## Complex numbers (b5)

Beck proves the finite case in full (p. 113) and leaves `R = ∞` to its
Exercise 7.5.31 (p. 118). The route below is that proof's two estimates,
but aimed at Quince's radius, which is a different set's supremum, so the
hint gives the steps.

**Statements.**

- F1. Beck, Corollary 7.4.6, p. 112: if `lim_{k→∞} |c_k|^(1/k)` exists
  and is not `0`, the radius of convergence of `Σ_{k≥0} c_k (z − z₀)ᵏ` is
  `R = 1 / lim_{k→∞} |c_k|^(1/k)`.
- F2. The same corollary: if the limit is `0`, then `R = ∞`.

The radius of convergence is Beck's Definition 7.4.4, p. 111: the `R` of
Theorem 7.4.3, p. 111, inside which the series converges absolutely and
outside which it diverges.

**Route.**

1. The target. Quince's `is_radius a ρ` says `ρ` is the least upper bound
   of the `r ≥ 0` at which the terms `|a_k| rᵏ` are bounded
   (`radius_set`), for a real sequence `a`; the complex files use it at
   `a = Cmod ∘ c`. Beck's `R` is the supremum of the `x ≥ 0` at which
   the series converges. `C_radius_inside_at` and `C_radius_outside_at`
   already turn `is_radius` into Beck's two properties. So F1 is
   `is_radius (Cmod ∘ c) (1 / L)`, and it is a statement about the real
   sequence `|c_k|`: prove it over `R` first.
2. Roots. `RealPower`'s `power b e` is `0` at `b = 0` and
   `exp (e ln b)` at `b > 0`, so `power |a_k| (1 / k)` is the `k`-th
   root, and its `k`-th power is `|a_k|` for `k ≥ 1`
   (`power_cancel_inv`, with L1 to pass from a real exponent to `pow`;
   L2).
3. The core is free of roots. Take any `q` with `q_k ≥ 0`,
   `|a_k| = q_kᵏ` from some index on, and `q_k → L`; then `L ≥ 0` (L4).
4. Bounded inside (L5). If `r ≥ 0` and `r L < 1`, take
   `ε = (1 − r L) / (r + 1)`; from some index on `q_k < L + ε`, so
   `0 ≤ q_k r ≤ 1` and `|a_k| rᵏ = (q_k r)ᵏ ≤ 1`. Terms bounded from
   some index on are bounded (L3). This is Beck's first estimate,
   p. 113, with the bound `1` in place of his geometric series.
5. Unbounded outside (L6). If `r L > 1` and the terms were bounded at
   `r`, pick `x` with `1 / L < x < r`. `abel_lemma` makes `Σ |a_k| xᵏ`
   converge, so its terms tend to `0` (`infinite_sum_cv_0`) and
   `(q_k x)ᵏ < 1` from some index on; then `q_k x < 1`, by the
   contrapositive of `pow_R1_Rle`. But `q_k x → L x > 1`. This replaces
   Beck's second estimate, which shows the terms exceed `1`; exceeding
   `1` does not contradict boundedness, so the estimate is applied at
   the smaller radius `x`.
6. The radius (L7). `1 / L` is an upper bound of `radius_set`: a member
   `r > 1 / L` would contradict L6. It is the least: an upper bound
   `b < 1 / L` has `b ≥ 0`, and `r = (b + 1 / L) / 2` is a member by L5
   with `r > b`. Both comparisons are `Rle_lt_dec`.
7. F1 and F2 over `R` with the root sequence (L8–L10): steps 2 and 6;
   for `L = 0`, L5 holds at every `r`. Over `C` at `a = Cmod ∘ c`,
   rewriting `Rabs (Cmod _)` by `Rabs_pos_eq` (L11, L12).
8. Convergence inside, with no `ExcludedMiddle` (L13): for
   `|z − z₀| < 1 / L` take `r` between, bounded by L5, and apply
   `C_abel_abs_at`. Divergence outside and the case `R = ∞` are
   `C_radius_outside_at` and `C_ps_entire_abs` applied to L11 and L12;
   a scratch file has both as `Example`s.

**Lemmas in build order.**

L1, L2: roots. L3: terms bounded from an index on.

```coq
Lemma power_INR_S (x : R) (n : nat) (hx : 0 ≤ x) : power x (INR (S n)) = pow x (S n).
Lemma power_inv_INR_pow (b : R) (k : nat) (hb : 0 ≤ b)
  : pow (power b (/ INR (S k))) (S k) = b.
Lemma ps_bounded_of_eventually (a : nat -> R) (r M : R) (N : nat)
  (h : forall k, (N <= k)%nat -> Rabs (a k) * pow r k ≤ M) : ps_bounded a r.
```

L4–L7, in a section with

```coq
  Context (a q : nat -> R) (L : R) (N : nat)
    (hq0 : forall k, 0 ≤ q k)
    (hq : forall k, (N <= k)%nat -> Rabs (a k) = pow (q k) k)
    (hL : Un_cv q L).
```

```coq
  Lemma root_limit_nonneg : 0 ≤ L.
  Lemma root_bounded (r : R) (hr0 : 0 ≤ r) (hr : r * L < 1) : ps_bounded a r.
  Lemma root_unbounded (r : R) (hr0 : 0 ≤ r) (hr : 1 < r * L) : ps_bounded a r -> Empty.
  Theorem root_radius (hL0 : 0 < L) : is_radius a (/ L).
```

L8: the root sequence. L9, L10: F1 and F2 over `R`.

```coq
Definition root_seq (a : nat -> R) (k : nat) : R := power (Rabs (a k)) (/ INR k).
Theorem root_test (a : nat -> R) (L : R) (hL : Un_cv (root_seq a) L) (hL0 : 0 < L)
  : is_radius a (/ L).
Theorem root_test_zero (a : nat -> R) (hL : Un_cv (root_seq a) 0) (r : R) (hr : 0 < r)
  : ps_bounded a r.
```

L11, L12: F1 and F2. L13: absolute convergence inside.

```coq
Theorem C_root_test (c : nat -> C) (L : R)
  (hL : Un_cv (fun k => power (Cmod (c k)) (/ INR k)) L) (hL0 : 0 < L)
  : is_radius (fun k => Cmod (c k)) (/ L).
Theorem C_root_test_zero (c : nat -> C)
  (hL : Un_cv (fun k => power (Cmod (c k)) (/ INR k)) 0) (r : R) (hr : 0 < r)
  : ps_bounded (fun k => Cmod (c k)) r.
Theorem C_root_test_inside (c : nat -> C) (L : R)
  (hL : Un_cv (fun k => power (Cmod (c k)) (/ INR k)) L) (hL0 : 0 < L)
  (z0 z : C) (hz : Cmod (z - z0) < / L)
  : {s : R & infinite_sum (fun k => Cmod (C_ps_term_at c z0 z k)) s}.
```

The tests are the geometric series, every coefficient `1`: each root is
`1`, proved in a scratch file, and L9 then gives radius `1 / 1`.

```coq
Example root_seq_one (k : nat) : root_seq (fun _ => 1) k = 1.
Proof. unfold root_seq. rewrite Rabs_R1. exact (power_base_one _). Qed.
Example root_test_geometric : is_radius (fun _ => 1) (/ 1)
  := root_test (fun _ => 1) 1 (Un_cv_ext _ _ 1 (fun k => (root_seq_one k)^) (Un_cv_const 1)) Rlt_0_1.
Example C_root_test_outside (c : nat -> C) (L : R)
  (hL : Un_cv (fun k => power (Cmod (c k)) (/ INR k)) L) (hL0 : 0 < L)
  (z0 z : C) (hz : / L < Cmod (z - z0)) (l : C)
  : C_infinite_sum (C_ps_term_at c z0 z) l -> Empty
  := C_radius_outside_at c (/ L) (C_root_test c L hL hL0) z0 z hz l.
Example C_root_test_entire (c : nat -> C)
  (hL : Un_cv (fun k => power (Cmod (c k)) (/ INR k)) 0) (z0 z : C)
  : {s : R & infinite_sum (fun k => Cmod (C_ps_term_at c z0 z k)) s}
  := C_ps_entire_abs c (C_root_test_zero c hL) z0 z.
```

The geometric case was also checked by hand against `radius_set`: `rᵏ`
is bounded exactly for `0 ≤ r ≤ 1`, whose supremum is `1`. L2 was checked
at `b = 0`: `power 0 e = 0` and `0^(k+1) = 0`.

**Already in Quince.**

- `Analysis/Radius`: `ps_bounded`, `radius_set`, `radius_set_0`,
  `is_radius`, `abel_lemma`, `radius_inside` (under `ExcludedMiddle`).
- `Analysis/RealPower`: `power`, `power_nonneg`, `power_cancel_inv`,
  `power_base_one`, `power_pos_base`. `Analysis/Rpower`: `Rpower_pow`,
  for L1 at `x > 0`.
- `Reals/Pow`: `pow_R1_Rle`. `Analysis/Series`: `infinite_sum_cv_0`.
- `Analysis/ComplexPowerSeries`: `C_abel_abs`, `C_radius_inside` (under
  `ExcludedMiddle`), `C_radius_outside`.
- `Complex/CPowerSeriesCentre`: `C_ps_term_at`, `C_abel_abs_at`,
  `C_radius_inside_at`, `C_radius_outside_at`, `C_ps_entire_abs`.
- `Analysis/RatioTest`: `ratio_test`, the sibling test; it concludes
  convergence of one series and does not state a radius.

Quince lacks L1–L13. The prerequisite rows "Complex numbers (b)" and
"(b2)" are present. Section 30's hint says Quince has no real `n`-th
root; `power` is one, zero at a zero base, and section 30's "Real
asymptotics" row can use L2.

**Obstacles.**

- No `ExcludedMiddle` anywhere in this row. `is_radius` is proved from
  above and below by `Rle_lt_dec` and contradiction, never by
  approaching a supremum. L13 gives convergence inside without the
  `ExcludedMiddle` that `C_radius_inside_at` takes, because the root
  test hands over a radius at which the terms are bounded.
- The limit form only. Beck's corollary assumes the limit exists. The
  `lim sup` form (Cauchy–Hadamard) is section 30's; over
  "Bolzano–Weierstrass (b)" its inside half would need
  `limsup_eventually_lt`, which takes `ExcludedMiddle`.
- `root_seq a 0` is `power |a_0| (/ 0)`, whatever `/ 0` is; one term does
  not affect `Un_cv`, and the section takes its equation from `N = 1`
  on.
- Beck's `R = ∞` is, in Quince, "the terms are bounded at every
  radius", the hypothesis of `C_ps_entire_abs`; there is no `is_radius`
  statement for it.
- Layers. L1–L10 are real and go in `Analysis/`. L11 and L12 need only
  `Analysis/`; L13 names `C_ps_term_at`, which is in `Complex/`.

**Split.** One session.

- (b5) as one node: L1–L10 in a new `Analysis/RootTest`; L11–L13 and the
  two `Example`s in a new `Complex/CRootTest`. Beck, Corollary 7.4.6,
  p. 112, and its proof, p. 113; Definition 7.4.4 and Theorem 7.4.3,
  p. 111.

**Checked against.** Beck, edition 1.6, pp. 112–113 (rendered pages), pp.
111, 118 (page text). The Quince declarations named were found by `git grep`
at `2c4ebfcd`, and the statements typecheck there, with their proofs
`Admitted` unless the hint says a proof compiled, in a scratch file outside
the repository.
