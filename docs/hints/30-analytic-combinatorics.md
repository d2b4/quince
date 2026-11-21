# Hints: 30. Analytic combinatorics

Hints for the ten absent original nodes of section 30 of the concept map,
[30-analytic-combinatorics.md](../concept-map/30-analytic-combinatorics.md);
[README.md](README.md) says what a hint holds. **Nothing below was
typechecked.** No built tree was available when these hints were written
(2026-11-16), so every lemma is a mathematical statement with a proposed
name, not a Rocq statement; the first batch on a node turns its lemmas
into Rocq and fixes whatever does not typecheck. The Quince declarations
named were read at `e7e53031` and found again by `git grep` at
`1fdfd005`. Declarations marked "proposed" do not exist yet.

Works read for these hints: Flajolet and Sedgewick, *Analytic
Combinatorics* (Cambridge University Press, 2009), in the authors'
book-site PDF whose running header is dated 2008/10/3, cited as "F&S" or
"the book" by printed page (PDF page = printed page + 14); Flajolet and
Odlyzko, "Singularity analysis of generating functions", SIAM J.
Discrete Math. 3 (1990), no. 2, pp. 216–240, cited as "FO" by journal
page (PDF page = journal page − 215); and Yorgey, *Combinatorial Species
and Labelled Structures* (PhD thesis, University of Pennsylvania, 2014),
cited by printed page (PDF page = printed page + 16). FO writes
`(1 − z)^α` where the book writes `(1 − z)^(−α)`; each statement keeps its
source's convention. Not available, so that anything said of them is
from memory and marked so: Chaieb's Isabelle formal power series;
Henrici, *Applied and Computational Complex Analysis*; Whittaker and
Watson; Feller; Hwang's papers on quasi-powers; Hayman's paper on
admissible functions; Bergeron, Labelle and Leroux on species; and any
text with a formal proof of Lagrange inversion (Stanley, Gessel,
Goulden and Jackson).

The hints quote no source: every sentence about a source is a
paraphrase, and a line beginning "Departure" marks each place where a
statement leaves its source's form. Each formula attributed to a source
was read on the rendered page or in the page text; each hint's "Checked
against" says which.

Notation. `[zⁿ] f` is the coefficient of `zⁿ` in `f`. `tail f` is the series
`n ↦ [z^(n+1)] f`. `C(n,k)` is the binomial coefficient. A proposed name is
written `like_this (proposed)` on first use.

Facts about Quince at `e7e53031` that the first six hints share.

- `theories/AnalyticCombinatorics/` holds only `README.md`. The layer may
  import `Hierarchy/`, `Combinatorics/`, `Numbers/`, `Algebra/`,
  `NumberTheory/`, `Reals/`, `Analysis/`, `LinearAlgebra/`, `Topology/`,
  `Probability/`, `Complex/` (`docs/standards/imports-and-layers.md`).
- No formal power series type exists. `git grep -i` for `power series`,
  `fps` and `PowerSeries` finds only the analytic (convergent) series of
  `Analysis/PowerSeries.v`, `Analysis/Radius.v`, `Analysis/CauchyProduct.v`
  and the complex ones.
- No declaration exists for Catalan numbers, Stirling partition numbers,
  Bell numbers, derangements, set or integer partitions, multisets,
  species, Burnside's lemma, plane or binary trees as an inductive type, or
  a formal derivative of `Algebra/`'s polynomials (zero hits for each).
- `Algebra/Lagrange.v` is Lagrange's theorem on subgroups. Name the new
  file `LagrangeInversion.v`.


Three more facts shape the last four hints.

  `Reals/Completeness.completeness` gives a least upper bound, as data,
  for every bounded inhabited predicate; on the cuts it takes
  `ExcludedMiddle`, as every decision of their order does. So a supremum
  such as a radius of convergence exists as data, under it.
  `ExcludedMiddle` enters again when a proof *uses* a least upper bound from
  below (`Analysis/IntervalCover.lub_approx`) or turns "not eventually"
  into "infinitely often" (`Combinatorics/InfinitelyOften.infinitely_of_not_eventually`).
- **No real `lim sup` and no real `n`-th root exist.** Section 5's row
  "Bolzano–Weierstrass (b)" (`lim sup`, `lim inf`) is absent; the only
  `liminf` is `Measure/ExtendedSupSet.liminf_e`, on the extended reals.
  `Analysis/Rpower.Rpower x y` is `exp (y * ln x)`, which is not `0` at
  `x = 0`. The hints therefore state growth by two-sided bounds.
- **Layer.** `docs/standards/imports-and-layers.md` lets
  `AnalyticCombinatorics/` import `Analysis/`, `Complex/`, `Topology/`,
  `Probability/`, `Combinatorics/`, the algebra layers, and (since
  2026-11-17) `Measure/` and `Statistics/`, but not `Complexity/`. So
  `Complexity/Asymptotic.big_o` cannot be used here
  (`Topology/FilterConstructions.eventually` can), and the limit-law
  row may import `Statistics/LevyContinuity`. `theories/AnalyticCombinatorics/` holds only a README.

## Formal power series (landed: route record)

**Statements.** All from F&S appendix A.5, pp. 730–731; A.5 numbers only
equation (11), so the other locators are page and paragraph.

- S1 (carrier and coefficients). F&S (11), p. 730: a formal power series is
  `f = Σ_{n≥0} fₙ zⁿ` with `z` a formal indeterminate, over a ring of
  coefficients `K` (the book usually takes `Q`, `R` or `C`). F&S (9), p. 19:
  `[zⁿ](Σ_{n≥0} fₙ zⁿ) = fₙ`.
- S2 (ring). F&S p. 731, first display: `K[[z]]` is the set `K^N` of
  sequences with `(Σ fₙzⁿ) + (Σ gₙzⁿ) := Σ (fₙ + gₙ) zⁿ` and
  `(Σ fₙzⁿ) × (Σ gₙzⁿ) := Σₙ (Σ_{k=0}^{n} f_k g_{n−k}) zⁿ`. To prove:
  these make a commutative ring.
- S3 (order). F&S p. 731, second paragraph: the valuation `val(f)` is the
  smallest `r` with `f_r ≠ 0`, and `val(0) = +∞`; the distance is
  `d(f,g) = 2^(−val(f−g))`; the space is complete; a sequence of series
  converges when each coefficient is eventually constant.
- S4 (inverse). F&S p. 731, third paragraph: `Q(f) := Σ_{k≥0} f^k` exists
  whenever `f₀ = 0`, and `Q(f)(1 − f) = 1` (the quasi-inverse).
- S5 (composition). Same paragraph: `f ∘ g` is defined whenever `g₀ = 0`,
  by substitution. The book also says derivatives, primitives, logarithms
  and exponentials are defined formally, without displaying definitions.
- S6 (exp and log). F&S p. 731, fourth paragraph: `log(exp(zf)) = zf` and
  `exp(log(1 + zf)) = 1 + zf`.

Departure. The map row asks for a commutative ring `R`, the inverse when
the constant term is a unit, and the formal derivative. The book states S2
for a ring `K`, gives S4 only for `1 − f` with `f₀ = 0`, and names the
derivative without a formula. The forms below are the row's, not the
book's: `(f')ₙ = (n+1)·f_{n+1}`; `f` is invertible exactly when `f₀` is a
unit of `R`; S3's valuation becomes a bound predicate (see Obstacles); S6
is stated over a field of characteristic zero.

**Route.** Written here, following A.5 for the definitions and
`Algebra/PolyRing.v` for the proof pattern.

1. Take the carrier to be coefficient sequences, `nat -> R`, as the book's
   `K^N`. Unlike `poly` it needs no quotient. Two series are equal as paths
   only under `Funext` (as `poly_path` is), so prove every law
   coefficientwise first and put the ring instance in a `Funext` section.
2. Addition, zero and negation are pointwise; `Algebra/Module.v` already
   has the pointwise operations as plain definitions (not instances).
3. Define the product by the book's formula,
   `[zⁿ](f·g) := sum_range (fun k => f k * g (n − k)) (S n)`. Prove two
   step lemmas that peel the first factor's head or the second factor's
   head (lemmas 2 and 3 below). Then commutativity and associativity go by
   induction on the coefficient index with the series universally
   quantified, exactly as `mult_cons` and `pmul_cons_r` drive
   `PolyRing.v`. This avoids reindexing triangular double sums.
   Distributivity is `sum_range_plus`.
4. Order is the predicate "all coefficients below `d` vanish". Prove that
   products add orders and that `g₀ = 0` gives `g^k` order at least `k`.
5. Composition is total: `[zⁿ](f∘g) := Σ_{k≤n} f_k·[zⁿ] g^k`. Under
   `g₀ = 0` it agrees up to index `N` with the finite sum
   `Σ_{k≤N} f_k·g^k` for every `N ≥ n` (lemma 13). Every law of `∘` then
   reduces to a ring identity on a truncation plus an order bound.
6. Inverse: define the quasi-inverse directly,
   `[zⁿ] Q(h) := Σ_{k≤n} [zⁿ] h^k` (it is `geom ∘ h`, with `geom` the
   all-ones series, once composition exists); then for `f₀` a unit with
   inverse `u`, `f⁻¹ := u·Q(1 − u·f)`. Composition (step 5) may come
   before or after; the two do not depend on each other.
7. Derivative by the coefficient formula; Leibniz by induction on the index
   through `(z·f)' = f + z·f'`; the chain rule through truncations.
8. Over a field of characteristic zero: uniqueness for the linear equation
   `X' = a·X` with `X₀` given (compare coefficients), and from it all
   exp/log identities.

**Lemmas in build order.** `R` is a commutative ring; all names proposed.

1. `fps` : the type `nat -> R`; `fps_const c` (`c, 0, 0, …`), `fps_var`
   (`0, 1, 0, …`), `fps_tail`, `fps_geom` (all ones).
2. `fps_mult_succ_l`: `[z⁰](f·g) = f₀·g₀` and
   `[z^(n+1)](f·g) = f₀·g_{n+1} + [zⁿ](tail f · g)`. From
   `sum_range_shift`.
3. `fps_mult_succ_r`: `[z^(n+1)](f·g) = f_{n+1}·g₀ + [zⁿ](f · tail g)`.
   From `sum_range_succ` and `sum_range_ext`, whose bound hypothesis gives
   `S n − k = S (n − k)` for `k ≤ n`.
4. `fps_mult_ext`: if `f`, `f'` agree at every index `≤ n`, and `g`, `g'`
   too, then `[zⁿ](f·g) = [zⁿ](f'·g')`. This replaces rewriting under
   `Funext`.
5. `fps_mult_comm`, `fps_mult_plus_distr`, `fps_mult_one`,
   `fps_mult_assoc`, each coefficientwise. Associativity uses
   `tail (f·g) = f₀·tail g + tail f · g` (a restatement of lemma 2).
6. `iscommutativering_fps` (under `Funext`); `isringhom_fps_const`;
   `fps_var_mult`: `[z⁰](z·f) = 0`, `[z^(n+1)](z·f) = fₙ`;
   `fps_head_tail`: `f = fps_const f₀ + z·tail f`.
7. `fps_ord_ge f d` := for all `k < d`, `f k = 0`.
   `fps_ord_ge_mult`: orders `d` and `e` give order `d + e` for `f·g`, and
   `[z^(d+e)](f·g) = f_d·g_e`. `fps_ord_ge_npow`: if `g₀ = 0` then
   `fps_ord_ge (g^k) k`.
8. `fps_eq_below f g d` := for all `k < d`, `f k = g k`. Sum, product and
   powers respect it; if `h₀ = 0` then `f`, `g` equal below `d` give
   `h·f`, `h·g` equal below `d + 1`.
9. `fps_quasi` (step 6's definition) and `fps_quasi_inv`: for `h₀ = 0`,
   `Q(h)·(1 − h) = 1` (S4). Proof: by lemma 7, `Q(h)` equals
   `Σ_{k≤n} h^k` below index `n + 1`, and
   `(Σ_{k≤n} h^k)(1 − h) = 1 − h^(n+1)` in any commutative ring.
10. `fps_inv_unit`: if `u·f₀ = 1` in `R` then `f·(u·Q(1 − u·f)) = 1`.
    `fps_unit_iff`: `f` has an inverse in `fps R` iff `f₀` has one in `R`.
11. `fps_comp` (definition above), `fps_comp_plus`, `fps_comp_const`,
    `fps_comp_head`: `[z⁰](f∘g) = f₀` when `g₀ = 0`.
12. `fps_comp_var_l`: `z∘g = g`; `fps_comp_var_r`: `f∘z = f`.
13. `fps_comp_trunc`: if `g₀ = 0` and `n ≤ N` then
    `[zⁿ](f∘g) = [zⁿ](Σ_{k≤N} f_k·g^k)`. From lemma 7.
14. `fps_comp_shift`: if `g₀ = 0` then `(z·f)∘g = g·(f∘g)`.
15. `fps_comp_mult`: if `g₀ = 0` then `(a·b)∘g = (a∘g)·(b∘g)`. Strong
    induction on the index, all `a`, `b` quantified: write
    `a = a₀ + z·tail a`, apply lemma 14, and note that
    `[zⁿ](g·X)` only reads `X` below `n`. Then `isringhom_fps_comp` and
    `fps_comp_npow`: `(f^k)∘g = (f∘g)^k`.
16. `fps_comp_assoc`: if `b₀ = 0` and `c₀ = 0` then
    `(a∘b)∘c = a∘(b∘c)`. Expand both sides to
    `Σ_j Σ_k a_j·[z^k]b^j·[zⁿ]c^k`, using lemma 15 for `(b∘c)^j`,
    lemma 7 to extend the ranges, and `fold_range_swap`.
17. `fps_deriv`: `[zⁿ] f' := of_nat (S n) * f (S n)`. `fps_deriv_plus`,
    `fps_deriv_const`, `fps_deriv_var_mult`: `(z·f)' = f + z·f'`.
18. `fps_deriv_mult`: `(f·g)' = f'·g + f·g'`. `fps_deriv_npow`:
    `(f^(k+1))' = of_nat (k+1)·f^k·f'`. `fps_deriv_inv`: if `f·g = 1`
    then `g' = −f'·g·g`.
19. `fps_deriv_comp`: if `g₀ = 0` then `(f∘g)' = (f'∘g)·g'`.
20. Over a field `F` with `IsCharZero`: `fps_deriv_zero`: `f' = 0` gives
    `f = fps_const f₀`. `fps_linear_ode_unique`: if `X' = a·X`,
    `Y' = a·Y` and `X₀ = Y₀` then `X = Y`.
21. `fps_exp`: `[zⁿ] exp = 1/n!`; `exp' = exp`. `fps_lg`: `[z⁰] lg = 0`,
    `[z^(n+1)] lg = 1/(n+1)` (the book's `log 1/(1 − z)`); `lg' = geom`.
22. `fps_exp_plus`: for `a₀ = b₀ = 0`,
    `exp∘(a + b) = (exp∘a)·(exp∘b)`; `fps_exp_npow`:
    `exp^k = exp∘(of_nat k·z)`. `fps_exp_lg`: `exp∘lg = geom`. S6 in the
    book's form follows with `log(1 + h) := −(lg∘(−h))`. All by lemma 20.

**Already in Quince.**

- Polynomials, the pattern the row names. `Algebra/Polynomial.v`: `poly`
  is `Quotient (peq)` of coefficient lists over a ring, with `pcoeff`,
  `var`, `const`, `poly_path` (needs `Funext`) and `mult_cons`.
  `Algebra/PolyRing.v`: `iscommutativering_poly`, `pmul_cons_r`,
  `isringhom_const`. `Algebra/PolyList.v`: `coeff`, `pmul`,
  `coeff_pmul_cons`. `Algebra/PolyDegree.v`: `deg_lt F d` is
  `forall k, pcoeff F (d + k) = 0`, the model for `fps_ord_ge`.
  `Algebra/PolyEval.v`: `peval`, `isringhom_peval`, `eval`.
- Finite sums. `Hierarchy/RangeSum.v`: `sum_range f n` is
  `f 0 + … + f (n−1)`; `sum_range_succ` (holds by `idpath`),
  `sum_range_ext` (hypothesis only for `i < n`), `sum_range_shift`
  (`sum_range f (S n) = f 0 + sum_range (fun i => f (S i)) n`),
  `sum_range_plus`, `sum_range_mult_l`, `sum_range_mult_r`,
  `sum_range_zeros`, `sum_range_add`, `fold_range_swap`, `prod_range`.
- `Hierarchy/OrderedRing.v`: `of_nat`, `of_nat_add`, `of_nat_mul`.
  `Hierarchy/Power.v`: `npow`, `npow_add`, `npow_mul`; the file's header
  says there is no `^` notation.
- `Hierarchy/Ring.v`: `IsSemiRing`, `IsRing`, `IsCommutativeRing`.
  `Algebra/RingHom.v`: `IsRingHom`. `Algebra/RingUnits.v`: `ring_unit x`
  is `{u : A & u * x = 1}`, with `ishprop_ring_unit`.
- `Algebra/Module.v`: `plus_pointwise`, `zero_pointwise`, `neg_pointwise`
  (definitions) and `isleftmodule_pointwise` (needs `Funext`).
- Characteristic zero. `Algebra/RationalsToField.v`: `IsCharZero A` with
  field `char_zero : forall n, of_nat (S n) <> 0`, `ischarzero_Q`,
  `ischarzero_strict_ordered_ring`. `Numbers/RationalsField.v`:
  `isdecfield_Q` (no `Funext`), `isfield_Q` (needs `Funext`).
  `Hierarchy/Field.v`: `IsField`, `IsDecField`.
- Relation to section 5's analytic series. They share the carrier
  `nat -> R`. `Analysis/CauchyProduct.v` defines
  `cauchy_coef n := sum_f_R0 (fun k => a k * b (n − k)) n`, and
  `Reals/Sum.v` defines `sum_f_R0 f N := sum_range f (S N)`, so over the
  reals the formal product coefficient unfolds to `cauchy_coef` (by
  reading; not typechecked). `cauchy_product` (Mertens) is then the
  statement that evaluation respects the product where its convergence
  hypotheses hold. Evaluation of a formal series inside its radius belongs
  to the "Real asymptotics" row.
- Missing. A convolution formula for `pcoeff (P * Q) n`. The inclusion
  `poly R -> fps R` does not need it: `peval fps_const fps_var` is a
  ring map by `Algebra/PolyEval.isringhom_peval` once `fps` is a
  commutative ring (lemma 20 of "Meromorphic asymptotics"). Also
  missing: a
  geometric-sum identity `(Σ_{k≤n} h^k)(1 − h) = 1 − h^(n+1)` (not
  searched for by name; prove it locally if absent).

**Obstacles.**

- S3's valuation is not computable: finding the least `r` with `f_r ≠ 0`
  needs a decision for every coefficient and a search with no bound. Use
  the bound predicate `fps_ord_ge`. State the book's metric facts as
  "equal below `d`" (`fps_eq_below`); the distance `2^(−val)` and metric
  completeness need not be formalised for rows 2–6.
- `Funext`. Path equality of series needs it; coefficientwise statements do
  not. The ring instance (lemma 6) therefore sits under `Funext`, as
  `Algebra/Module.v`'s `isleftmodule_pointwise` does.
- Instance clash. Do not declare a pointwise `Mult` instance on functions;
  give `fps` its own `Mult` instance, or wrap the carrier in a one-field
  record if `nat -> R` picks up an unwanted instance.
- Characteristic. Lemmas 20–22 divide by `of_nat (S n)`; state them over
  `IsDecField F` with `IsCharZero F`. Lemmas 1–19 hold over any
  commutative ring.
- Pitfalls entries that apply: "Other tactics: cbn, rewrite, change and
  apply" (`sum_range f (S n)` stays folded under `cbn [sum_range]`; use
  `unfold sum_range. cbn.`); "Instance search: missing or wrong
  instances" (`sum_range_add` and `sum_range_zeros` need `IsSemiRing`);
  "Notations" (`*` inside a sigma type, and `n / b` on `nat`).
- Chaieb's Isabelle development (from memory, not stored): series are
  functions from `nat`, with coefficient access `fps_nth`, derivative
  `fps_deriv`, composition `fps_compose` and inverse `fps_inv`; its
  composition is likewise a finite sum per coefficient. Use it for shapes
  only; nothing here was checked against it.

**Split.**

- (f1) Carrier, sum, product, the commutative ring, constants and `z`:
  lemmas 1–6. S1, S2. About four files.
- (f2) Order, equality below an index, quasi-inverse and inverse: lemmas
  7–10. S3 (as a predicate), S4.
- (f3) Composition: lemmas 11–16. S5.
- (f4) Formal derivative: lemmas 17–19.
- (f5) `exp`, `lg` and the linear-equation uniqueness lemma over a field of
  characteristic zero: lemmas 20–22. S6.
- (f6, later, only when row (c) or an asymptotics row asks) Summable
  families and infinite products as coefficientwise eventual stability
  (S3's convergence); the inclusion of `poly R`, which sub-node E of
  "Meromorphic asymptotics" needs and states as its lemma 20; the
  comparison with `cauchy_coef`.

**(f1) landed** on 2026-11-17 as `AnalyticCombinatorics/FormalPowerSeries`
and `FpsRing`; the map has rows (f1)–(f5) now. A series is the record
`fps R` with one field `fps_coef : nat -> R` (`fps_path` under `Funext`,
`ishset_fps`), so no instance on functions applies. Names as proposed,
except: the coefficientwise laws end in `_coef` (`fps_mult_comm_coef`,
`fps_mult_assoc_coef`, `fps_mult_one_l_coef`, `fps_var_mult_coef`),
`fps_mult_succ_r` puts `f_(n+1) g_0` last, and `fps_scale` and
`fps_shift` (`z·f`) are defined, with `fps_const_mult`
(`[zⁿ](c·f) = c·f_n`) and `fps_var_mult` (`z·f = fps_shift f`). For
(f2): `fps_mult_ext` takes agreement at indices `≤ n`; the files need
`#[local] Existing Instance issemiring_isring` for `sum_range_shift` and
`sum_range_zeros`; and in a proof term `1` parses as a path, so write
`one`. `cring_paths` closes a goal only after `cbn [fps_coef fps_scale]`
has unfolded coefficients of defined series into atoms it can compare.

**(f2) landed** on 2026-11-17 as `AnalyticCombinatorics/FpsOrder`
(`fps_ord_ge`, `fps_ord_ge_mult` with the lowest coefficient,
`fps_ord_ge_npow`, `fps_eq_below` and its closure lemmas,
`fps_eq_below_mult_ord`) and `FpsInverse` (`geom_sum_telescope` in any
commutative ring, `fps_coef_sum_range`, `fps_quasi`, `fps_quasi_agree`,
`fps_quasi_inv`, `fps_inv_of`, `fps_inv_unit`, `fps_unit_iff`). For (f3):
composition can follow `fps_quasi`'s pattern, `[zⁿ](f∘g)` as the
coefficient of the truncation `Σ_(k≤n) f_k g^k` (`fps_coef_sum_range`),
with `fps_quasi_agree`'s proof (`sum_range_stop` and `fps_ord_ge_npow`)
giving lemma 13. In `fps_inv_unit`, `cring_paths` needed `set` and an
`unfold ... at` so that `Q(1 − u f)` stayed one atom.

**(f3) landed** on 2026-11-17 as `AnalyticCombinatorics/FpsCompose`
(`fps_comp` for every `g`, `fps_comp_trunc`, `fps_comp_agree` (lemma
13), `fps_comp_ext_l`, `fps_comp_head`, the `_coef` forms of
linearity, constants, `fps_comp_var_r`/`_l` and `fps_comp_shift`,
`fps_mult_sum_range_coef`, and `fps_coef_npow_var_diag`/`_lt` for the
coefficients of `zᵏ`) and `FpsComposeLaws` (the series forms under
`Funext`, `fps_comp_sum_range`, `fps_comp_head_tail`,
`fps_comp_mult`, `isringhom_fps_comp` as a definition taking `g₀ = 0`,
`fps_comp_npow`, `fps_comp_assoc`). Associativity needed no double
sum: `[zⁿ](a∘(b∘c))` is the coefficient of `Σ_(j≤n) a_j (b∘c)^j`,
which `fps_comp_npow` and `fps_comp_sum_range` turn into
`(Σ_(j≤n) a_j b^j)∘c`, and `fps_comp_ext_l` with `fps_comp_agree`
gives `(a∘b)∘c`. For (f4)'s chain rule the same truncation route
should work. In the multiplicativity step `cring_paths` closed the
ring identity on series once `set` named `b∘g` and `tail a∘g`; a
`fps_path _ _` on `fps_comp 0 g = 0` needs both sides written, since
`c 0 n` is `0` only by conversion.

**(f4) landed** on 2026-11-17 as `AnalyticCombinatorics/FpsDeriv`
(`fps_deriv` with `of_nat` from `Hierarchy/OrderedRing`,
`fps_deriv_ext`, `fps_deriv_head`, and the `_coef` laws for sums,
scaling, `0`, constants, `z`, the shift, `fps_deriv_head_tail_coef` and
finite sums) and `FpsDerivLaws` (the series forms under `Funext`,
`fps_deriv_const_mult`, `fps_deriv_mult`, `fps_deriv_npow` with the
factor `fps_const (of_nat (S k))`, `fps_deriv_inv`,
`fps_deriv_comp_trunc` for every `g`, `fps_deriv_comp`). Leibniz went by
induction on the index with two step lemmas,
`(f g)' = f₀ g' + tail f · g + z · (tail f · g)'` and the same for
`f' g + f g'`; after `fps_var_mult` the `z · X` summand at `n + 1` is
`X` at `n` by conversion. For `of_nat (S n)` under `cring_paths`,
`change` the goal to `1 + of_nat n`: `cbn` does not unfold `plus_fps`.
`ringhom_plus`, `ringhom_mult` and `ringhom_one` on
`isringhom_fps_const` move scalars into `fps_const`. For (f5), lemma
20's `f' = 0 ⇒ f = f₀` needs `of_nat (S n)` invertible, which is where
`IsCharZero` enters.

**(f5) landed** on 2026-11-17 as `AnalyticCombinatorics/FpsExp` (over
any commutative ring `sum_range_ones`, `fps_deriv_geom`,
`fps_geom_mult_one_minus_var`; over `IsDecField F` with `IsCharZero F`
from `Algebra/RationalsToField`: `fps_coef_succ_deriv`,
`fps_eq_of_deriv`, `fps_deriv_eq_zero` (lemma 20's `fps_deriv_zero`,
renamed: that name would read as `0' = 0`), `fps_linear_ode_below` and
`fps_linear_ode_unique`, `fps_exp` by the recursion
`e_(n+1) = e_n / (n+1)` with `fps_exp_coef_factorial`, `fps_lg`, and
their derivatives) and `FpsExpLaws` (`fps_comp_zero_r`,
`fps_geom_comp_neg_mult`, `fps_exp_plus`, `fps_exp_npow` with the
`of_nat` of `fps F`, `fps_exp_lg`, `fps_log1p h := −lg∘(−h)` with
`fps_deriv_log1p`, `fps_log1p_exp`, `fps_exp_log1p`, and the book's
forms `fps_log_exp`, `fps_exp_log`). Field coefficients compute: the
examples are `Q_eqb … = true := idpath`. In a field context an
argument `idpath : c g 0 = 0` fails to elaborate when `g` is left to
unification or is `0`: name `g`, or `rewrite (lemma f 0); [| reflexivity]`.

**Faults in the source.** None found in A.5.

**Checked against.** F&S, pp. 19, 730–731 (rendered pages). The Quince
declarations named were found by `git grep` at `1fdfd005`; nothing was
typechecked.

## Combinatorial classes (a) (landed: route record)

**Statements.** F&S chapter I.

- A1. Definition I.1, p. 16: a combinatorial class is a finite or
  denumerable set with a size function such that (i) the size of an
  element is a non-negative integer and (ii) the number of elements of any
  given size is finite. Definition I.2, p. 16: the counting sequence is
  `(Aₙ)_{n≥0}` with `Aₙ = card(Aₙ)`, `Aₙ` the set of objects of size `n`.
- A2. Definition I.3, p. 19: two classes are isomorphic iff their counting
  sequences are identical; the book adds that this is equivalent to a
  size-preserving bijection.
- A3. Definition I.4, p. 19: (7) `A(z) = Σ_{n=0}^{∞} Aₙ zⁿ`, and
  equivalently (8) `A(z) = Σ_{α∈A} z^|α|`.
- A4. p. 24 (corrected 2026-11-17 from p. 28, the page rendered): the
  neutral class `E` and the atomic class `Z` have `E(z) = 1` and
  `Z(z) = z`.
- A5 (sum). (15)–(18), p. 23, and p. 25: for the disjoint union
  `A = B + C`, `Aₙ = Bₙ + Cₙ` and `A(z) = B(z) + C(z)`.
- A6 (product). Definition I.6, p. 23: `A = B × C` with (12)
  `|α| = |β| + |γ|`; (13) `Aₙ = Σ_{k=0}^{n} B_k C_{n−k}`; (14)
  `A(z) = B(z)·C(z)`.
- A7 (sequence). p. 25: `SEQ(B) = {ε} + B + (B×B) + (B×B×B) + ⋯`, the
  sequences `(β₁,…,β_ℓ)`, `ℓ ≥ 0`; it is a class iff `B` has no object of
  size 0; p. 26: `|α| = |β₁| + ⋯ + |β_ℓ|`. Theorem I.1, p. 27:
  `A = SEQ(B) ⟹ A(z) = 1/(1 − B(z))`, assuming `B₀ = ∅`. (27), p. 31:
  `A = SEQ_k(B) ⟹ A(z) = B(z)^k`.
- A8 (examples). Example I.1, p. 16: binary words, `Wₙ = 2ⁿ`; p. 34:
  `W = SEQ(Z + Z) ⟹ W(z) = 1/(1 − 2z)`. (34), p. 40:
  `I(z) = Σ_{n≥1} zⁿ = z/(1 − z)`. (36), p. 40:
  `C = SEQ(I) ⟹ C(z) = 1/(1 − I(z))`. (37), p. 41: `Cₙ = 2^(n−1)` for
  `n ≥ 1`.

Departure. A2 becomes a definition plus a theorem: an isomorphism is a
size-preserving equivalence, and it implies equal counting sequences. The
converse is only a mere existence statement under countable choice (see
Obstacles). A7's quotient `1/(1 − B(z))` is stated as
`A(z)·(1 − B(z)) = 1`.

**Route.** Written here, following chapter I.

1. A class is a type `A` with `size : A -> nat` such that every fibre
   `hfiber size n` is `Finite`. The count is `fcard (hfiber size n)`.
   Quince's `Finite X` holds a number `fcard` and a mere equivalence
   `X <~> Fin fcard`; this is the right-hand side of Yorgey's
   Proposition 2.4.9 (p. 54), equivalent to his `isFinite`
   (Definition 2.4.7, p. 53). So "finitely many objects of each size" is a
   mere proposition, the count is a genuine number, and no enumeration of
   the objects is chosen.
2. An isomorphism of classes is an equivalence `e : A <~> B` with
   `size (e a) = size a`. It restricts to an equivalence of fibres, so
   `fcard_equiv'` gives equal counts. Every generating-function equality
   in this row is then a theorem about `fcard` of fibres.
3. Prove each count at the level of `nat` first, then transport to
   `fps R` with `of_nat`, `of_nat_add` and `of_nat_mul`.
4. Sum: the fibre of `B + C` at `n` is the sum of the fibres; `fcard_sum`.
5. Product: the fibre of `B × C` at `n` is equivalent to
   `{k : Fin (S n) & hfiber size_B k × hfiber size_C (n − k)}`; then
   `fcard_sigma_fin`, `fcard_prod` and `sum_fin_range` give (13).
6. Sequence: carrier `list B`, size the sum of the sizes. With `B₀`
   empty, a non-empty list of size `n` has a head of size `k ≥ 1` and a
   tail of size `n − k < n`, so finiteness of fibres goes by strong
   induction on `n` (the goal is a mere proposition). The same splitting
   gives `S₀ = 1` and `Sₙ = Σ_{k=1}^{n} B_k S_{n−k}`, that is
   `S = 1 + B·S`, hence `S·(1 − B) = 1`.
7. Examples: compositions are `SEQ(I)` with `I` the positive integers
   sized by value (each fibre is contractible for `n ≥ 1`); the recurrence
   gives `C_{n+1} = 2·Cₙ` for `n ≥ 1`.

**Lemmas in build order.** All names proposed.

1. `IsCombClass A size` := for all `n`, `Finite (hfiber size n)`; a mere
   proposition (under `Funext`, by `ishprop_finite`).
   `comb_count size n := fcard (hfiber size n)`.
2. `comb_iso`: an equivalence commuting with the sizes.
   `comb_count_iso`: an isomorphism gives equal counts at every `n`.
3. `comb_ogf`: the series `n ↦ of_nat (comb_count size n)` in `fps R`.
4. `combclass_unit_zero`, `combclass_unit_one`: `Unit` sized `0`, resp.
   `1`, is a class with counts `1, 0, 0, …`, resp. `0, 1, 0, …` (A4).
5. `combclass_sum`, `comb_count_sum`, `comb_ogf_sum` (A5).
6. `comb_fiber_prod`: the fibre equivalence of step 5.
   `combclass_prod`, `comb_count_prod` (13), `comb_ogf_prod` (14).
7. `of_nat_sum_range`: `of_nat (sum_range f n) = sum_range (of_nat ∘ f) n`
   (needed by lemma 6; not found in Quince).
8. `combclass_seq`: if `comb_count size_B 0 = 0` then `list B` with the
   summed size is a class. `comb_count_seq_succ`: the recurrence of step
   6. `comb_ogf_seq`: `S·(1 − B) = 1` (A7).
9. `comb_ogf_seqk`: lists of length `k` have OGF `B^k` ((27)).
10. `comb_count_words`: `2ⁿ` binary words of length `n`.
    `comb_count_compositions`: `C₀ = 1`, `C_{n+1} = 2ⁿ` ((37)).

**Already in Quince.**

- `Combinatorics/FiniteType.v`: `Finite` (fields `fcard`,
  `merely_equiv_fin`), `ishprop_finite`, `finite_equiv`, `fcard_equiv'`,
  `finite_unit`, `finite_empty`.
- `Combinatorics/FiniteClosure.v`: `finite_sum`, `fcard_sum`,
  `finite_prod`, `fcard_prod`.
- `Combinatorics/FiniteSigma.v`: `finite_sigma`, `fcard_sigma`
  (`fcard {x : X & Y x} = finadd (fun x => fcard (Y x))`), `finadd`,
  `fcard_domain`, `finite_hfiber`.
- `Combinatorics/Counting.v`: `fcard_fin`, `fcard_sigma_fin`
  (`fcard {k : Fin n & Y k} = sum_fin n (fun k => fcard (Y k))`).
  `Combinatorics/ListSum.v`: `sum_fin`, `sum_fin_range`
  (`sum_fin n (fun k => f (fin_to_nat k)) = sum_range f n`), `list_sum`.
  `Hierarchy/List.v`: `list_map`, `length`. `Hierarchy/Fin.v`: `Fin`,
  `fin_to_nat`. `Hierarchy/FinNat.v`: `FinNat`, `equiv_fin_finnat`.
- `Combinatorics/FiniteDecidable.v`: `decidablepaths_finite` (needs
  `Funext`), which gives decidable equality on each fibre.
- Prerequisites. The row's "needs section 4's finite types and counting"
  is met by the files above. The OGF statements also need sub-node (f1)
  of the formal power series row, and `comb_ogf_seq` needs nothing more
  than the ring. Nothing of this row exists in Quince.

**Obstacles.**

- The converse of `comb_count_iso`. Equal counts give, for each `n`, only
  a mere equivalence of fibres. Assembling one equivalence `A <~> B` needs
  a choice for every `n`: state it as "equal counts imply a mere
  isomorphism" under `HasTrChoice 0 nat` (Quince already uses that
  hypothesis in `DeepLearning/LogisticTail.v`), or leave it out. Do not
  define isomorphism as equality of counting sequences.
- A1's "finite or denumerable". Do not add it as a field. An enumeration of
  `A` by `nat` would need the same countable choice.
- `fcard` terms that print alike but fail to unify: pitfalls entry "Other
  tactics: arguments, names and unification" (repair with
  `fcard_equiv' equiv_idmap` or `path_ishprop`). A missing
  `Finite (Fin n)` instance: "Instance search: missing or wrong
  instances". Sigma types under `fcard`: "Universes: diagnosis and
  sections".
- `hierarchy.md` asks for a class over an explicit carrier: keep `A` and
  `size` as parameters of `IsCombClass`; do not bundle them.

**Split.**

- (a1) Definition, count, isomorphism gives equal counts, neutral and
  atomic classes, sum: lemmas 1–5. A1–A5. Needs no power series if the
  OGF lemmas wait.
- (a2) Product and convolution, the OGF in `fps R`: lemmas 3, 6, 7. A3,
  A6. Needs (f1).
- (a3) Sequence: lemmas 8, 9. A7. Needs (f1).
- (a4) Examples: lemma 10. A8.

**Landed** on 2026-11-17, whole, as `AnalyticCombinatorics/CombClass`
(`IsCombClass` as a one-field class over the size map, `comb_count`,
`CombIso`, `comb_iso_fiber`, `comb_count_iso`, `iscombclass_iso`;
`comb_point k`, one object of size `k`, for `E` and `Z`, with
`comb_count_point` and `comb_ogf_neutral`, `comb_ogf_atom`;
`comb_sum_size`, `comb_fiber_sum`, `comb_count_sum`; `comb_prod_size`,
`comb_prod_split`, `comb_fiber_prod`, indexed by `Fin (S n)` through
`FinNat`, `comb_count_prod`; `of_nat_sum_range`; `comb_ogf`,
`comb_ogf_iso`, `comb_ogf_sum`, `comb_ogf_prod` on coefficients and
`_eq` forms under `Funext`, these last in `CombClassOgf`), `CombClassSeq` (`comb_seq_size` on
`Hierarchy/List`'s `list`, `comb_seq_iso : SEQ(B) ≅ E + B × SEQ(B)`,
`iscombclass_seq` taking `hfiber sA 0 -> Empty` for `B₀ = ∅`,
`comb_count_seq`, `_zero`, `_succ`, `comb_ogf_seq`, `comb_ogf_seq_eq`,
`comb_ogf_seq_inv`; `comb_tuple`, `comb_tuple_size`, `comb_ogf_tuple`
for (27) as the iterated product) and `CombClassWords`
(`comb_count_words`, `comb_count_compositions`, with `S : nat -> nat`
as the class `I`).
The class instances are `Defined`, so counts compute: `W₃ = 8` and
`C₄ = 8` are `idpath`. Lemma 7's `of_nat_sum_range` is in `CombClassOgf`.
For later rows: build a class's finiteness from `comb_iso_fiber`,
`comb_fiber_sum` and `comb_fiber_prod` without instances, as
`iscombclass_seq` does, when the class is defined recursively.

**Faults in the source.** None found.

**Checked against.** F&S, pp. 16, 19, 23, 25–28, 31, 34, 40–41 (rendered
pages); Yorgey, pp. 53–54 (rendered pages). The Quince declarations named
were found by `git grep` at `1fdfd005`; nothing was typechecked.

## Combinatorial classes (b)

**Statements.** F&S chapter II, and Yorgey for the HoTT setting.

- B1. Definition II.1, p. 96 (labelled class; read in the page text only).
  Definition II.2, p. 97: (1) `A(z) = Σ_{n≥0} Aₙ zⁿ/n!`. p. 98:
  `Aₙ = n!·[zⁿ]A(z)`; `E(z) = 1`, `Z(z) = z`.
- B2. (2), p. 100: if `a(z) = b(z)·c(z)` for exponential generating
  functions then `aₙ = Σ_{k=0}^{n} C(n,k) b_k c_{n−k}`.
- B3 (labelled product). Definition II.3 and (6), p. 101; (7), p. 102:
  `Aₙ = Σ_{n₁+n₂=n} C(n; n₁,n₂) B_{n₁} C_{n₂}`; p. 102:
  `A = B ⋆ C ⟹ A(z) = B(z)·C(z)`.
- B4 (sequence). p. 102: `SEQ_k(B) ⟹ B(z)^k`;
  `SEQ(B) ⟹ Σ_{k=0}^{∞} B(z)^k = 1/(1 − B(z))`, requiring `B₀ = ∅`.
- B5 (set). p. 103: `SET_k(B) ⟹ (1/k!)·B(z)^k`;
  `SET(B) ⟹ Σ_{k=0}^{∞} (1/k!)·B(z)^k = exp(B(z))`, assuming `B₀ = ∅`.
- B6 (cycle). p. 103: `CYC_k(B) ⟹ (1/k)·B(z)^k`;
  `CYC(B) ⟹ Σ_{k=1}^{∞} (1/k)·B(z)^k = log 1/(1 − B(z))`, assuming
  `B₀ = ∅` and `k ≥ 1`. Theorem II.1, pp. 103–104, collects B3–B6.
- B7 (examples). Example II.2, pp. 98–99: `Pₙ = n!`,
  `P(z) = 1/(1 − z)`. Example II.3, p. 99: `Uₙ = 1`, `U(z) = exp(z)`.
  Example II.4, p. 99: `Cₙ = (n − 1)!`,
  `C(z) = Σ_{n≥1} zⁿ/n = log 1/(1 − z)`.
- B8 (surjections). (9), p. 107: `R^(r) = SEQ_r(V)`, `V = SET_{≥1}(Z)`,
  `R^(r)(z) = (e^z − 1)^r`. (10), p. 107:
  `R^(r)ₙ = Σ_{j=0}^{r} C(r,j)·(−1)^j·(r − j)ⁿ`. (15), p. 109:
  `R = SEQ(SET_{≥1}(Z)) ⟹ R(z) = 1/(2 − e^z)`.
- B9 (set partitions). (13), p. 108: `S^(r) = SET_r(V)`,
  `S^(r)(z) = (1/r!)·(e^z − 1)^r`; p. 108: `S^(r)ₙ = (1/r!)·R^(r)ₙ`;
  (14), p. 109: `S^(r)ₙ = (1/r!)·Σ_{j=0}^{r} C(r,j)·(−1)^j·(r − j)ⁿ`;
  (15), p. 109: `S = SET(SET_{≥1}(Z)) ⟹ S(z) = e^(e^z − 1)`.
- B10 (permutations as sets of cycles). (36), p. 120:
  `P ≅ SET(CYC(Z)) ≅ SEQ(Z)` and `exp(log 1/(1 − z)) = 1/(1 − z)`.
- Yorgey: Definition 2.4.7, p. 53, and Proposition 2.4.9, p. 54 (finite
  types); Definition 3.2.3 and the remark after it, p. 69 (in HoTT any
  function on finite types is functorial, by transport); Definition 4.2.1,
  p. 90 (partitional product: a split of the labels into two subsets with
  a structure on each); the egf of a product, p. 92.

Departure. The book's labelled objects carry integer labels `1..n` and its
product relabels order-consistently. The form proposed here is Yorgey's:
a structure on an arbitrary finite label type, and a product that splits
the labels by a `Bool`-valued map. Counts are taken on the labels `Fin n`.
Generating functions live in `fps F` for a field of characteristic zero
(`Q` in the row). Quotient statements such as `1/(1 − B(z))` are stated
as products equal to `1`.

**Route.** Written here, following chapter II and Yorgey chapters 2–4.

1. A labelled class is `F : Type -> Type` with a relabelling
   `(L <~> L') -> (F L <~> F L')` and `Finite (F L)` for finite `L`.
   The count is `fcard (F (Fin n))`; relabelling makes it the count on any
   label type of size `n`. Under `Univalence` the relabelling is
   transport and need not be given; keep it as explicit data so the row
   does not depend on `Univalence` where it need not.
2. The exponential generating function has coefficients
   `of_nat (count n) / of_nat (factorial n)`.
3. Labelled product:
   `(F ⋆ G) L := {S : L -> Bool & F {l | S l = true} × G {l | S l = false}}`.
   Count on `Fin n` by `fcard_sigma`, then group the subsets `S` by size:
   there are `C(n,k)` of size `k` (`count_size`, `npatterns_fcard`,
   `subset_size_fcard`). This is (7); with (2) it gives B3.
4. `SEQ_k(G) L := {f : L -> Fin k & forall i, G (hfiber f i)}`. Prove
   `SEQ_{k+1}(G) ≅ G ⋆ SEQ_k(G)` and get `G^k`. `SEQ(G)` is the sum over
   `k`; with `G ∅` empty only `k ≤ |L|` contribute, so it is finite and
   its coefficient is `Σ_{k≤n} [zⁿ]G^k = [zⁿ](geom ∘ G)`, which is the
   power series row's definition of composition.
5. `SET_k(G)` is the quotient of `SEQ_k(G)` by the symmetric group on
   `Fin k` acting on `f` by composition. When `G ∅` is empty every fibre
   of `f` is inhabited, so the action is free and each orbit has `k!`
   elements: `k!·|SET_k| = |SEQ_k|` (the book's `k!`-to-one remark,
   p. 103). Summing over `k` gives `[zⁿ](exp ∘ G)`.
6. `CYC_k(G)` likewise with the cyclic group of order `k`:
   `k·|CYC_k| = |SEQ_k|`, and the sum over `k ≥ 1` is `[zⁿ](lg ∘ G)`.
7. Examples. Urns: `U L := Unit`. Non-empty urns `V L := merely L`.
   Permutations `L <~> L`, counted by `fcard_aut`. Surjections onto
   `Fin r` are literally `SEQ_r(V)`. (10) follows from the binomial
   theorem in `fps F` and `exp^j = exp∘(j·z)`.

**Lemmas in build order.** All names proposed; `F` a field with
`IsDecField` and `IsCharZero`.

1. `IsLabClass G` (relabelling and finiteness), `lab_count G n`,
   `lab_count_equiv`: `fcard (G L) = lab_count G (fcard L)`.
2. `lab_egf G` in `fps F`; `lab_egf_coeff`:
   `of_nat (factorial n) * [zⁿ] lab_egf G = of_nat (lab_count G n)`.
3. `lab_neutral` (`L` empty), `lab_atom` (`L` contractible), `lab_sum`,
   with egf `1`, `z`, and the sum.
4. `fsum_fibers`: for `p : X -> Fin m` on a finite `X`,
   `Σ_{x} g (p x) = Σ_{k} fcard (hfiber p k)·g k` (not found in Quince;
   `fcard_domain` is the case `g = 1`).
5. `lab_count_prod`: `count (G ⋆ H) n = Σ_{k≤n} C(n,k)·g_k·h_{n−k}` (7).
6. `nat_choose_factorial_mult`:
   `C(n,k)·k!·(n−k)! = n!` for `k ≤ n` (Quince's `nat_choose_factorial`
   states the quotient form with `nat` division).
7. `lab_egf_prod`: `egf (G ⋆ H) = egf G · egf H` (B3).
8. `lab_seqk`, `lab_seqk_succ` (the isomorphism of step 4),
   `lab_egf_seqk`: `egf = (egf G)^k`; `lab_egf_seq`:
   `egf (SEQ G)·(1 − egf G) = 1` when `lab_count G 0 = 0` (B4).
9. `lab_setk_count`: `k!·count (SET_k G) n = count (SEQ_k G) n` when
   `lab_count G 0 = 0`; `lab_egf_set`: `egf (SET G) = exp ∘ egf G` (B5).
10. `lab_cyck_count`: `k·count (CYC_k G) n = count (SEQ_k G) n` for
    `k ≥ 1`; `lab_egf_cyc`: `egf (CYC G) = lg ∘ egf G` (B6).
11. `lab_count_perm`: `n!`; `lab_count_urn`: `1`; `lab_count_cycle`:
    `(n−1)!` for `n ≥ 1` (B7).
12. `surj_count_egf`: the surjections `Fin n -> Fin r` have egf
    `(exp − 1)^r`; `surj_count_formula`: (10), stated in `F` because of
    the signs.
13. `set_partition_count`: `r!·S^(r)ₙ = R^(r)ₙ`; (14); the two series of
    (15).
14. (far) `perm_set_of_cycles`: the isomorphism (36). Its series shadow
    `exp ∘ lg = geom` is `fps_exp_lg` of the power series row.

**Already in Quince.**

- `Combinatorics/FiniteClosure.v`: `finite_forall` and `fcard_arrow`
  (need `Funext`), `finite_aut`, `fcard_aut`
  (`fcard (X <~> X) = factorial (fcard X)`, needs `Funext`).
- Subsets by size. `Combinatorics/SubsetsBySize.v`: `size_is`,
  `count_size` (`npatterns m (size_is i) = nat_choose m i`).
  `Combinatorics/PatternCount.v`: `npatterns`, `npatterns_fcard` (needs
  `Funext`). `Combinatorics/FinSubsets.v`: `subset_size`,
  `subset_size_split`, `subset_size_full`.
  `Combinatorics/FinSubsetsCard.v`: `subset_size_fcard`
  (`subset_size X = fcard {y : Fin k & X y = true}`).
  `Combinatorics/FiniteSubset.v`: `finite_detachable_subset`.
- Binomials: `Combinatorics/BinomialCoefficient.v` (`nat_choose`,
  `nat_choose_succ`, `nat_choose_factorial`, `nat_choose_sub`),
  `Combinatorics/Factorial.v` (`factorial`), `Combinatorics/Binomial.v`
  (`binomial_theorem`, over a commutative semiring, as a `sum_range` of
  `binom_term`).
- Finite sums over a finite type: `Combinatorics/FiniteSum.v` (`fsum`,
  `fsum_hom`, `fsum_swap`), `Combinatorics/FiniteSumTypes.v`
  (`fsum_sum`, `fsum_prod`, `fsum_equiv`).
- Quotients and orbits. `Combinatorics/FiniteSubset.v`:
  `finite_quotient`, `fcard_quotient`, in a section that assumes
  `Univalence` and a decidable relation. `Algebra/OrbitStabiliser.v`:
  `orbit_stabiliser_card`
  (`fcard A = fcard orbit_carrier * fcard (subgroup_carrier S)`).
  `Algebra/OrbitCount.v`: `decidable_orbit`, `fcard_orbits`,
  `orbit_card_divides` (its sections assume `Univalence`).
  `Algebra/SymmetricGroup.v`: `perm`, `symmetric_group`.
  `Algebra/Cyclic.v`: `cyclic`.
- Rationals: `Numbers/Rationals.v` (`Q`), `Numbers/RationalsField.v`
  (`isdecfield_Q`, `decidablepaths_Q`), `Algebra/RationalsToField.v`
  (`ischarzero_Q`).
- Prerequisites. Section 4's binomials and section 2's rationals are
  present. The row also needs sub-nodes (f1)–(f5) of the power series row
  (`exp`, `lg`, composition), which the map row does not list. It does not
  strictly need row (a); a labelled class gives an (a)-class
  `{n : nat & G (Fin n)}` if a comparison is wanted.

**Obstacles.**

- `Univalence`. `SET_k` and `CYC_k` as quotients need `finite_quotient`
  and `fcard_quotient`, which Quince proves under `Univalence`. State B5
  and B6 with `Univalence` as a hypothesis. A route that avoids quotients
  (from memory, the species identity `SET(G)' = G' ⋆ SET(G)` with
  `G'(L) = G(L + 1)`, then `fps_linear_ode_unique`) would need set
  partitions as a type and is not worked out here.
- Freeness needs `G ∅` empty; the book's hypothesis `B₀ = ∅` is used
  exactly there. Keep it as the hypothesis `lab_count G 0 = 0`.
- Relabelling without laws. The count lemmas need only that relabelling
  along an equivalence is an equivalence. Functoriality (identity and
  composition) is what makes `G` a species in Yorgey's Definition 3.2.3;
  add the laws when a statement needs them.
- Universes: `G : Type -> Type` at one level; see pitfalls entry
  "Universes: diagnosis and sections".
- Decidability: `{l | S l = true}` keeps subsets detachable, so they stay
  finite (`finite_detachable_subset`). Do not use `HProp`-valued subsets.
- (10) and (14) have alternating signs: state them in `F` (or the
  integers), not in `nat`.

**Split.**

- (b1) Labelled classes, counts, the egf, neutral, atom, sum, urns and
  permutations: lemmas 1–3 and part of 11. B1, B7.
- (b2) Labelled product and the binomial convolution: lemmas 4–7. B2, B3.
- (b3) `SEQ_k`, `SEQ`, surjections: lemmas 8, 12. B4, B8.
- (b4) `SET_k`, `SET`, set partitions, Bell series: lemmas 9, 13. B5, B9.
- (b5) `CYC_k`, `CYC`, cyclic permutations: lemma 10 and the rest of 11.
  B6, B7.
- (b6, far) Permutations as sets of cycles: lemma 14. B10.

The map row is split into (b1)–(b6) as above (2026-11-17).

**(b1) landed** on 2026-11-17 as `AnalyticCombinatorics/LabClass`
(`IsLabClass` with fields `lab_relabel` and `lab_finite`, the latter an
instance; `lab_count`, `lab_count_equiv`; `lab_point k L := merely (L
<~> Fin k)` with `lab_point_iff` and `lab_count_point`, and
`lab_neutral`, `lab_atom` as `lab_point 0`, `lab_point 1`; `lab_sum`,
`lab_count_sum`; `lab_urn`, `lab_count_urn`; `lab_perm` under `Funext`
via HoTT's `equiv_functor_equiv`, `lab_count_perm`) and `LabClassEgf`
(`factorial_succ_pred`, `of_nat_factorial_neq_zero`,
`of_nat_factorial` against `FpsExp`'s product; `lab_egf` with
coefficient `/ of_nat (factorial n) * of_nat (lab_count G n)`,
`lab_egf_coef`, `lab_egf_unique`; `lab_egf_neutral`, `_atom`, `_sum`,
`_urn` (`fps_exp`), `_perm` (`fps_geom`), and `_eq` forms under
`Funext`). Counts of the one-structure classes, sums and urns compute,
and so do their egf coefficients over `Q`. For (b2): prove a series
equation through `lab_egf_unique` and `lab_egf_coef`; the relabelling
has no laws yet, so add them only if the product's count needs them.

**(b2) landed** on 2026-11-17 as `AnalyticCombinatorics/LabClassProd`
(`finadd_group`, a `finadd` of `φ (p x)` with `p x < m` grouped as
`Σ_(k<m) fcard {x & p x = k} · φ k`; `fcard_subsets_of_size`,
`fcard_subset_false`, `subset_size_lt`; `lab_prod G K L := {S : L -> Bool
& G {l & S l = true} × K {l & S l = false}}`, `lab_part_equiv`,
`islabclass_prod` under `Funext`; `lab_count_prod`, (7) as a
`sum_range` over `k ≤ n` of `nat_choose n k * (g_k * h_(n−k))`) and
`LabClassProdEgf` (`of_nat_choose_factorial`, lemma 6 in the field;
`fps_mult_binomial_conv`, (2); `lab_egf_prod` and `lab_egf_prod_eq`).
Counts of products of the one-structure classes compute under an
abstract `Funext`, and so do their egf coefficients over `Q`. The
product needed no relabelling laws. For (b3): an equivalence
`SEQ_(k+1)(G) (Fin n) <~> (G ⋆ SEQ_k(G)) (Fin n)` for each `n` is enough
for equal counts (`fcard_equiv'`), with no naturality; then
`lab_egf_prod` gives `G^k` by induction on `k`.

**Faults in the source.** None found in the pages cited.

**Checked against.** F&S, p. 96 (page text), pp. 97–104, 107–109, 120
(rendered pages); Yorgey, pp. 69, 90, 92 (rendered pages). The Quince
declarations named were found by `git grep` at `1fdfd005`; nothing was
typechecked.

## Combinatorial classes (c)

**Statements.** F&S chapter I and appendix A.

- C1 (definitions). p. 26: `CYC(B) := (SEQ(B) ∖ {ε})/S`, `S` identifying
  sequences that differ by a circular shift; `MSET(B) := SEQ(B)/R`, `R`
  identifying sequences that differ by an arbitrary permutation;
  `PSET(B) ⊂ MSET(B)`, the multisets without repetition.
- C2. Theorem I.1, p. 27, assuming `B₀ = ∅`:
  `PSET: A(z) = Π_{n≥1} (1 + zⁿ)^(Bₙ) = exp(Σ_{k=1}^{∞} ((−1)^(k−1)/k)·B(z^k))`;
  `MSET: A(z) = Π_{n≥1} (1 − zⁿ)^(−Bₙ) = exp(Σ_{k=1}^{∞} (1/k)·B(z^k))`;
  `CYC: A(z) = Σ_{k=1}^{∞} (φ(k)/k)·log 1/(1 − B(z^k))`.
- C3 (proof steps). pp. 28–29: (21) `PSET(B) ≅ Π_{β∈B} ({ε} + {β})` for
  finite `B`; (22) `A(z) = Π_{β∈B} (1 + z^|β|) = Πₙ (1 + zⁿ)^(Bₙ)`; (23)
  the exp–log form; (24) `MSET(B) ≅ Π_{β∈B} SEQ({β})`; (25). The passage
  to infinite `B` (p. 29) notes that `Aₙ` depends only on the `B_j` with
  `j ≤ n`.
- C4. The Pólya operators, p. 34:
  `Exp[f] = exp(Σ_{k=1}^{∞} f(z^k)/k)` and
  `Log[f] = Σ_{k=1}^{∞} (φ(k)/k)·log 1/(1 − f(z^k))`.
- C5 (cycles). Appendix A.4, pp. 729–730: (10)
  `C(z,u) = Σ_{k≥1} (φ(k)/k)·log 1/(1 − u^k A(z^k))`, proved through
  primitive sequences, Möbius inversion ((3), p. 722) and
  `Σ_{d|k} μ(d)/d = φ(k)/k`. A.1, p. 721: `φ(k)` counts the integers in
  `[1..k]` relatively prime to `k`.
- C6 (integer partitions). Definition I.9, p. 39. (38), p. 41:
  `P = MSET(I) ⟹ P(z) = exp(I(z) + (1/2)·I(z²) + (1/3)·I(z³) + ⋯)`.
  (39), p. 41: `P(z) = Π_{m=1}^{∞} 1/(1 − z^m)`
  `= 1 + z + 2z² + 3z³ + 5z⁴ + 7z⁵ + 11z⁶ + 15z⁷ + 22z⁸ + ⋯`.
  Proposition I.1, p. 42: `P^T(z) = Π_{n∈T} 1/(1 − zⁿ)`.
- C7. Theorem I.3, p. 84 (constructions with `k` components), and Notes
  I.58–I.60, pp. 85–86 (Pólya theory; the passage before Note I.60 on
  p. 86 says the proof of the Pólya–Redfield theorem rests on orbit
  counting and Burnside's lemma).

Departure. The infinite products are stated per coefficient with a finite
product: `[zⁿ] A = [zⁿ] Π_{j=1}^{n} (1 − z^j)^(−B_j)`, which needs no
convergence. The exponential forms are stated with the inner sum given per
coefficient, `[zⁿ] Σ_k (1/k)·B(z^k) = Σ_{k | n} (1/k)·B_{n/k}`.

**Route.** A short hint: the first two sub-nodes are reachable, the rest
is far.

1. Multisets of size `n` only use objects of size at most `n`. Represent a
   multiset of size `n` as a multiplicity function on the finite type of
   objects of size `≤ n` with weighted sum `n`. This is the book's own
   reduction (C3) and keeps the fibres finite without a quotient.
2. Prove the truncated product form by induction on the number of objects
   of size `≤ n`: adding one object `β` multiplies the class by
   `SEQ({β})`, and row (a)'s product and sequence rules apply ((24)).
   Powersets likewise with `{ε} + {β}` ((21), (22)).
3. Integer partitions are `MSET(I)`; compute the first nine coefficients
   of (39) as a check.
4. The exponential forms: both sides satisfy `z·X' = X·D` with
   `[zⁿ]D = Σ_{d | n} d·B_d` and `X₀ = 1`; conclude by the uniqueness
   lemma of the power series row. Needs sums over divisors.
5. Cycles: follow Note I.60's cycle-index argument or A.4's; both need
   number theory and group counting that Quince lacks (below).

**Lemmas in build order.** All names proposed.

1. `mset_fiber`: the type of multiplicity functions of total size `n`;
   `combclass_mset`; `comb_ogf_mset_trunc` (C2, product form, per
   coefficient). The same three for `pset`.
2. `partition_count`: `[zⁿ] Π_{m=1}^{n} 1/(1 − z^m)`; its values at
   `n = 0..8` are `1, 1, 2, 3, 5, 7, 11, 15, 22` ((39)).
3. `fps_dilate k`: the substitution `z ↦ z^k`; `divisor_sum`; the
   exponential forms of C2 and (38).
4. `mset_list_quotient`: the comparison with C1's quotient of `list B` by
   `Permutation`.
5. `burnside`; `totient_divisor_sum`: `Σ_{d | n} φ(d) = n`; the cycle
   formula of C2.

**Already in Quince.**

- `NumberTheory/Totient.v`: `totient n := sum_fin n (indicator
  (totient_pred n))`, counting `k` in `{0,…,n−1}` coprime to `n`; this
  agrees with the book's count on `[1..n]` (and `totient 1 = 1` is an
  `Example` there). Also `fcard_zmod_units` and `totient_prime`. No
  divisor-sum identity, no multiplicativity and no Möbius function exist.
- `Combinatorics/Permutation.v`: the inductive relation `Permutation` on
  lists, `perm_map`, `perm_list_sum`.
  `Combinatorics/NatDivModLaws.v`: `decidable_nat_divides`.
- Orbit counting as listed under row (b). `Algebra/OrbitCount.v`'s header
  says that the form which sums `|G| / |Stab ω|` over every orbit is not
  stated there; no Burnside lemma (the count of orbits as an average of
  fixed points) exists (`git grep -i burnside` finds nothing).
- Prerequisites. The row's "needs (a)" is right for lemmas 1–2. Its
  "section 10's totient" is present only as the definition; the cycle
  formula needs `Σ_{d | n} φ(d) = n` (or Möbius inversion) and Burnside's
  lemma, all absent. The exponential forms need (f5) and, for honest
  infinite sums, (f6).

**Obstacles.**

- The quotient definitions (C1) need decidable `Permutation` on lists and
  `finite_quotient` (under `Univalence`). The multiplicity-function
  representation avoids both; the comparison is lemma 4.
- Induction over a finite type whose enumeration is only merely given:
  the goal (an equation between numbers) is a mere proposition, so strip
  the truncation, or use `finite_ind_hprop` (which assumes `Univalence`).
- Infinite products and sums: state per coefficient (see Departure) until
  (f6) exists.

**Split.**

- (c1) Multisets and powersets with the truncated product forms: lemma 1.
  C2 (product forms), C3. Needs (a2), (a3), (f2).
- (c2) Integer partitions: lemma 2. C6 ((39), Proposition I.1's second
  formula).
- (c3) The Pólya exponential forms: lemma 3. C2, C4, (38). Needs (f5) and
  divisor sums.
- (c4, far) The quotient comparison: lemma 4. C1.
- (c5, far) Cycles: lemma 5. C2 (cycle), C5. Needs Burnside's lemma and
  the totient divisor sum, each a node of its own in sections 9 and 10.

**Faults in the source.**

- F&S Note I.60, p. 86, prints the cycle index of the cyclic group as
  `Z(C_m) = (1/m)·Σ_{d | m} φ(d)·x_d^(n/d)`. No `n` is defined there; the
  exponent should be `m/d`. Checked by hand: a rotation of order `d` in
  the cyclic group of order `m` has `m/d` cycles of length `d`, and
  `m = 2` gives `(x₁² + x₂)/2`. Corrected form:
  `Z(C_m) = (1/m)·Σ_{d | m} φ(d)·x_d^(m/d)`.

**Checked against.** F&S, pp. 26–29, 34, 39, 41–42, 84–86, 721–722, 729–730
(rendered pages). The Quince declarations named were found by `git grep` at
`1fdfd005`; nothing was typechecked.

## Lagrange inversion

**Statements.**

- L1. F&S Theorem A.2, p. 732: let `φ(u) = Σ_{k≥0} φ_k u^k` be a power
  series of `C[[u]]` with `φ₀ ≠ 0`. Then `y = z·φ(y)` has a unique
  solution in `C[[z]]`, with (12) `y(z) = Σ_{n=1}^{∞} yₙ zⁿ`,
  `yₙ = (1/n)·[u^(n−1)] φ(u)ⁿ`; for `k > 0`, (13)
  `y(z)^k = Σ_{n=1}^{∞} yₙ^(k) zⁿ`, `yₙ^(k) = (k/n)·[u^(n−k)] φ(u)ⁿ`;
  and (14) `[zⁿ] H(y(z)) = (1/n)·[u^(n−1)] (H'(u)·φ(u)ⁿ)` for an
  arbitrary function `H`.
- L2. F&S p. 66, Proposition I.5 with (68)
  `T^Ω_n = [zⁿ] T^Ω(z) = (1/n)·[u^(n−1)] φ(u)ⁿ` for
  `T^Ω(z) = z·φ(T^Ω(z))`, and the Lagrange Inversion Theorem as stated
  there, (69): if `z = T/φ(T)` then `[zⁿ] T(z) = (1/n)·[w^(n−1)] φ(w)ⁿ`
  and `[zⁿ] T(z)^k = (k/n)·[w^(n−k)] φ(w)ⁿ`, for any `k ∈ Z≥0`.
- L3 (Catalan). (30), p. 35: `Cₙ = (1/(n+1))·C(2n,n) = (2n)!/((n+1)!·n!)`.
  (66), (67), p. 65: `G = Z × SEQ(G) ⟹ G(z) = z/(1 − G(z))` and
  `Gₙ = C_{n−1} = (1/n)·C(2n−2, n−1)`. Example I.13, p. 67:
  `B = 1 + (Z × B × B) ⟹ B(z) = 1 + z·B(z)²` and
  `Bₙ = (1/(n+1))·C(2n,n)`, size being the number of internal nodes; the
  pruned trees satisfy `B̄(z) = z·(1 + B̄(z))²`, the Lagrangean form with
  `φ(u) = (1 + u)²`.
- L4 (Cayley). (44), p. 127: `T = Z ⋆ SET(T) ⟹ T(z) = z·e^(T(z))`; (46)
  `Tₙ = n^(n−1)`; (47)
  `Tₙ = n!·[zⁿ]T(z) = n!·((1/n)·[u^(n−1)] (e^u)ⁿ) = n^(n−1)`.
  Proposition II.5, p. 128.

Departure. The theorem is stated here over a field `F` with `IsDecField`
and `IsCharZero` in place of `C`, with `H` a formal series, and multiplied
out: for `n ≥ 1`, `of_nat n · [zⁿ](H∘y) = [u^(n−1)](H'·φⁿ)`. The book's
`n ≥ 1` is implicit in its `1/n`. Its hypothesis `φ₀ ≠ 0` becomes "`φ₀`
is a unit", which in a field is the same. The Catalan statement is
`(n+1)·Bₙ = C(2n,n)` in `nat`, with no division.

**Route.** The book's proof of Theorem A.2 (p. 732, display (15)) is
analytic: Cauchy's coefficient formula and a change of variable. The book
gives no formal proof; p. 733 points to combinatorial proofs by the cyclic
lemma (Note I.47, p. 75) and to Henrici [330, §1.9], which is not stored.
The route below is purely formal and uses no Laurent series. It is the
standard derivative argument, written here from memory and checked by hand
in this session; it has no locator.

1. Existence and uniqueness of `y` with `y = z·(φ∘y)`: the coefficient
   `n + 1` of `z·(φ∘y)` reads `y` only up to index `n`. Uniqueness is an
   induction on "equal below `d`". For existence iterate
   `Y ↦ z·(φ∘Y)` from `0`; the coefficient `n` is stable from step `n`.
2. Let `ψ` be the inverse of `φ` (`φ₀` is a unit) and `f := u·ψ`. Then
   `y∘f = u`: both `u` and `w := y∘f` solve `w = f·(φ∘w)` with
   `w₀ = 0`, by associativity of composition, and that equation has one
   solution by the argument of step 1.
3. Put `c := H∘y`. By step 2 and associativity, `c∘f = H`; the chain rule
   gives `(c'∘f)·f' = H'`.
4. Multiply by `φⁿ` and take `[u^(n−1)]`. Since `f^j = u^j·ψ^j`, the term
   `j` of `c'∘f` contributes `(j+1)·c_{j+1}·[u^m](φ^(m+1)·f')` with
   `m = n − 1 − j`, and nothing for `j ≥ n`.
5. The kernel `[u^m](φ^(m+1)·f')` is `1` for `m = 0` and `0` for
   `m ≥ 1`. Indeed `f' = ψ + u·ψ'` and `ψ' = −φ'·ψ²`, so for `m ≥ 1`
   the kernel is `[u^m]φ^m − [u^(m−1)](φ^(m−1)·φ')`, and `m` times this
   is `0` by the power rule `(φ^m)' = m·φ^(m−1)·φ'` and
   `[u^(m−1)] g' = m·[u^m] g`. Cancel `m` (characteristic zero).
6. Only `j = n − 1` survives: `[u^(n−1)](H'·φⁿ) = n·cₙ`. Take `H = u`
   for (12) and `H = u^k` for (13).
7. Catalan. Binary trees as an inductive type, sized by internal nodes,
   give `B = 1 + z·B²` by row (a). Then `y := B − 1` satisfies
   `y = z·(1 + y)²`, so `n·yₙ = [u^(n−1)](1+u)^(2n) = C(2n, n−1)`, and
   `(n+1)·C(2n,n−1) = n·C(2n,n)` gives `(n+1)·Bₙ = C(2n,n)`. General
   trees: `z·B` solves `G = z + G²`, hence `G_{n+1} = Bₙ` ((67)).
8. Cayley, series half. For the unique `T` with `T = z·(exp∘T)`:
   `n·[zⁿ]T = [u^(n−1)] expⁿ = [u^(n−1)] exp∘(n·u) = n^(n−1)/(n−1)!`,
   so `n!·[zⁿ]T = n^(n−1)` ((47)).
9. Cayley, counting half. A labelled class `T` of rooted trees with
   `T ≅ Z ⋆ SET(T)` gives `egf T = z·(exp ∘ egf T)` by row (b), and
   step 8 gives `Tₙ = n^(n−1)`.

**Lemmas in build order.** All names proposed.

1. `fps_fixpoint_unique`: for `f₀ = 0`, the equation `w = f·(φ∘w)` has at
   most one solution `w`.
2. `fps_lagrange_solution`: a series `y` with `y = z·(φ∘y)`.
3. `fps_lagrange_inverse`: `y∘(u·φ⁻¹) = u`.
4. `fps_deriv_coeff_npow`: `[u^(m−1)](φ^m)' = m·[u^m]φ^m` for `m ≥ 1`.
5. `lagrange_kernel`: step 5.
6. `lagrange_inversion`: `n·[zⁿ](H∘y) = [u^(n−1)](H'·φⁿ)` for `n ≥ 1`
   (L1 (14)).
7. `lagrange_inversion_coeff`: `n·yₙ = [u^(n−1)]φⁿ` (L1 (12), L2 (68));
   `lagrange_inversion_npow`: `n·[zⁿ]y^k = k·[u^(n−k)]φⁿ` for
   `1 ≤ k ≤ n` (L1 (13)).
8. `fps_binomial_coeff`: `[u^k](1 + u)^N = C(N,k)`.
9. `BinTree`, its size, `combclass_bintree`, `comb_ogf_bintree`:
   `B = 1 + z·B²`.
10. `nat_choose_central`: `(n+1)·C(2n, n−1) = n·C(2n, n)` for `n ≥ 1`.
11. `catalan_bintree`: `(n+1)·comb_count size n = C(2n, n)` (L3).
    `catalan_plane_tree`: plane trees with `n + 1` nodes are counted by
    the same number ((67)).
12. `cayley_series`: step 8 (L4 (47)).
13. (far) `RootedTree`, `rooted_tree_spec`: `T ≅ Z ⋆ SET(T)`;
    `cayley_rooted_trees`: `lab_count T n = n^(n−1)` for `n ≥ 1`.

**Already in Quince.**

- `Combinatorics/Binomial.v`: `binomial_theorem`
  (`npow (a + b) n = sum_range (binom_term a b n) (S n)`), usable in
  `fps F` once it is a commutative ring; lemma 8 is also a short
  induction with `nat_choose_succ`.
- `Combinatorics/BinomialCoefficient.v`: `nat_choose`, `nat_choose_succ`
  (holds by `idpath`), `nat_choose_factorial` and `nat_choose_sub`.
- `Statistics/CochranBasis.v`: `of_nat_inj_R` (injectivity of `of_nat`
  into the reals only). Passing from an identity in `F` back to `nat`
  needs the same for `Q` or for any `IsCharZero` field; not found.
- `Combinatorics/Forests.v`: `IsTree` on `SimpleGraph n` (connected and
  acyclic). These are unrooted trees on `Fin n`; nothing counts them.
- Prerequisites. The theorem (lemmas 1–7) needs only the power series
  row, sub-nodes (f1)–(f4), over a field of characteristic zero. Catalan
  needs (a2). The series half of Cayley needs (f5). The counting half of
  Cayley needs (b4) and a definition of rooted labelled trees. Section
  4's absent rows on binomial sums are not needed by this route.

**Obstacles.**

- No source for the formal proof is stored. Credit it as the standard
  derivative proof, written here; do not cite a locator for it.
- Step 5 cancels a positive natural, so the theorem needs `IsCharZero` (or
  a ring in which multiplication by a positive natural is injective). The
  identity is true in every commutative ring, but this proof does not
  show it.
- Plane trees as `node : list tree -> tree` are a nested inductive type;
  Rocq's generated induction principle is too weak. Define trees and
  forests mutually, or prove the count through `G = z·B` (step 7) and
  avoid induction on plane trees.
- `RootedTree` is not a structural recursion on the label type. Either
  define it by recursion on the number of labels, or as parent maps
  `L -> L + Unit` with one root and no cycles and then prove the
  decomposition. Both are substantial; keep it a far sub-node. The
  comparison with `Forests`' `IsTree` (F&S Note II.1, p. 99: unrooted
  trees number `n^(n−2)`) is farther still.
- The book's `φ₀ ≠ 0` is not needed for the formulas to be true (with
  `φ₀ = 0` the solution is `y = 0`), but the proof here uses `φ⁻¹`.
  Keep the hypothesis.

**Split.**

- (l1) Fixed points and the compositional inverse: lemmas 1–3. Needs
  (f3).
- (l2) The theorem: lemmas 4–7. L1, L2. Needs (f4).
- (l3) Catalan: lemmas 8–11. L3. Needs (a2), (a3).
- (l4) Cayley's series identity: lemma 12. L4 (47). Needs (f5).
- (l5, far) Rooted labelled trees and their count: lemma 13. L4 (44),
  (46). Needs (b4).

**Faults in the source.** None. Two points that are not faults: (69) on
p. 66 allows `k = 0` where Theorem A.2 asks `k > 0` (both hold for
`n ≥ 1`); and the text dump of p. 732 loses the sign in `φ₀ ≠ 0`, which
the rendered page shows.

**Checked against.** F&S, pp. 35, 65–67, 75, 99, 127–128, 732–733 (rendered
pages). The formal-derivative proof of the route is from memory and was
re-derived by hand, not read in a source. The Quince declarations named were
found by `git grep` at `1fdfd005`; nothing was typechecked.

## Parameters and bivariate generating functions

**Statements.** F&S chapter III.

- P1. Definition III.1, p. 153: for an array `(f_{n,k})` the ordinary
  bivariate generating function is `f(z,u) = Σ_{n,k} f_{n,k} zⁿ u^k`,
  and the exponential one has `zⁿ/n!`; the horizontal generating
  functions are `fₙ(u) := Σ_k f_{n,k} u^k`.
- P2. (7), p. 156: `ωₙ = 1` for ordinary, `ωₙ = n!` for exponential.
  Definition III.2, p. 156: a parameter is a function `χ` from `A` to
  `Z≥0`; `A_{n,k} = card{α ∈ A | |α| = n, χ(α) = k}`;
  `A(z,u) := Σ_{n,k≥0} A_{n,k}·(zⁿ/ωₙ)·u^k`. p. 157:
  `Aₙ = ωₙ·[zⁿ] A(z,1)`.
- P3. (8), p. 157: `P_{Aₙ}(χ = k) = A_{n,k}/Aₙ`. Proposition III.1,
  p. 157: `Σ_k P_{Aₙ}(χ = k)·u^k = [zⁿ]A(z,u) / [zⁿ]A(z,1)`.
- P4. Proposition III.2, pp. 158–159:
  `E_{Aₙ}(χ(χ−1)⋯(χ−r+1)) = [zⁿ]∂ᵤʳA(z,u)|_{u=1} / [zⁿ]A(z,1)`; in
  particular `E_{Aₙ}(χ) = [zⁿ]∂ᵤA(z,u)|_{u=1} / [zⁿ]A(z,1)` and
  `E_{Aₙ}(χ²) = [zⁿ]∂ᵤ²A(z,u)|_{u=1} / [zⁿ]A(z,1)`
  `+ [zⁿ]∂ᵤA(z,u)|_{u=1} / [zⁿ]A(z,1)`; and
  `V(χ) = σ(χ)² = E(χ²) − E(χ)²`.
- P5 (cumulated value). p. 159:
  `Ωₙ^(1) ≡ ωₙ·[zⁿ]∂ᵤA(z,u)|_{u=1} = Σ_{α∈Aₙ} χ(α) ≡ Aₙ·E_{Aₙ}(χ)`.
- P6 (inherited parameters). Definition III.5, p. 165; Theorem III.1,
  pp. 165–166: the rules of Theorem I.1 hold for multivariate generating
  functions, among them `A = B + C ⟹ A(z) = B(z) + C(z)`,
  `A = B × C ⟹ A(z) = B(z)·C(z)`, `A = SEQ(B) ⟹ A(z) = 1/(1 − B(z))`,
  with `z` the vector of variables. (22), p. 167: marking each component,
  `C = SEQ(μ SEQ_{≥1}(Z)) ⟹ C(z,u) = 1/(1 − u·I(z))`.
- P7 (example). Example III.5, pp. 166–168: for compositions with `χ` the
  number of summands, (21)
  `C(z,u) = 1/(1 − I(z,u)) = 1/(1 − u·z/(1−z)) = (1 − z)/(1 − z(u+1))`;
  `[zⁿu^k] (1 − z)/(1 − (1+u)z) = C(n,k) − C(n−1,k) = C(n−1,k−1)`;
  `∂ᵤC(z,u)|_{u=1} = z(1 − z)/(1 − 2z)²`; the mean number of parts is
  `(1/2^(n−1))·[zⁿ] z(1−z)/(1−2z)² = (n+1)/2` for `n ≥ 1`.

Departure. The row is stated for ordinary generating functions
(`ωₙ = 1`). The bivariate series is a series in `z` whose coefficients are
polynomials in `u`. The quotients in P3–P4 are stated multiplied out, or
in `Q` under the hypothesis `0 < Aₙ`, which the book leaves implicit.

**Route.** Written here, following chapter III.

1. A parameter is `χ : A -> nat` on a class of row (a). Then
   `A_{n,k}` is the `fcard` of the detachable subset `χ = k` of the fibre
   of size `n`.
2. The horizontal generating function is a polynomial because the fibre is
   finite: `Pₙ(u) := Σ_{α of size n} u^χ(α)`, an `fsum` in `poly R` of
   powers of `var`. The bivariate generating function is `n ↦ Pₙ` in
   `fps (poly R)`, a ring by the power series row applied to
   `iscommutativering_poly`.
3. Evaluation at `u = 1` is the ring map `peval`; applied per coefficient
   it sends the bivariate series to the OGF: `Pₙ(1) = Aₙ`.
4. Add a formal derivative for polynomials (absent in `Algebra/`). Then
   `Pₙ'(1) = Σ_α χ(α)` (P5) and `Pₙ''(1) = Σ_α χ(α)(χ(α) − 1)`, because
   the derivative of `u^c` at `1` is `c` and `fsum` is additive.
5. Mean and variance are the finite sums divided by `Aₙ` in `Q`; P4 for
   `r = 1, 2` follows from step 4.
6. Inherited parameters: the proofs of row (a)'s sum, product and
   sequence rules repeat with `u^χ` carried along, since
   `u^(a+b) = u^a·u^b`.
7. Example: compositions by number of parts; the mean statement is
   `2·Σ_α χ(α) = (n+1)·2^(n−1)` for `n ≥ 1`.

**Lemmas in build order.** All names proposed.

1. `pderiv` on `poly R`, with
   `pcoeff (pderiv P) n = of_nat (S n) * pcoeff P (S n)`; additivity;
   `pderiv_var_npow_eval_one`: the derivative of `var^c` evaluates to
   `of_nat c` at `1`; the second derivative to `of_nat (c·(c−1))`.
2. `param_count size χ n k` (the `A_{n,k}` of P2); `param_poly size χ n`
   (the horizontal polynomial); `param_poly_coeff`:
   `pcoeff (param_poly n) k = of_nat (param_count n k)`.
3. `param_bgf` in `fps (poly R)`; `param_bgf_eval_one`: evaluating each
   coefficient at `1` gives `comb_ogf` (P2, p. 157).
4. `param_total size χ n := Σ_{α of size n} χ(α)`;
   `param_poly_deriv_one`: `Pₙ'(1) = of_nat (param_total n)` (P5).
5. `param_poly_deriv2_one`: `Pₙ''(1) = Σ_α χ(α)(χ(α)−1)`.
6. `param_mean`, `param_variance` in `Q` for `0 < Aₙ`;
   `param_mean_bgf` and `param_second_moment_bgf` (P4, `r = 1, 2`).
7. `param_bgf_sum`, `param_bgf_prod`, `param_bgf_seq` (P6);
   `param_bgf_seq_mark`: `C(z,u)·(1 − u·B(z)) = 1` ((22)).
8. `composition_parts_count`: `C(n−1,k−1)` compositions of `n ≥ 1` with
   `k` parts; `composition_parts_mean` (P7).

**Already in Quince.**

- `Algebra/PolyRing.v`: `iscommutativering_poly`.
  `Algebra/Polynomial.v`: `poly`, `pcoeff`, `var`, `const`.
  `Algebra/PolyEval.v`: `peval`, `isringhom_peval`, `eval`.
- `Analysis/RealPoly.v`: `rpoly_deriv`, a derivative of real coefficient
  lists only. `Algebra/` has no polynomial derivative.
- `Combinatorics/FiniteSum.v`: `fsum`, `fsum_hom`.
  `Combinatorics/Counting.v`: `indicator`, `fcard_decidable_hprop`,
  `fin_nat_bound`. `Combinatorics/FiniteSubset.v`:
  `finite_detachable_subset`.
- Prerequisites. The row's "needs (a)" is right; it also needs sub-node
  (f1) of the power series row over `poly R`, and the polynomial
  derivative of lemma 1. Whether `Probability/` has an expectation over a
  finite type with the uniform measure was not checked; state mean and
  variance as finite sums first.

**Obstacles.**

- Division by `Aₙ`: constructively the quotient needs `0 < Aₙ` as a
  hypothesis (decidable, since `Aₙ` is a number). Prefer the multiplied
  forms `Aₙ·E(χ) = Pₙ'(1)`.
- `fps (poly R)` puts a quotient type under a function type; equality of
  bivariate series needs `Funext` as in the power series row.
- A general `r` in P4 needs iterated derivatives and falling factorials;
  do `r = 1, 2` first, which is all the row asks.
- Pitfalls entries: "Other tactics: arguments, names and unification"
  (`Quotient_rec` unification, when lifting `pderiv` through `poly`).

**Split.**

- (p1) The formal derivative of polynomials and its value at `1`:
  lemma 1. Belongs in `Algebra/` (`PolyDeriv.v`).
- (p2) Parameters, the horizontal polynomial, the bivariate series,
  `u = 1`: lemmas 2, 3. P1, P2. Needs (a1), (f1).
- (p3) Cumulated value, mean, second moment, variance: lemmas 4–6. P3,
  P4, P5.
- (p4) Inherited parameters for sum, product, sequence: lemma 7. P6.
  Needs (a2), (a3).
- (p5) Compositions by number of parts: lemma 8. P7.

**Faults in the source.** None found in the pages cited.

**Checked against.** F&S, pp. 153, 156–159, 165–168 (rendered pages). The
Quince declarations named were found by `git grep` at `1fdfd005`; nothing
was typechecked.

## Real asymptotics

Ready now. The prerequisite, section 5's power series (a), is present
(`Analysis/Radius`, `PowerSeriesTerms`, `PowerSeries`).

**Statements.**

1. The radius (the book, Note IV.4, pp. 230–231). For `f(z) = Σ fₙ zⁿ`,
   `R` is the supremum of all `x ≥ 0` such that `{fₙ xⁿ}` is bounded; for
   `|z| < R` the sequence `fₙ zⁿ` tends geometrically to `0`, and for
   `|z| > R` it is unbounded. Quince's `Analysis/Radius.is_radius` is
   this definition (a least upper bound of the `r ≥ 0` with `|aₙ| rⁿ`
   bounded), so nothing is to be defined.
2. Exponential order (the book, section IV.3.2, p. 243).
   `aₙ ⋈ Kⁿ` iff `lim sup |aₙ|^(1/n) = K`; then for any `ε > 0`,
   (i) `|aₙ| > (K − ε)ⁿ` infinitely often and (ii) `|aₙ| < (K + ε)ⁿ` for
   all but finitely many `n`.
3. Growth from the radius (the book, (17), p. 244, proved in Note IV.14,
   p. 244). If the series of `f` at `0` has radius of convergence `R`,
   then `fₙ ⋈ (1/R)ⁿ`.
4. Saddle-point bounds (the book, Proposition IV.1, p. 246). Let `f` be
   analytic in `|z| < R` with `0 < R ≤ ∞`, and `M(f; r) := sup_{|z|=r} |f(z)|`
   for `r ∈ (0, R)`. Then for any `r ∈ (0, R)`,
   (18) `[zⁿ] f(z) ≤ M(f; r) / rⁿ`, implying
   `[zⁿ] f(z) ≤ inf_{r ∈ (0,R)} M(f; r) / rⁿ`. If in addition `f` has
   non-negative coefficients at `0`, then (19) `[zⁿ] f(z) ≤ f(r) / rⁿ`,
   implying `[zⁿ] f(z) ≤ inf_{r ∈ (0,R)} f(r) / rⁿ`.
5. The best radius and one instance (the book, p. 247). The `s` giving
   the best bound in (19) solves (20) `s f′(s) / f(s) = n`. The instance:
   `1/n! ≡ [zⁿ] eᶻ ≤ eⁿ / nⁿ`.
6. A suboptimal bound (the book, Note IV.16, p. 247). Let `f` be analytic
   in `|z| < 1` with non-negative coefficients, and `f(x) ≤ (1 − x)^(−β)`
   for some `β ≥ 0` and all `x ∈ (0, 1)`. Then `[zⁿ] f(z) = O(n^β)`.
7. The same bound in chapter VIII (the book, Corollary VIII.1, p. 549).
   Let `G`, not a polynomial, be analytic at `0` with non-negative
   coefficients and radius of convergence `R ≤ +∞`, with `G(R⁻) = +∞`.
   Then (10) `[zⁿ] G(z) ≤ G(ζ) / ζⁿ`, with `ζ ∈ (0, R)` the unique root of
   `ζ G′(ζ) / G(ζ) = n + 1`.

Departures in what Quince should prove, all deliberate:

- Statement 2 is taken in its two-sided form, not as a `lim sup`. For
  `K ≥ 0` say `a` has *exponential order at most* `K` when for every
  `s > K`, eventually `|aₙ| < sⁿ`, and *at least* `K` when for every `s`
  with `0 ≤ s < K`, `sⁿ < |aₙ|` for infinitely many `n`. The source's
  `K ± ε` becomes `s`, and `0 ≤ s` avoids negative bases.
- Statement 3 is proved against `is_radius a ρ` with `0 < ρ` and
  `K = 1/ρ`. The cases `ρ = 0` (order at least every `K`) and infinite
  radius (`ps_bounded a r` for every `r > 0`; order at most every
  `K > 0`) are separate lemmas, because `1/R` is not a real there.
- Statement 4 (19) is proved from convergence of the real series at `r`:
  `0 ≤ aₖ` for all `k`, `0 < r` and `Σ aₖ rᵏ = s` give `aₙ ≤ s / rⁿ`. This
  is the hypothesis the book's second, direct proof uses; it needs no
  analytic function. (18) is already Quince's `cauchy_estimate`.
- Statement 7 needs nothing beyond (19): Quince proves (19) for every
  `r`, and `ζ` is one such `r`. The equations in 5 and 7 differ (`n`
  against `n + 1`) because (20) minimises `f(s)/sⁿ` while (10) takes the
  saddle point of `G(z) z^(−n−1)`. Existence and uniqueness of `ζ` are a
  later sub-node.

**Route.**

1. Upper half (on the cuts every step here takes `ExcludedMiddle`): from `ps_bounded a r` with `0 < r`,
   `coef_bound` gives `|aₙ| ≤ M / rⁿ`; for `s > 1/r` the ratio `(rs)ⁿ`
   exceeds `M` eventually, by `pow_bernoulli` and the Archimedean
   property, so eventually `|aₙ| < sⁿ`.
2. Upper half from the radius: given `s > 1/ρ`, `lub_approx` gives `r` in `radius_set a` with
   `1/s < r ≤ ρ`; apply step 1.
3. Lower half, the kernel: if eventually
   `|aₙ| ≤ sⁿ` with `0 ≤ s` and `sρ < 1`, pick `r > ρ` with `rs ≤ 1`; then
   `|aₙ| rⁿ ≤ 1` from some `N` on, the first `N` terms are bounded by
   their sum, so `ps_bounded a r`, so `r ≤ ρ` by the upper-bound half of
   `is_radius`: a contradiction. So "eventually `|aₙ| ≤ sⁿ`" is false.
4. Lower half: `infinitely_of_not_eventually` (the other use of
   `ExcludedMiddle`) with `P n := |aₙ| ≤ sⁿ` and `Q n := sⁿ < |aₙ|`; its
   hypothesis `~ Q n -> P n` is `Rle_lt_dec`.
5. Saddle bound: `aₙ rⁿ` is one term of a partial sum of non-negative
   terms (`sum_term_le`), and a partial sum of a non-negative series is
   at most its sum (`sum_range_le_lim`); divide by `rⁿ > 0`.
6. Instance: `exps_sum (INR n)` is `Σ nᵏ/k! = exps n`; step 5 at `r = n`
   gives `1/n! ≤ exp n / nⁿ` for `n ≥ 1`, with `exp_is_series` to pass
   from `exps` to `exp`.
7. Note IV.16: step 5 at `r = 1 − 1/n` gives
   `aₙ ≤ n^β (1 − 1/n)^(−n) ≤ 2e · n^β` for `n ≥ 2`. The constant `2e` is
   this hint's, not the book's; it comes from
   `(1 + 1/m)^m ≤ e` (`exp_ineq1_le`) with `m = n − 1`.

The book's Note IV.14 argues the lower half by convergence of
`Σ |fₙ| (R + ε/2)ⁿ`; step 3 uses boundedness directly, which is all
`is_radius` speaks of.

**Lemmas in build order.**

1. `pow_gt_eventually`: for `1 < x` and any `M`, eventually `M < xⁿ`.
   (Not found under `pow_infinity`, `Pow_x_infinity`, `pow_unbounded`;
   `Analysis/ProductDivergent.cv_infty` may already give it.)
2. `exp_order_upper_of_bounded`: `0 < r`, `ps_bounded a r`, `1/r < s`
   give: eventually `|aₙ| < sⁿ`.
3. `ps_bounded_of_eventually_le`: `0 ≤ s`, `0 ≤ r`, `r s ≤ 1`, and
   eventually `|aₙ| ≤ sⁿ`, give `ps_bounded a r`.
4. `exp_order_not_eventually`: `is_radius a ρ`, `0 ≤ s`, `s ρ < 1` give
   that "eventually `|aₙ| ≤ sⁿ`" is false. No `ExcludedMiddle`.
5. `exp_growth_upper` (under `ExcludedMiddle`): `is_radius a ρ`,
   `0 < ρ`, `1/ρ < s` give: eventually `|aₙ| < sⁿ`.
6. `exp_growth_lower` (under `ExcludedMiddle`): `is_radius a ρ`,
   `0 ≤ s`, `s ρ < 1` give: `sⁿ < |aₙ|` infinitely often. With `ρ = 0`
   this is the case of radius zero.
7. `exp_growth_of_radius`: 5 and 6 together, as statement 3.
8. `exp_growth_entire`: if `ps_bounded a r` for every `r > 0`, then for
   every `s > 0`, eventually `|aₙ| < sⁿ`. No `ExcludedMiddle`.
9. `saddle_bound`: `0 ≤ aₖ` for all `k`, `0 < r`,
   `infinite_sum (fun k => aₖ rᵏ) s` give `aₙ ≤ s / rⁿ`.
10. `saddle_bound_exp`: for `n ≥ 1`, `1/n! ≤ exp n / nⁿ`.
11. `saddle_bound_power`: `0 ≤ aₖ`; for every `x ∈ (0,1)` the series
    `Σ aₖ xᵏ` has a sum at most `(1 − x)^(−β)`, `β ≥ 0`; then
    `aₙ ≤ 2e · n^β` for `n ≥ 2`. State it first for a natural number `β`
    with `pow`, then for real `β` with `Rpower`.

**Already in Quince.**

- `Analysis/Radius.v`: `ps_bounded a r` (a bound `M` with
  `|aₙ| rⁿ ≤ M` for all `n`, under `merely`), `radius_set`,
  `is_radius a ρ := is_lub (radius_set a) ρ`, `radius_exists`,
  `radius_nonneg`, `radius_outside`, `radius_inside`, all under
  `ExcludedMiddle`.
- `Analysis/PowerSeriesTerms.v`: `coef_bound`, which is
  `|aₖ| ≤ M / rᵏ` from `|aₙ| rⁿ ≤ M` and `0 < r`.
- `Analysis/IntervalCover.v`: `lub_approx` (under `ExcludedMiddle`): a
  least upper bound `l` of `E` and `ε > 0` give, merely, a member of `E`
  above `l − ε`.
- `Reals/Completeness.v`: `completeness`, `is_lub`. `Reals/Derived.v`:
  `Rle_lt_dec`. `Reals/Pow.v`: `pow_bernoulli`, `pow_lt`, `pow_incr`.
- `Combinatorics/InfinitelyOften.v`: `infinitely`,
  `infinitely_of_not_eventually` (under `ExcludedMiddle`).
- `Topology/FilterConstructions.v`: `eventually`.
- `Analysis/RatioTest.v`: `sum_term_le`. `Analysis/AbsoluteSeries.v`:
  `sum_range_le_lim`. `Analysis/Series.v`: `infinite_sum`.
- `Analysis/ExpSeries.v`: `exp_coef`, `exp_term`, `exps_sum`.
  `Analysis/Exp.v`: `exp_is_series`, `exp_ineq1_le`.
- `Complex/CCoefficient.v`: `cauchy_estimate`, the bound
  `Cmod a ≤ M / rᵏ` from the coefficient integral on the circle and a
  bound `M` of `|f|` there; this is (18).
- `Analysis/ComplexPowerSeries.v`: `C_radius_outside`,
  `C_radius_inside` restate the radius for complex coefficients through
  `fun k => Cmod (a k)`; the growth lemmas above apply to that sequence.

Missing: a `lim sup` of a real sequence and a real `n`-th root, so the
identity `lim sup |aₙ|^(1/n) = 1/R` itself. It waits on section 5's
"Bolzano–Weierstrass (b)" and overlaps section 5's absent "Complex
numbers (b5)" (the root test when the limit exists). No statement of
this row is present in Quince or in another section's map.

**Obstacles.**

- `ExcludedMiddle` enters exactly twice (route steps 2 and 4). Lemmas
  1–4, 8–11 need none; say so in the file headers.
- `eventually` takes a family of `HProp`; `infinitely` takes a family of
  types. Keep `|aₙ| < sⁿ` as the order relation on `R`, which is an
  `HProp`.
- `pitfalls.md`, "Notations" (numerals and `≤` at `nat` under
  `hierarchy_scope`), "ring_paths and field_paths" (`pow x (S n)`
  against `x * pow x n`), and "Other tactics: cbn, rewrite, change and
  apply" (`INR (S k)`, `sum_range f (S n)`) apply.
- `infinite_sum` is stated with `sum_f_R0` (`N + 1` terms) and
  `sum_range_le_lim` with `sum_range` (`n` terms); mind the shift.

**Split.**

1. `AnalyticCombinatorics/ExpGrowth`: lemmas 1–8. Locators: Note IV.4,
   pp. 230–231; section IV.3.2, p. 243; (17) and Note IV.14, p. 244.
2. `AnalyticCombinatorics/SaddleBound`: lemmas 9–11. Locators:
   Proposition IV.1, p. 246; p. 247; Note IV.16, p. 247.
3. Later, not ready: the `lim sup` form (after section 5's `lim sup`
   row and an `n`-th root); the infimum over `r` and the root `ζ` of
   Corollary VIII.1, p. 549 (needs the derivative of a power series,
   `Analysis/PowerSeries.ps_derivative`, and a monotonicity argument for
   `s f′(s)/f(s)`); the analytic form, Theorem IV.7, p. 244, which
   belongs to the next row.

**Faults in the source.**

- The book, proof of Proposition IV.1, p. 246, last display: the term
  after `fₙ` is printed `fₙ₊₁ / r^(n+1)`; it should be `fₙ₊₁ r`. Checked
  on the rendered page and by expanding `f(r)/rⁿ = Σₖ fₖ r^(k−n)`, whose
  earlier printed terms `f₀/rⁿ, …, fₙ₋₁/r` follow that pattern. The
  statement is unaffected.

**Checked against.** F&S, pp. 230–231, 243–244, 246–247, 549 (rendered
pages). The Quince declarations named were found by `git grep` at
`1fdfd005`; nothing was typechecked.

## Meromorphic asymptotics

Ready in part. The prerequisite, section 25's residue row ("Laurent
series (b)"), is present: `Complex/CResidue`, `CResidueTheorem`. The
general theorem for rational functions waits for three absent rows:
section 9's "Polynomials over a commutative ring (b)" (partial
fractions over a field), section 25's "The fundamental theorem of
algebra (a3)" (the decomposition of every `f/q` over `C`), and this
section's first row.

**Statements.**

1. Definitions (the book). Analytic at a point: Definition IV.1, p. 230.
   Meromorphic at `z₀`, pole of order `M`, residue `Res[h(z); z = z₀]` as
   the coefficient `h₋₁` of (10) `h(z) = Σ_{n ≥ −M} hₙ (z − z₀)ⁿ`:
   Definition IV.3, p. 233.
2. Cauchy's residue theorem (Theorem IV.3, p. 234) and Cauchy's
   coefficient formula (Theorem IV.4, p. 237): for `f` analytic in a
   region containing `0` and `λ` a positively oriented simple loop
   around `0` in it, `fₙ ≡ [zⁿ] f(z) = (1/(2iπ)) ∫_λ f(z) dz / z^(n+1)`.
3. Boundary singularities (Theorem IV.5, p. 240). A function analytic at
   the origin whose expansion there has a finite radius of convergence
   `R` has a singularity on `|z| = R`.
4. Pringsheim's theorem (Theorem IV.6, p. 240; proof in Note IV.13,
   pp. 240–242). If `f` is representable at the origin by a series with
   non-negative coefficients and radius of convergence `R`, then the
   point `z = R` is a singularity of `f`.
5. Exponential growth formula (Theorem IV.7, p. 244). If `f` is analytic
   at `0` and `R := sup { r ≥ 0 | f is analytic in |z| < r }`, then
   `fₙ ⋈ (1/R)ⁿ`; for non-negative coefficients one can also take
   `R := sup { r ≥ 0 | f is analytic at all points of 0 ≤ z < r }`.
6. Rational functions (Theorem IV.9, p. 256). If `f` is rational,
   analytic at zero, with poles `α₁, …, αₘ`, there are polynomials
   `Π₁, …, Πₘ` with, for `n` larger than some fixed `n₀`,
   (28) `fₙ = Σ_{j=1}^m Πⱼ(n) αⱼ⁻ⁿ`; the degree of `Πⱼ` is the order of the
   pole at `αⱼ` minus one. The proof uses
   `[zⁿ] 1/(z − α)^r = ((−1)^r / α^r) C(n + r − 1, r − 1) α⁻ⁿ`.
7. Fibonacci (p. 256). `F(z) = z / (1 − z − z²)`, with poles
   `(−1 ± √5)/2`, and
   `Fₙ = φⁿ/√5 − φ̄ⁿ/√5 = φⁿ/√5 + O(1/φⁿ)`, `φ = (1 + √5)/2`, `φ̄` its
   conjugate.
8. Meromorphic functions (Theorem IV.10, p. 258). Let `f` be meromorphic
   at all points of `|z| ≤ R` with poles `α₁, …, αₘ`, analytic at all
   points of `|z| = R` and at `z = 0`. Then there are `m` polynomials
   `Πⱼ` with (29) `fₙ = Σ_{j=1}^m Πⱼ(n) αⱼ⁻ⁿ + O(R⁻ⁿ)`, and the degree of
   `Πⱼ` is the order of the pole at `αⱼ` minus one. Effective form (Note
   IV.27, p. 259): the error `εₙ` satisfies `|εₙ| ≤ R⁻ⁿ sup_{|z|=R} |f(z)|`.
   From the second proof (p. 259): if `f(z) ∼ c/(z − a)` as `z → a`, then
   `Res(f(z) z^(−n−1); z = a) = c / a^(n+1)`.
9. Derangements (p. 225). `g(z) = exp(−z)/(1 − z)`,
   `gₙ = 1/0! − 1/1! + ⋯ + (−1)ⁿ/n!`, and (2) `gₙ ∼ e⁻¹`. Generalised
   (Example IV.9, p. 261):
   (33) `[zⁿ] e^(−z − z²/2 − ⋯ − zᵏ/k) / (1 − z) = e^(−Hₖ) + O(R⁻ⁿ)` for any
   `R > 1`.
10. Surjections (Example IV.1, p. 242; Example IV.7, pp. 259–260).
    `R(z) = (2 − eᶻ)⁻¹` has simple poles at `χₖ = log 2 + 2ikπ`;
    `R(z) ∼ −(1/2)(z − log 2)⁻¹` at the dominant pole;
    `Rₙ ≡ n! [zⁿ] R(z) ∼ ξ(n) := (n!/2) (1/log 2)^(n+1)`; and
    (32) `Rₙ/n! ∼ (1/2)(1/log 2)^(n+1) + O(6⁻ⁿ)`, there being no other pole
    in `|z| ≤ 6`.
11. Supercritical sequences (chapter V: Definition V.1 and Theorem V.1,
    p. 294). Let `F` and `G` have non-negative coefficients and be
    analytic at `0`, with `G(0) = 0` and `F(z) = (1 − G(z))⁻¹`. Let the
    relation be supercritical, meaning `G(ρ_G) > 1` for `ρ_G` the radius
    of convergence of `G`, and let `G` be strongly aperiodic, meaning no
    integer `d ≥ 2` has `G(z) = h(z^d)` with `h` analytic at `0`. Then
    `[zⁿ] F(z) = (1/(σ G′(σ))) σ⁻ⁿ (1 + O(Aⁿ))`, with `σ` the root
    in `(0, ρ_G)` of `G(σ) = 1` and `A` a number less than `1`. A later
    target; listed so the row's "chapters IV–V" is covered.

Departures in what Quince should prove, all deliberate:

- Quince has no notion of singularity or analytic continuation. State
  statement 4 positively: a holomorphic `g` on a disc about `ρ` that
  agrees with `f` on the overlap forces `ps_bounded a (ρ + h)`; the
  theorem as printed is then "with `is_radius a ρ`, no such `g`
  exists".
- Statement 8 is proved for simple poles, with the explicit error of
  Note IV.27 in place of `O(R⁻ⁿ)`. A simple pole is given in the shape
  of Quince's `IsPole` with order one: `f = gⱼ/(z − αⱼ)` near `αⱼ`, `gⱼ`
  holomorphic; then `cⱼ := gⱼ(αⱼ)` and `Πⱼ` is the constant `−cⱼ/αⱼ`.
- Statement 10 is proved with radius `3`, not `6`: locating the poles
  needs `|Im z| < 2π`, and Quince's only bound is
  `Analysis/Pi.pi_bounds : 2 ≤ π ≤ 4`. The book's `6` needs `3 < π`.
- Statement 9, first part, is proved with the explicit bound
  `|gₙ − e⁻¹| ≤ 2/(n+1)!`, which is this hint's (a geometric majorant of
  the tail); the sharper `1/(n+1)!` needs the alternating-series
  estimate, which was not found in `Analysis/`.

**Route.**

Rational and elementary (no complex analysis):

1. Fibonacci. Define `fib` by its recurrence. Prove Binet's formula
   `√5 · Fₙ = φⁿ − φ̄ⁿ` by two-step induction from `φ² = φ + 1` and
   `φ̄² = φ̄ + 1`; then `|Fₙ − φⁿ/√5| = |φ̄|ⁿ/√5` and `φ̄ = −1/φ` give the
   `O(1/φⁿ)` term exactly, and `Fₙ √5 / φⁿ → 1` by `pow_lt_1_zero`. The
   generating function identity `(1 − z − z²) F(z) = z` is a statement
   in the formal power series ring of this section's first row.
2. Derangements. `gₙ = Σ_{k ≤ n} (−1)ᵏ/k!` is the coefficient of
   `exp(−z) · (1 − z)⁻¹` because multiplying by `(1 − z)⁻¹` takes partial
   sums (first row). `exps_sum (−1)` gives `Σ (−1)ᵏ/k! = e⁻¹`; bound the
   tail by `Σ_{k > n} 1/k! ≤ 2/(n+1)!`.
3. Newton's expansion. In the formal power series ring over a field,
   `(1 − c z)^(−r)` has coefficients `C(n + r − 1, r − 1) cⁿ`, by induction
   on `r`. Theorem IV.9 for a function *given* as
   `Q + Σ c_{α,r} / (z − α)^r` follows by linearity for `n > deg Q`.
   The expansion exists for every `N/D` with `D(0) ≠ 0`: section 25's
   row (a3) gives it over `C`, and section 9's `pfrac_ringhom` carries
   it to power series (sub-node E).

Meromorphic (under `ExcludedMiddle`, as all of `Complex/` beyond
derivatives is):

4. Coefficient formula on circles. For `f` holomorphic on
   `Cdisc 0 R0` with `f z = Σ aₙ zⁿ` near `0`: `Ccircle_coef` gives the
   integral of `f z / z^(n+1)` over `|z| = r` as `2πi · a′`;
   `holomorphic_analytic` shows the `a′` are Taylor coefficients;
   `C_ps_unique` gives `a′ = aₙ`. So `IsResidue (f z / z^(n+1)) 0 aₙ`.
5. Residue at a simple pole. If `f = g/(z − α)` near `α ≠ 0`, apply
   `cauchy_integral_formula_center` to `g z / z^(n+1)` on small circles
   about `α`: `IsResidue (f z / z^(n+1)) α (g α / α^(n+1))`.
6. `residue_theorem_circle` on `|z| = R` with the list `0, α₁, …, αₘ`:
   the integral of `f z / z^(n+1)` is
   `2πi (aₙ + Σⱼ cⱼ / αⱼ^(n+1))`.
7. `cauchy_estimate` with centre `0`, `k = n` and that value gives
   `Cmod (aₙ + Σⱼ cⱼ / αⱼ^(n+1)) ≤ M / Rⁿ`, `M` a bound of `|f|` on
   `|z| = R`. This is (29) with Note IV.27's error.
8. Surjections. `eʷ − 1 = w E(w)` with `E(w) = Σ wᵏ/(k+1)!` entire and
   `E(0) = 1`, so `2 − eᶻ = −2 (z − log 2) E(z − log 2)` and
   `g(z) = −1/(2 E(z − log 2))`, `g(log 2) = −1/2`. A zero of `2 − eᶻ`
   has `e^(Re z) cos(Im z) = 2`, `e^(Re z) sin(Im z) = 0`
   (`Cexp_Re_Im`), hence `cos(Im z) = 1`; with `|Im z| ≤ 3 < 2π` this
   forces `Im z = 0` (`cos_decreasing_pi`, `cos_pi_minus`,
   `sin_cos_neg`), then `Re z = ln 2`. Step 7 at `R = 3` gives
   `|rₙ − (1/2)(ln 2)^(−n−1)| ≤ M / 3ⁿ`.

Pringsheim (under `ExcludedMiddle`):

9. Put `z₀ := ρ − h` with `0 < h < ρ` and `3h < s`. The disc
   `Cdisc z₀ (s − h)` lies in `Cdisc ρ s`, and `s − h > 2h`. Expand `g`
   at `z₀` on a radius `r′` with `2h < r′ < s − h`
   (`holomorphic_analytic`): `g z = Σ bₘ (z − z₀)ᵐ`, and
   `Σ |bₘ| (2h)ᵐ` converges (`analytic_coef_bounded`, `C_abel_abs`).
10. Identify `bₘ`. Near `z₀`, `g = f`, so their derivatives of every
    order at `z₀` agree (`C_limit_near_ext`,
    `C_derivable_pt_lim_unique`). Differentiating `Σ aₙ zⁿ` termwise `m`
    times (`C_ps_derivable`, iterated) and the series of `g` likewise
    gives `bₘ = Σ_{n ≥ m} C(n, m) aₙ z₀^(n−m)`, a convergent series of
    non-negative reals.
11. For each `N`, expand `(ρ + h)ⁿ = (z₀ + 2h)ⁿ` by the finite binomial
    theorem and swap the two finite sums (`fold_range_swap`):
    `Σ_{n ≤ N} aₙ (ρ + h)ⁿ = Σ_{m ≤ N} (2h)ᵐ Σ_{m ≤ n ≤ N} C(n, m) aₙ z₀^(n−m)
    ≤ Σ_{m ≤ N} bₘ (2h)ᵐ ≤ Σₘ bₘ (2h)ᵐ`. Each term `aₙ (ρ + h)ⁿ` is at
    most that sum, so `ps_bounded a (ρ + h)`.

Step 11 departs from the book's Note IV.13, which reorganises a
convergent double series of positive terms; here only finite sums are
swapped and one inequality is used, so no theorem on double series is
needed.

**Lemmas in build order.**

Sub-node A (elementary):

1. `fib_binet`: `√5 · Fₙ = φⁿ − φ̄ⁿ`.
2. `fib_error`: `|Fₙ − φⁿ/√5| = (1/φ)ⁿ/√5`; `fib_equiv`:
   `Fₙ √5 / φⁿ → 1`.
3. `derangement_coef_limit`: with `gₙ := Σ_{k ≤ n} (−1)ᵏ/k!`,
   `|gₙ − exp (−1)| ≤ 2/(n+1)!`, hence `gₙ → exp (−1)`.
4. `fps_inv_linear_pow_coef` (in the first row's ring; that row's names
   are not known to this hint): the coefficient of `zⁿ` in
   `(1 − c z)^(−r)` is `C(n + r − 1, r − 1) cⁿ`, for `r ≥ 1`.
5. `rational_coef_of_partial_fractions`: for a series equal to
   `Q + Σ_i cᵢ (1 − z/αᵢ)^(−rᵢ)`, `Q` a polynomial, and `n > deg Q`,
   `fₙ = Σ_i cᵢ C(n + rᵢ − 1, rᵢ − 1) αᵢ⁻ⁿ`.
6. `rational_coef_dominant`: in 5 with all `rᵢ = 1` and
   `|α₁| < |αᵢ|` for `i ≥ 2`, `fₙ α₁ⁿ → c₁`.

Sub-node B (meromorphic, simple poles):

7. `cauchy_coefficient_circle`: for `f` holomorphic on `Cdisc 0 R0`,
   `f z = Σ aₙ zⁿ` on a smaller disc, and `0 < r < R0`, the path
   integral of `f z / z^(n+1)` around `|z| = r` is `2πi aₙ`.
8. `isresidue_coef_zero`: under 7's hypotheses,
   `IsResidue (fun z => f z / z^(n+1)) 0 aₙ`.
9. `isresidue_simple_pole_shift`: `α ≠ 0`, `g` holomorphic near `α`,
   `f = g/(z − α)` near `α` off `α`, give
   `IsResidue (fun z => f z / z^(n+1)) α (g α / α^(n+1))`.
10. `meromorphic_coef_simple`: `f` with derivative on `Cdisc 0 R0` off
    a duplicate-free list `α₁, …, αₘ` of non-zero points of modulus
    `< R < R0`; `f z = Σ aₙ zⁿ` near `0`; a simple pole with
    `cⱼ = gⱼ(αⱼ)` at each `αⱼ`; `|f| ≤ M` on `|z| = R`. Then
    `Cmod (aₙ + Σⱼ cⱼ / αⱼ^(n+1)) ≤ M / Rⁿ`.

Sub-node C (surjections):

11. `Cexp_minus_one_factor`: `Cexp w − 1 = w · E(w)` with `E` the sum of
    `Σ wᵏ/(k+1)!`, holomorphic on `C`, `E 0 = 1`.
12. `cos_eq_one_small`: `cos y = 1` and `|y| < 2π` give `y = 0`.
13. `Cexp_eq_two_small`: `Cexp z = 2` and `|Im z| < 2π` give
    `z = ln 2`.
14. `surjection_coef`: with `rₙ` the Taylor coefficients of
    `1/(2 − Cexp z)` at `0`, there is `M` with
    `|rₙ − (1/2)(ln 2)^(−n−1)| ≤ M / 3ⁿ` for all `n`.

Sub-node D (Pringsheim):

15. `C_ps_iter_deriv`: the `m`-th derived series of `Σ aₙ wⁿ` has
    coefficients `((n+m)!/n!) a_{n+m}` and sums to the `m`-th derivative
    inside the disc of convergence.
16. `C_ps_coef_deriv`: if `g z = Σ bₘ (z − z₀)ᵐ` near `z₀`, then
    `m! · bₘ` is the `m`-th derivative of `g` at `z₀`.
17. `ps_recentre_coef`: if `f z = Σ aₙ zⁿ` on `|z| < ρ` and
    `f z = Σ bₘ (z − z₀)ᵐ` near `z₀`, `|z₀| < ρ`, then
    `bₘ = Σ_{n ≥ m} C(n, m) aₙ z₀^(n−m)`.
18. `pringsheim_extend`: `0 ≤ aₙ`; `f z = Σ aₙ zⁿ` on `|z| < ρ`,
    `0 < ρ`; `g` holomorphic on `Cdisc ρ s`; `f = g` where both discs
    meet. Then `ps_bounded a (ρ + h)` for `0 < h < ρ`, `3h < s`.
19. `pringsheim`: with `is_radius a ρ` in addition, the hypotheses of 18
    are contradictory.

Sub-node E (Theorem IV.9 in general; waits for section 9's partial
fractions row, section 25's (a3) and this section's first row):

20. `fps_of_poly := peval fps_const fps_var`, the inclusion of
    polynomials in power series. It is a ring map by
    `Algebra/PolyEval.isringhom_peval` as soon as `fps` is a commutative
    ring and `fps_const` a ring map (the first row's lemma 6), so the
    convolution formula for `pcoeff (P * Q) n` that the first row's hint
    lists as missing is not needed. `fps_of_poly_coef`:
    `[zⁿ] (fps_of_poly P) = pcoeff P n`, by induction on a coefficient
    list with `fps_var_mult`. The first row's split puts the inclusion
    in its last sub-node (f6); E needs it.
21. `fps_linear_inv`: for `α ≠ 0` the series `u_α` with
    `[zⁿ] u_α = − α^(−n−1)` satisfies `u_α · fps_of_poly (x − α) = 1`;
    and `[zⁿ] u_αᵏ = (−1)ᵏ α^(−k−n) C(n + k − 1, k − 1)`, from lemma 4,
    since `u_α = − α⁻¹ (1 − z/α)⁻¹`. This is the book's coefficient of
    `1/(z − α)^r`, p. 256.
22. `rational_coef` (Theorem IV.9, formula (28)). Let `N`, `D` be
    polynomials over `C` with `D(0) ≠ 0`, and `F` a series with
    `fps_of_poly D · F = fps_of_poly N`. Let `a`, `l` be (a3)'s leading
    coefficient and shape of `D`, and `Q`, `c_{j,k}` section 9's
    decomposition of `const (/ a) · N` for `l`. Then for every `n`,
    `[zⁿ] F = pcoeff Q n + Σⱼ Σ_{k=1}^{mⱼ} c_{j,k} (−1)ᵏ λⱼ^(−k−n) C(n + k − 1, k − 1)`,
    and `pcoeff Q n = 0` for `n > deg N − deg D`. Proof: every `λⱼ ≠ 0`
    because `D(0) ≠ 0`; apply section 9's `pfrac_ringhom` with
    `φ = fps_of_poly` and `u = u_λ`; inverses in a commutative ring are
    unique. The bound on `deg Q` is `Algebra/PolyRoots.deg_lt_mult_monic`
    applied to `Q · den = const (/ a) · N − sum`.
23. `rational_coef_poly`: for each `k ≥ 1` the polynomial
    `B_k = (x + 1)(x + 2) ⋯ (x + k − 1)/(k − 1)!` over `C` has degree
    `k − 1` and `B_k(n) = C(n + k − 1, k − 1)`. So
    `Πⱼ := Σ_k c_{j,k} (−1)ᵏ λⱼ^(−k) B_k` has degree below `mⱼ`, and its
    coefficient at `mⱼ − 1` is nonzero exactly when `N(λⱼ) ≠ 0`
    (section 9's `pfrac_top_const`).

Departures E must record. The book's rational function that is analytic
at zero becomes a pair `N`, `D` with `D(0) ≠ 0`; cancelling a common
power of `z` to reach that form is not formalised. The book's order of
the pole of `f` at `αⱼ` becomes the exponent `mⱼ` of `D` when
`N(λⱼ) ≠ 0`; where `N(λⱼ) = 0` the degree of `Πⱼ` is only below
`mⱼ − 1`. The book's `n₀ = deg(N) − deg(D)` is kept. `fₙ` is the formal
coefficient; that it is the Taylor coefficient of the function
`z ↦ N(z)/D(z)` needs evaluation of a formal series inside its radius,
which the "Real asymptotics" row owns. The dominant-pole statement
`fₙ ∼ α₁⁻ⁿ Π₁(n)` for poles of any order is lemma 6 generalised, and
stays later.

Tested in exact arithmetic, by a script kept outside this repository:
the coefficient of `1/(z − α)^r` for three `α` and `r ≤ 4`; lemma 22 on
random `N`, `D` with `D(0) ≠ 0`, including `deg N ≥ deg D`, against
coefficients computed from the recurrence `D · F = N`, with the control
that the formula without `pcoeff Q n` fails at `n = deg Q`;
`deg Q = deg N − deg D`; and `B_k`.

**Already in Quince.**

- `Complex/CDerivative.v`: `C_derivable_pt_lim`, `Cdisc c r z`
  (`Cmod (z − c) < r`), `holomorphic_on U f f'` (a derivative `f' z` at
  every `z` of `U`), `C_derivable_pt_lim_unique`.
- `Complex/CLimit.v`: `Cnear`, `C_limit_near_ext` (a limit depends only
  on values near the point). No lemma was found that transfers
  `C_derivable_pt_lim` between functions agreeing near a point
  (`C_derivable_pt_lim_ext` asks agreement everywhere); build it from
  `C_limit_near_ext`.
- `Complex/CCircle.v`: `Ccircle`, `Ccircle'`. `Complex/CPathIntegral.v`:
  `has_path_integral`.
- `Complex/CCoefficient.v`: `Ccircle_coef` (for `f` continuous on the
  circle and each `k`, a value `a` with the integral of
  `f z / (z − c)^(k+1)` equal to `2πi a`), `cauchy_estimate`.
- `Complex/CAnalytic.v`: `holomorphic_analytic` (holomorphic on a disc,
  with the coefficient integrals on a circle of radius `r` inside it,
  sums its Taylor series for `|z − c| < r`).
- `Complex/CAnalyticDeriv.v`: `analytic_coef_bounded`
  (`ps_bounded (fun k => Cmod (a k)) r` for those coefficients).
- `Complex/CPsIdentity.v`: `C_ps_unique` (two series with the same sums
  on a disc have the same coefficients).
- `Complex/CPowerDerivative.v`: `C_ps_deriv_coef`, `C_ps_derivable`
  (a series and its derived series summing on a disc give
  `holomorphic_on`), `Cexp_entire`.
- `Complex/CIntegralFormula.v`: `cauchy_integral_formula_center` (the
  integral of `f z / (z − c)` over a circle about `c` is `2πi f c`).
- `Complex/CCircleRadius.v`: `Ccircle_integral_radius` (the circle
  integral does not depend on the radius within an annulus of
  holomorphy).
- `Complex/CResidue.v`: `IsResidue f p res` (the integral over every
  small circle about `p` is `2πi res`), `IsPole`, `isresidue_inv`,
  `residue_coefficient`. `Complex/CIsolatedSplit.v`:
  `isolated_has_residue`.
- `Complex/CResidueTheorem.v`: `residue_theorem_circle` (a
  duplicate-free list of points inside `|z − c| = r`, a derivative off
  the list on a larger disc, a residue at each point: the circle
  integral is `2πi` times the sum of the residues).
- `Analysis/ComplexPowerSeries.v`: `C_ps_term`, `C_abel_abs`.
  `Analysis/ComplexSeries.v`: `C_infinite_sum`.
- `Analysis/ComplexExp.v`: `Cexp`, `Cexp_sum`. `Complex/CExpAdd.v`:
  `Cexp_add`, `Cexp_x_iy`, `Cexp_Re_Im`.
- `Analysis/CosPi.v`: `cos_decreasing_pi`, `cos_pi_minus`.
  `Analysis/TrigIdentities.v`: `sin2_cos2`, `sin_cos_neg`,
  `sin_cos_plus`. `Analysis/Pi.v`: `pi_bounds`. `Analysis/Ln.v`: `ln`,
  `exp_ln`. `Analysis/BetaReal.v`: `ln_2_pos`.
- `Analysis/ExtremeValue.v`: `continuity_ab_maj` (a continuous real
  function on `[a, b]` attains a maximum, merely), for the bound `M`.
- `Combinatorics/Binomial.v`: `binomial_theorem`.
  `Combinatorics/BinomialCoefficient.v`: `nat_choose`,
  `nat_choose_succ`. `Hierarchy/RangeSum.v`: `sum_range`,
  `fold_range_swap`. `Analysis/AbsoluteSeries.v`: `sum_range_le_lim`.
  `Analysis/PowLimit.v`: `pow_lt_1_zero`. `Analysis/Sqrt.v`: `sqrt`.
- `Algebra/PolyRoots.v`: `factor_theorem`, `roots_in_length`.
  `Complex/KneserFta.v`: `fta` (a root of a non-constant complex
  polynomial, as a value).

Missing, found by search at `e7e53031`: Fibonacci numbers, derangement
numbers, any notion of analytic continuation or singularity,
"meromorphic" beyond `IsPole`, periodicity of `cos` and `sin`, `3 < π`.
Partial fractions are two absent rows: section 9's "Polynomials over a
commutative ring (b)" and section 25's "The fundamental theorem of
algebra (a3)", which rests on that section's (a2) (factoring into
linear terms), also absent. Their route uses the factor theorem alone,
so the missing polynomial gcd, Bézout identity and field of rational
functions are not needed. Section 5's "Complex numbers (b4)"
(`exp z ≠ 0`, the period `2πi`, `Cmod (exp z) = exp (Re z)`) is absent;
it overlaps lemmas 12–13.

**Obstacles.**

- Theorem IV.9 in general waits for rows, not for a missing idea: its
  proof starts from a partial fraction expansion, which section 25's
  row (a3) gives for every `N/D` over `C`, over section 9's partial
  fractions row and (a2). No Bézout identity is needed. Lemma 5 takes
  the expansion as given; that is honest and covers every example in
  this row. Sub-node E states what the general theorem adds.
- Higher-order poles in Theorem IV.10 need the Laurent coefficients of
  the principal part as data; `Complex/CPrincipalPart.IsPrincipalPart`
  is abstract and exposes only the residue. Keep to simple poles first.
- `IsPole` is data (`m`, `g`, `g'`, a radius); `IsResidue` is a mere
  proposition. Take the simple-pole data as hypotheses, not `IsPole`
  with `m = 1` extracted from a truncation.
- Everything in sub-nodes B–D inherits `ExcludedMiddle` from
  `Complex/CCoefficient`, `CAnalytic`, `CResidue`. Sub-node A needs
  none.
- The bound `M` in lemma 14 exists merely (a continuous function on a
  compact interval), so state lemma 14 under `merely`, or prove an
  explicit lower bound for `|2 − eᶻ|` on `|z| = 3`.
- `pitfalls.md`, "Instance search: missing or wrong instances"
  (`sum_range_add` and `npow_mult_distrib` at `C`) and "ring_paths and
  field_paths" apply to every complex computation here.

**Split.**

1. A, `AnalyticCombinatorics/Fibonacci`, `Derangement`,
   `RationalCoef`: lemmas 1–6. Locators: Theorem IV.9 and Fibonacci,
   p. 256; p. 225. Lemmas 4–6 wait for this section's first row.
2. B, `AnalyticCombinatorics/CoefficientFormula`, `MeromorphicCoef`:
   lemmas 7–10. Locators: Theorem IV.4, p. 237; Theorem IV.10, p. 258;
   Note IV.27, p. 259.
3. C, `AnalyticCombinatorics/Surjection`: lemmas 11–14. Locators:
   Example IV.1, p. 242; Example IV.7, pp. 259–260.
4. D, `AnalyticCombinatorics/Pringsheim`: lemmas 15–19. Locators:
   Theorem IV.6, p. 240; Note IV.13, pp. 240–242.
5. E, `AnalyticCombinatorics/RationalCoefGeneral`: lemmas 20–23,
   Theorem IV.9 in general. Locator: Theorem IV.9, p. 256. Waits for
   section 9's partial fractions row, section 25's (a3) and this
   section's first row (its sub-nodes (f1) and (f2)).
6. Later: Theorem IV.5, p. 240, in general (needs a finite subcover of
   the circle and gluing local continuations by `identity_disc`);
   Theorem IV.7, p. 244, from it and the previous row; higher-order
   poles; Example IV.9, p. 261, for `k ≥ 2` (needs `Cexp` of a
   polynomial as a holomorphic function); Theorem V.1, p. 294.

**Faults in the source.**

- The book, Note IV.26, p. 256: for a single dominant pole `α₁` of
  multiplicity `r` it prints
  `fₙ = (C/(r−1)!) α₁^(−n+r) n^(r−1) (1 + O(1/n))` with
  `C = lim_{z → α₁} (z − α₁)^r f(z)`. By the Newton expansion in the proof
  of Theorem IV.9 on the same page it should be
  `fₙ = (−1)^r (C/(r−1)!) α₁^(−n−r) n^(r−1) (1 + O(1/n))`. Checked on
  the rendered page and with `f = 1/(1 − z)` (`α₁ = 1`, `r = 1`,
  `C = −1`, `fₙ = 1`, the printed form gives `−1`) and `f = 1/(2 − z)`
  (`C = −1`, `fₙ = 2^(−n−1)`, the printed form gives `−2^(−n+1)`). The
  corrected form agrees with p. 259's residue `c/a^(n+1)` and with
  Example IV.7.
- The book, Note IV.13, p. 242: the first display has `z₀^(n−m)`; the
  next two displays print the exponent as `m − n` (`z₀^(m−n)`,
  `(R − h)^(m−n)`). They should read `n − m`, as the binomial step to
  `Σ fₙ [(R − h) + (2h)]ⁿ` requires. Checked on the rendered page.

**Checked against.** F&S, pp. 225, 230, 233–234, 237, 240–242, 244, 256,
258–261, 294 (rendered pages). The Quince declarations named were found by
`git grep` at `1fdfd005`; nothing was typechecked. The passages on
partial fractions and sub-node E were revised on 2026-11-16, when
section 9's partial fractions row and section 25's (a3) were proposed;
their declarations were found by `git grep` at `178c0857`.

## Singularity analysis

Three sub-nodes are ready now and need no contour beyond a circle: the
real scale `[zⁿ] (1 − z)^(−α)`, the Catalan asymptotics, and the transfer
on a disc. The transfer theorems on Δ-domains come after section 25's
"Cauchy's theorem for a disc (a3)" and "(b2)", which give the coefficient
formula along the notched contour; the `∼`-transfer also needs complex
powers; the Hankel formula also section 5's "The Gamma function (b4b)".

**Statements.**

1. The scale (the book, section VI.2, p. 380).
   `[zⁿ] (1 − z)^(−α) = (−1)ⁿ C(−α, n) = C(n + α − 1, n)
   = α(α + 1)⋯(α + n − 1)/n!`, and
   (11) `C(n + α − 1, n) = Γ(n + α) / (Γ(α) Γ(n + 1))` provided `α` is
   neither `0` nor a negative integer. FO, (2.1), p. 219, in FO's
   convention: `[zⁿ] (1 − z)^α = C(n − α − 1, n) = Γ(n − α)/(Γ(−α) Γ(n + 1))`.
2. Standard function scale (the book, Theorem VI.1, p. 381). For
   `α ∈ C ∖ Z≤0` and `f(z) = (1 − z)^(−α)`,
   `[zⁿ] f(z) ∼ (n^(α−1)/Γ(α)) (1 + Σ_{k ≥ 1} eₖ/nᵏ)` with `eₖ` a
   polynomial in `α` of degree `2k`; in particular
   (13) `[zⁿ] f(z) ∼ (n^(α−1)/Γ(α)) (1 + α(α−1)/(2n)
   + α(α−1)(α−2)(3α−1)/(24n²) + α²(α−1)²(α−2)(α−3)/(48n³) + O(1/n⁴))`.
   FO, (2.2), p. 219, for `α ∉ {0, 1, 2, …}`:
   `[zⁿ] (1 − z)^α ∼ (n^(−α−1)/Γ(−α)) [1 + α(α+1)/(2n)
   + α(α+1)(α+2)(3α+1)/(24n²) + ⋯]`; FO, Proposition 1, p. 220.
3. Leading term by real methods (the book, Notes VI.1 and VI.2, p. 384).
   `[zⁿ] (1 − z)^(−α) = (n^(α−1)/Γ(α)) (1 + O(1/n))`; and for `α > 0`,
   `φ(n, α) = ∫₀¹ t^(α−1) (1 − t)^(n−1) dt
   = (n − 1)!/(α(α + 1)⋯(α + n − 1)) ≡ 1/(n C(n + α − 1, n))`, with
   `φ(n, α) ∼ Γ(α)/n^α`.
4. Catalan numbers (the book, p. 38): `Cₙ = (1/(n+1)) (2n)!/(n!)²` and
   (33) `Cₙ ∼ 4ⁿ/√(πn³)`. Also p. 383:
   `Cₙ = (4ⁿ/(n+1)) [zⁿ] (1 − z)^(−1/2)`; and p. 553, (20):
   `C(2n, n) ∼ 4ⁿ/√(πn)`.
5. Δ-domain (the book, Definition VI.1, p. 389). For `R > 1` and
   `0 < φ < π/2`,
   `Δ(φ, R) = { z | |z| < R, z ≠ 1, |arg(z − 1)| > φ }`; a Δ-domain at
   `ζ ≠ 0` is the image under `z ↦ ζz` of one at `1`; `f` is Δ-analytic
   if analytic in some Δ-domain. FO, (2.5), p. 220, uses the closed
   domain `Δ(φ, η) = { z : |z| ≤ 1 + η, |Arg(z − 1)| ≥ φ }`, `η > 0`,
   `0 < φ < π/2`.
6. Transfer, big-oh and little-oh (the book, Theorem VI.3, p. 390). For
   real `α, β` and `f` Δ-analytic: (i) if, in the intersection of a
   neighbourhood of `1` with its Δ-domain,
   `f(z) = O((1 − z)^(−α) (log 1/(1 − z))^β)`, then
   `[zⁿ] f(z) = O(n^(α−1) (log n)^β)`; (ii) the same with `o`. FO,
   Theorem 1, pp. 220–221: `f` analytic in `Δ(φ, η)` except at `z = 1`,
   and (2.6a) `f(z) = O(|1 − z|^α)` as `z → 1` in `Δ`, real `α`, give
   (2.6b) `fₙ = O(n^(−α−1))`; the proof assumes `n ≥ 2|α| + 4` and gets
   (2.9) `fₙ^(1) ≤ 5 · (K n^(−α−1))` on the small circle for `n ≥ 4`. FO,
   Corollary 1, p. 223: `f(z) = o((1 − z)^α)` gives `fₙ = o(n^(−α−1))`.
7. `∼`-transfer (the book, Corollary VI.1, p. 392). `f` Δ-analytic,
   `f(z) ∼ (1 − z)^(−α)` as `z → 1`, `z ∈ Δ`, `α ∉ {0, −1, −2, …}` give
   `[zⁿ] f(z) ∼ n^(α−1)/Γ(α)`. FO, Corollary 2, p. 224:
   `f(z) ∼ K (1 − z)^α` gives (i) `fₙ ∼ (K/Γ(−α)) n^(−α−1)` for
   `α ∉ {0, 1, 2, …}` and (ii) `fₙ = o(n^(−α−1))` for `α` a non-negative
   integer. FO, Corollary 3, p. 225: (2.27a)
   `f(z) = Σ_{j=0}^m cⱼ (1 − z)^(αⱼ) + O((1 − z)^A)` with
   `Re α₀ ≤ ⋯ ≤ Re αₘ < A` gives (2.27b)
   `fₙ = Σ_{j=0}^m cⱼ C(n − αⱼ − 1, n) + O(n^(−A−1))`.
8. Transfer on a disc (the book, Note VI.10, p. 392). `f` analytic in
   `|z| < 1`, and in the whole of the open disc
   `f(z) = O((1 − z)^(−α))`; then, provided `α > 1`,
   `[zⁿ] f(z) = O(n^(α−1))`. FO, Theorem 4, p. 232, states it with
   `O(|1 − z|^α)`, `α < −1`, and `fₙ = O(n^(−α−1))`; see the fault below.
9. The process (the book, Theorem VI.4, p. 393). `f` analytic at `0`,
   continued to `ζ · Δ₀`, with
   `f(z) = σ(z/ζ) + O(τ(z/ζ))` as `z → ζ` in `ζ · Δ₀`, `σ` a finite
   linear combination of functions of the scale
   (29) `S = { (1 − z)^(−α) λ(z)^β | α, β ∈ C }`,
   `λ(z) := (1/z) log (1/(1 − z))`, and `τ ∈ S`. Then
   `fₙ = ζ⁻ⁿ σₙ + O(ζ⁻ⁿ τ*ₙ)`, with `σₙ = [zⁿ] σ(z)` and
   `τ*ₙ = n^(a−1) (log n)^b` if `τ(z) = (1 − z)^(−a) λ(z)^b`. Logarithmic
   scale: Theorem VI.2, p. 385. Several singularities: Theorem VI.5,
   p. 398.
10. Hankel's contour integral (the book, Theorem B.1, p. 745). With
    `∫_{+∞}^{(0)}` along a contour starting at `+∞` in the upper
    half-plane, winding counterclockwise around the origin, and
    proceeding towards `+∞` in the lower half-plane, for all `s ∈ C`,
    (13) `(1/π) sin(πs) Γ(1 − s) = 1/Γ(s)
    = −(1/(2iπ)) ∫_{+∞}^{(0)} (−t)^(−s) e^(−t) dt`. The proof of Theorem
    VI.1 (pp. 382–383) uses it through (18)
    `fₙ = (n^(α−1)/(2iπ)) ∫_H (−t)^(−α) (1 + t/n)^(−n−1) dt`. Gamma
    function basics: appendix B.3, (10)–(12), p. 744.

Departures in what Quince should prove, all deliberate:

- Statement 2 is proved only in its leading term and only for real
  `α`: `binom_scale α n / n^(α−1) → 1/Γ(α)` for real `α` not a
  non-positive integer, with `binom_scale α n := α(α+1)⋯(α+n−1)/n!`.
  The route is Gauss's product formula, which Quince has, not Stirling's
  formula on (11) as Note VI.1 suggests: Quince's Stirling formula is
  for factorials only.
- Statement 4 is proved from the closed form by Wallis's ratio, with no
  generating function. That `Cₙ` counts trees is the Lagrange inversion
  row's.
- Statement 8 is proved with the bound in modulus form on the whole
  disc, `Cmod (f z) ≤ K · |1 − z|^(−α)` for all `|z| < 1`, and an explicit
  constant: `|aₙ| ≤ C_α K n^(α−1)` for `n ≥ 2`. This is the book's
  hypothesis, made quantitative; it corrects FO's.
- Statement 5 is defined without `arg`: for `0 < c < 1` (`c = cos φ`),
  `z` is in the domain when `Cmod z < R` and
  `Re (z − 1) < c · Cmod (z − 1)`. For `z ≠ 1` this is
  `|arg(z − 1)| > φ`, and it fails at `z = 1`, so `z ≠ 1` is implied.

**Route.**

Real scale (under `ExcludedMiddle` and `Funext`, as `gauss_formula_all`
is):

1. `binom_scale α (n+1) · (n+1) = binom_scale α n · (α + n)`; in
   Quince's terms `binom_scale α n = rising α n / Rfact n`.
2. From `gauss_seq α n = n^α n! / rising α (n+1)` and
   `rising α (n+1) = rising α n · (α + n)`:
   `binom_scale α n / n^(α−1) = n / ((α + n) · gauss_seq α n)` for
   `n ≥ 1`.
3. `gauss_formula_all` gives `gauss_seq α n → gamma_all α`;
   `n/(α + n) → 1`; and `gamma_all α ≠ 0` (from `gamma_all_eq`,
   `gamma_ext_pos`, `rising_neq`; to build). Divide.

Catalan (under `ExcludedMiddle`, as `Analysis/Stirling` is):

4. `C(2m, m) · m! · m! = (2m)!` in `R`, from the `nat` identities for
   `nat_choose`.
5. `gamma_half_int_closed` is `Γ(m + 1/2) · 4ᵐ m! = (2m)! √π`, so
   `wallis_ratio (m − 1) = π m (C(2m, m)/4ᵐ)²` for `m ≥ 1`.
6. `wallis_ratio_lower` and `wallis_ratio_le_1` give
   `1 − 1/m ≤ π m (C(2m, m)/4ᵐ)² ≤ 1`; `wallis_ratio_cv` gives the
   limit `1`; take square roots: `C(2m, m) √(πm)/4ᵐ → 1`.
7. `Cₙ = C(2n, n)/(n + 1)` and `n/(n + 1) → 1` give
   `Cₙ √π n √n / 4ⁿ → 1`.

Transfer on a disc (under `ExcludedMiddle`):

8. For `n ≥ 2` put `r = 1 − 1/n`. By the coefficient formula on the
   circle (previous row, lemma 7) and `C_has_integral_mod_le`,
   `|aₙ| ≤ (1/(2π)) r^(−n) ∫_{−π}^{π} K |1 − r e^(iθ)|^(−α) dθ`, and
   `r^(−n) ≤ 2e` (FO, p. 232, uses the same bound).
9. `|1 − r e^(iθ)|² = (1 − r)² + 2r(1 − cos θ)`. For `|θ| ≤ 1/n` use
   `|1 − r e^(iθ)| ≥ 1/n`; elsewhere use `1 − cos θ ≥ κ θ²` on
   `[−π, π]` and `r ≥ 1/2` to get `|1 − r e^(iθ)| ≥ √κ |θ|`.
10. The two pieces give at most `2 n^(α−1)` and
    `2 κ^(−α/2) n^(α−1)/(α − 1)`, the second from
    `∫_{1/n}^{π} θ^(−α) dθ ≤ n^(α−1)/(α − 1)`, which is where `α > 1`
    enters.

The Δ-domain transfer, Cauchy step (after section 25's (a3) and (b2)).
The book (pp. 390–392) and FO (pp. 221–223) integrate over a contour of
two circular arcs and two segments and bound the four parts.

1. `Delta c R` is open and star-shaped about `0` and holds the unit disc
   (lemma 15).
2. Write the book's contour (p. 390) as one path `g` on `[th, T]`:
   `g t = Ccircle 0 r t` for `th ≤ t ≤ 2π − th`, then the lower segment
   inwards, the circle `|z − 1| = 1/n` clockwise, and the upper segment
   outwards to `Ccircle 0 r (2π + th)`, which is `g th` by
   `Ccircle_period`. Here `th` is the polar angle of the outer end
   `1 + L e^(iθ)` of the upper segment, `|1 + L e^(iθ)| = r`; take it
   from `Analysis/Arctan.v`'s `arctan`.
3. `winding_circle_notch` with `V := Chalf_right 0` gives
   `∫_g dz/z = 2πi`. For `n ≥ 2` the notch has `Re z ≥ 1 − 1/n`, and the
   arc of `|z| = r` between angles `−th` and `th` has
   `Re z ≥ r cos th > 0`. At `n = 1` the small circle passes through `0`.
4. `coefficient_winding_star` with `U := Delta c R`, centre `0`,
   `z0 := 0` and `rho := 1` gives `∫_g f(z)/z^(n+1) dz = 2πi aₙ`, with
   `aₙ` the coefficient on a circle of radius less than `1`
   (`Ccircle_coef`). It needs `g` in `Delta c R` and off `0`:
   `1 < r < R` and `φ < θ < π/2` (the book, p. 391).

The four bounds have no detailed route. No homotopy is used. Far
sub-node, no detailed route: for Theorem VI.1 the book rescales a Hankel
contour by `z = 1 + t/n`.

**Lemmas in build order.**

Sub-node A (real scale):

1. `binom_scale` (definition) and `binom_scale_succ`:
   `(n + 1) · binom_scale α (n + 1) = (α + n) · binom_scale α n`.
2. `binom_scale_nat`: for a natural number `m ≥ 1`,
   `binom_scale m n = C(n + m − 1, n)`.
3. `gamma_all_neq`: `gamma_regular α` gives `gamma_all α ≠ 0`.
4. `binom_scale_gauss`: for `n ≥ 1` and `gamma_regular α`,
   `binom_scale α n = Rpower n (α − 1) · n / ((α + n) · gauss_seq α n)`.
5. `binom_scale_equiv`: for `gamma_regular α`,
   `binom_scale α n / Rpower n (α − 1) → 1/gamma_all α`.

Sub-node B (Catalan):

6. `nat_choose_central_fact`: `C(2m, m) · m! · m! = (2m)!` in `R`.
7. `central_binom_wallis`: for `m ≥ 1`,
   `π m (C(2m, m)/4ᵐ)² = wallis_ratio (m − 1)`.
8. `central_binom_bounds`: for `m ≥ 1`,
   `(1 − 1/m) · 16ᵐ/(πm) ≤ C(2m, m)² ≤ 16ᵐ/(πm)`.
9. `central_binom_equiv`: `C(2m, m) · √(πm)/4ᵐ → 1`.
10. `catalan` (definition: the real number `C(2n, n)/(n + 1)`; that it
    is a natural number is not needed here) and `catalan_equiv`:
    `Cₙ · √π · n√n / 4ⁿ → 1`.

Sub-node C (transfer on a disc):

11. `cos_lower_quadratic`: there is `κ > 0` with
    `1 − cos θ ≥ κ θ²` for `|θ| ≤ π`.
12. `Cmod_one_minus_circle`: for `0 ≤ r ≤ 1`,
    `|1 − r e^(iθ)|² = (1 − r)² + 2r(1 − cos θ)`.
13. `transfer_disc_nat`: `f z = Σ aₙ zⁿ` on `|z| < 1`, a natural number
    `m ≥ 2`, `Cmod (f z) ≤ K / |1 − z|^m` for all `|z| < 1`; then there
    is `C_m`, depending only on `m`, with `|aₙ| ≤ C_m K n^(m−1)` for
    `n ≥ 2`.
14. `transfer_disc`: the same for real `α > 1`, with `Rpower`.

Sub-node D (definition only):

15. `Delta c R z` as in the departures. `Delta_star`: the domain is
    star-shaped about `0`, in section 25's form
    `C_star_shaped (Delta c R) 0` (the closed cone `Re w ≥ c |w|` based
    at `1` is convex and contains the positive reals). `Delta_open`:
    `C_open (Delta c R)`. `Delta_unit_disc`: for `0 ≤ c` and `1 ≤ R`,
    `Cdisc 0 1 w` implies `Delta c R w`.

    ```coq
    Definition Delta (c R0 : R) (z : C) : Type
      := ((Cmod z < R0) * (Re (z - 1) < c * Cmod (z - 1)))%type.

    Lemma Delta_star (c R0 : R) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : C_star_shaped (Delta c R0) 0.

    Lemma Delta_open (c R0 : R) : C_open (Delta c R0).

    Lemma Delta_unit_disc (c R0 : R) (hc0 : 0 ≤ c) (hR : 1 ≤ R0) (w : C) (hw : Cdisc 0 1 w)
      : Delta c R0 w.
    ```

**Already in Quince.**

- `Analysis/RisingProduct.v`: `rising x n` (the product
  `x(x+1)⋯(x+n−1)`), `gamma_regular x` (`x ≠ −k` for every `k`),
  `rising_neq`.
- `Analysis/GaussFormula.v`: `gauss_seq x n :=
  Rpower (INR n) x * Rfact n / rising x (S n)`; `gauss_formula` (for
  `x > 0`, the limit is `gamma x hx`).
- `Analysis/GammaNegative.v`: `gamma_all : R -> R`, `gamma_all_eq`,
  `gamma_all_pos`, `gamma_all_succ`. `Analysis/GaussFormulaAll.v`:
  `gauss_formula_all` (for `gamma_regular x`, `gauss_seq x` tends to
  `gamma_all x`; `ExcludedMiddle` and `Funext`).
- `Analysis/GammaReal.v`: `gamma s hs` for `0 < s`.
  `Analysis/GammaRecurrence.v`: `gamma_succ`. `Analysis/GammaHalf.v`:
  `gamma_half` (`Γ(1/2) = √π`). `Analysis/BohrMollerup.v`:
  `gamma_ext_pos`. `Analysis/BetaGamma.v`: `beta_gamma`.
- `Analysis/GammaHalfInt.v`: `gamma_half_int`, `gamma_half_int_closed`
  (`gamma_half_int n * (4ⁿ * n!) = (2n)! * √π`).
- `Analysis/Stirling.v`: `wallis_ratio n` (`(n+1) Γ(n + 3/2)² /
  ((n+1)!)²`), `wallis_ratio_le_1`, `wallis_ratio_lower`
  (`1 − 1/(n+1) ≤ wallis_ratio n`), `wallis_ratio_cv`,
  `stirling_formula`.
- `Analysis/Rpower.v`: `Rpower`, `Rpower_plus`, `Rpower_1`,
  `Rpower_neg`. `Analysis/ImproperPower.v`: `derivable_pt_lim_Rpower`.
  `Analysis/TaylorPoly.v`: `Rfact`. `Analysis/Sqrt.v`: `sqrt`.
- `Combinatorics/BinomialCoefficient.v`: `nat_choose`,
  `nat_choose_factorial`, `nat_choose_succ_mul`.
- `Complex/CIntegral.v`: `C_has_integral_mod_le` (the modulus of an
  integral is at most the integral of a real majorant).
  `Analysis/CosZero.v`: `cos_le_quartic`
  (`cos x ≤ 1 − x²/2 + x⁴/24` for `x ≥ 0`), which gives lemma 11 near
  `0`; `Analysis/CosPi.v`: `cos_decreasing_pi` for the rest of
  `[0, π]`.
- `Analysis/GammaComplex.v`: `gamma_C s hs` for `0 < Re s` (defined,
  with its recurrence; not known to be holomorphic).

Missing: Catalan numbers and central binomial coefficients (no
declaration, no other map row); `gamma_all α ≠ 0`; a real identity
`C(n+m, m) · n! · m! = (n+m)!`; the binomial series
`Σ binom_scale α n xⁿ = (1 − x)^(−α)` for real `|x| < 1` (not found; it
identifies the sequence of sub-node A with coefficients of a function);
complex powers `(1 − z)^(−α)` and the principal `Log` (section 25,
"Holomorphic functions (c3)", absent); a primitive on a star-shaped open set and the coefficient formula along
a closed path (section 25, "Cauchy's theorem for a disc (a3)" and
"(b2)", absent, each with a hint);
`arg`; Hankel's formula, the reciprocal Gamma function and the
reflection formula (no declaration; a search for `hankel` in
`theories/` is empty). Section 5's "The Gamma function (b4b)" is
absent, and the backlog entry of 2026-11-12 in
`docs/process/backlog.md` records it as blocked: the continuation needs
`Γ` holomorphic on `Re s > 0`, which no map row holds, and the entry
names two routes and leaves the choice to the owner.

**Obstacles.**

- The Δ-domain transfer (statement 6) takes its Cauchy step from
  section 25's "Cauchy's theorem for a disc (a3)" and "(b2)".
  `coefficient_winding_star` gives
  `∫ f(z)/z^(n+1) dz = W aₙ` along the notched contour, with
  `W = ∫ dz/z`; no Taylor polynomial is subtracted. `winding_circle_notch`
  gives `W = 2πi`, with the notch inside the half-plane `Re z > 0`,
  which needs `n ≥ 2`. `Complex/CDiscPrimitive.v`'s `cauchy_disc` does
  take piecewise C¹ paths (checked at `2c4ebfcd`), but the half-plane
  is simpler than a disc. No homotopy is needed. With hypotheses in modulus form
  (`Cmod (f z) ≤ K |1 − z|^(−α)`), statement 6 with `β = 0` needs no
  complex logarithm or power.
- FO's proof of Theorem 1 first upgrades the local hypothesis to a
  bound on all of `Δ` by compactness (its (2.7)); Quince should take
  the global bound on the contour as the hypothesis, as the book's
  proof does on p. 391, and derive the local-to-global step separately.
- The `∼`-transfer (statement 7) needs the function `(1 − z)^(−α)` on
  the slit plane, hence the principal `Log` and `Cexp`, and statement 2
  for the leading term; with real `α` sub-node A supplies the latter.
- Hankel's formula (statement 10): the book only sketches the proof
  (Note B.8, p. 745) and refers to Henrici and to Whittaker and Watson,
  which were not available. It needs improper contour integrals,
  `Γ` on `C` (b4b) and the reflection formula. The contour of (18) runs
  from the lower to the upper half-plane (p. 382), opposite to the one
  in Theorem B.1; the minus sign in (13) accounts for the difference.
- `Rpower x y` is `exp (y * ln x)` and is wrong at `x = 0`; keep
  `n ≥ 1` in every statement with `Rpower (INR n) _`. Write `n√n` for
  `n^(3/2)`.
- `gauss_formula_all` and `wallis_ratio_cv` sit under
  `ExcludedMiddle`; sub-nodes A and B inherit it. Lemmas 6–8 are
  algebra once `gamma_half_int_closed` is granted.
- `pitfalls.md`, "Notations" and "Other tactics: cbn, rewrite, change
  and apply" (`INR (S k)`), apply to the factorial algebra.

**Split.**

1. A, `AnalyticCombinatorics/BinomScale`: lemmas 1–5. Locators: the
   book, p. 380 with (11); Theorem VI.1, p. 381 (leading term); Notes
   VI.1–VI.2, p. 384; FO, (2.1)–(2.2), p. 219.
2. B, `AnalyticCombinatorics/CentralBinomial`, `Catalan`: lemmas 6–10.
   Locators: the book, p. 38, (33); p. 553, (20); p. 383.
3. C, `AnalyticCombinatorics/TransferDisc`: lemmas 11–14, after the
   previous row's sub-node B. Locators: the book, Note VI.10, p. 392;
   FO, Theorem 4, p. 232.
4. D, `AnalyticCombinatorics/DeltaDomain`: lemma 15. Locators:
   Definition VI.1, p. 389; FO, (2.5), p. 220.
5. Blocked, in order: the big-oh transfer with `β = 0` (Theorem VI.3
   (i), p. 390; FO, Theorem 1, pp. 220–221), after section 25's
   "Cauchy's theorem for a disc (a3)" and "(b2)"; the little-oh transfer (Theorem VI.3 (ii); FO,
   Corollary 1, p. 223); the `∼`-transfer and Theorem VI.4 (Corollary
   VI.1, p. 392; p. 393; FO, Corollaries 2–3, pp. 224–225), after the
   principal `Log`; Catalan numbers from
   `C(z) = (1 − √(1 − 4z))/(2z)` by singularity analysis, as a check
   against sub-node B; Hankel's formula and Theorem VI.1 for complex
   `α` with its expansion (Theorem B.1, p. 745; pp. 382–383), after
   (b4b); logarithmic factors and several singularities (Theorems VI.2,
   p. 385, and VI.5, p. 398).

**Faults in the source.**

- FO, Theorem 4, p. 232: the hypothesis (4.1a) is asked "as z → 1 in
  this domain", the open unit disc. Read as a local condition it is too
  weak: `f(z) = (1 + z)^(−5)` is analytic in `|z| < 1` and bounded near
  `1`, so it satisfies (4.1a) with `α = −2`, yet
  `|fₙ| = C(n + 4, 4) ∼ n⁴/24` is not `O(n)`. The proof integrates over
  the whole circle `|z| = 1 − 1/n` and needs the bound there. The book's
  Note VI.10, p. 392, asks it "in the whole of the open disc", which is
  the correct hypothesis. Checked by reading both pages and by the
  counterexample (computed by hand, not by machine).
- FO, p. 221: the outer arc is printed
  `γ₃ = { z / |z − 1| = 1 + η, |Arg(z − 1)| ≥ φ }`; it should be
  `|z| = 1 + η`, as `γ₂`, `γ₄`, FO's Fig. 1(b) and the book's `γ₃`
  (p. 390, `|z| = r`) show. Checked on the rendered pages.
- The book, Theorem VI.1, p. 381, first display: `n^(a−1)/Γ(α)` is
  printed with a Latin `a`; it should be `n^(α−1)`, as in (13) below it.
  Checked on the rendered page and in the page text.

**Checked against.** F&S, pp. 38, 380–385, 389–393, 398, 553, 744–745
(rendered pages); FO, pp. 219–221, 223–225, 232 (rendered pages). The Quince
declarations named were found by `git grep` at `1fdfd005`; nothing was
typechecked.

## The saddle-point method

Far target. Both named prerequisites are present; what is missing lies
between them and the statements.

**Statements.**

1. Saddle-point algorithm (the book, Theorem VIII.3, p. 553). For
   `F = e^f` analytic, depending on a large parameter, `A`, `B` in
   opposite valleys across a saddle-point `ζ` with `f′(ζ) = 0`, and a
   contour split `C = C⁽⁰⁾ ∪ C⁽¹⁾` satisfying the conditions SP1, SP2,
   SP3 (tails negligible, central approximation, tails completed back),
   (19) `(1/(2iπ)) ∫_A^B e^(f(z)) dz ∼ ε e^(−iφ/2) e^(f(ζ)) / √(2π |f″(ζ)|)
   = ± e^(f(ζ)) / √(2π f″(ζ))`, with `ε = ±1` and `φ = arg(f″(ζ))`.
2. Coefficients of admissible functions (the book, Definition VIII.1
   and Theorem VIII.4, p. 565). For `G` Hayman-admissible (conditions
   H1–H3) and `ζ ≡ ζ(n)` the unique solution in `(R₀, ρ)` of
   (49) `ζ G′(ζ)/G(ζ) = n`,
   (50) `gₙ ≡ [zⁿ] G(z) ∼ G(ζ) / (ζⁿ √(2π b(ζ)))`, with
   `b(z) := z² (d²/dz²) log G(z) + z (d/dz) log G(z)`. Definition VIII.1
   refers to `a(r)`, `b(r)` of the book's (47), which was not read.
   Instances on p. 553, (20): `C(2n, n) ∼ 4ⁿ/√(πn)` and
   `1/n! ∼ 1/(nⁿ e⁻ⁿ √(2πn))`.
3. Continuity theorem (the book, Theorem IX.4, p. 639). For random
   variables `Y`, `Yₙ` with characteristic functions `φ`, `φₙ`, `Y` with
   continuous distribution function, `Yₙ ⇒ Y` iff `φₙ(t) → φ(t)`
   pointwise for each real `t`.
4. Berry–Esseen inequality (the book, Theorem IX.5, p. 641). For
   distribution functions `F`, `G` with characteristic functions `φ`,
   `γ`, `G` with bounded derivative, there are absolute constants `c₁`,
   `c₂` with, for any `T > 0`,
   `‖F − G‖∞ ≤ c₁ ∫_{−T}^{+T} |(φ(t) − γ(t))/t| dt + c₂ ‖G′‖∞ / T`. The
   book gives no proof; it cites Feller.
5. Quasi-powers theorem (the book, Theorem IX.8, pp. 645–646). Let `Xₙ`
   be non-negative discrete random variables with probability
   generating functions `pₙ(u)`, and suppose that, uniformly in a fixed
   complex neighbourhood of `u = 1`, for sequences `βₙ, κₙ → +∞`,
   (28) `pₙ(u) = A(u) · B(u)^(βₙ) (1 + O(1/κₙ))`, with `A`, `B` analytic at
   `u = 1`, `A(1) = B(1) = 1`, and
   `v(B(u)) ≡ B″(1) + B′(1) − B′(1)² ≠ 0`. Then
   (29) `E(Xₙ) = βₙ m(B(u)) + m(A(u)) + O(κₙ⁻¹)` and
   `V(Xₙ) = βₙ v(B(u)) + v(A(u)) + O(κₙ⁻¹)`, and
   (30) `P{ (Xₙ − E(Xₙ))/√(V(Xₙ)) ≤ x } = Φ(x) + O(1/κₙ + 1/√βₙ)`, where
   by (27), p. 645, `m(f) = f′(1)/f(1)` and
   `v(f) = f″(1)/f(1) + f′(1)/f(1) − (f′(1)/f(1))²`. It follows from
   Lemma IX.1, p. 646 (Laplace transforms `λₙ(s) = E(e^(s Xₙ))` analytic
   in `|s| < ρ` with
   (31) `λₙ(s) = e^(βₙ U(s) + V(s)) (1 + O(1/κₙ))`, `U″(0) ≠ 0`).

**Prerequisites.**

Present:

- Section 5's Gaussian row: `Analysis/Gaussian.gaussian_integral`
  (`∫ exp (−x²)` over the line is `√π`).
- Section 6's convergence in distribution (a), (b):
  `Probability/WeakConvergence.weak_conv`,
  `converges_in_distribution` (under `Univalence` and
  `ExcludedMiddle`); `Probability/NormalDensity.normal_density`,
  `std_normal`.
- Lévy's continuity theorem, section 22 "Characteristic functions
  (c4)": `Statistics/LevyContinuity.levy_continuity`, with
  `Statistics/CharacteristicFunction.char_fn` and
  `Statistics/CharFnNormal.char_fn_normal`. `AnalyticCombinatorics/`
  may import `Statistics/` since 2026-11-17.
- The previous rows: the saddle-point bound (first row above) and the
  coefficient formula on circles (second row, lemma 7).

Absent:

- Probability generating functions and Laplace transforms (moment
  generating functions) of a random variable: no declaration and no map
  row.
- The Berry–Esseen inequality: no declaration and no map row. The speed
  `O(1/κₙ + 1/√βₙ)` in (30) depends on it; the limit law without speed
  needs only statement 3.
- The saddle-point method itself: integrals along a path through a
  saddle point, Laplace's method for `∫ e^(−n g)`, Hayman admissibility.
- The complex logarithm of a non-vanishing analytic function near a
  point (for `log pₙ(u)` and `log G`); section 25, "Holomorphic
  functions (c3)", is absent.
- A way for this section to use `Statistics/`: either a change to the
  imports table or placing the limit-law files in `Statistics/`. That is
  the owner's decision.

**Split.**

1. Laplace's method on the real line for `∫ e^(−n g(x)) dx` with a
   quadratic minimum, from `gaussian_integral`. No locator in the book
   was read for this as a separate statement; it is the content of SP2
   and SP3, p. 553.
2. Theorem VIII.4, p. 565, for one explicit function first: `G = eᶻ`,
   giving `1/n! ∼ eⁿ/(nⁿ √(2πn))` (p. 553, (20)), to be compared with
   `Analysis/Stirling.stirling_formula`.
3. Hayman admissibility and Theorem VIII.4 in general (Definition
   VIII.1, p. 565).
4. Probability generating functions; mean and variance as `m`, `v` of
   (27), p. 645 (shared with this section's "Parameters" row).
5. The quasi-powers limit law without speed: (28) gives pointwise
   convergence of the characteristic functions of the standardised
   `Xₙ`, then statement 3. Locators: Theorem IX.8, pp. 645–646; Theorem
   IX.4, p. 639.
6. The Berry–Esseen inequality (Theorem IX.5, p. 641), then the speed
   in (30).

No fault was found in the pages read for this row.

**Checked against.** F&S, pp. 553, 565, 639, 641, 645–646 (rendered pages).
Not read: F&S, (47): a(r), b(r). The Quince declarations named were found by
`git grep` at `1fdfd005`; nothing was typechecked.
