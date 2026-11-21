# Hints: 18. Computational complexity

Hints for the absent original nodes of section 18 of the
[concept map](../concept-map/18-complexity.md); [README.md](README.md) says what a
hint holds. The statements below typecheck, with their proofs
`Admitted`, against `05b6a89`.

The whole section is absent, so `theories/Complexity/` does not exist.
The first batch adds the directory, its `README.md`, and its row in
[standards/imports-and-layers.md](../standards/imports-and-layers.md):
HoTT, `Hierarchy/`, `Combinatorics/`, `Numbers/`, `Reals/`,
`Analysis/`, `Algebra/`, `Topology/`, `Categories/`, `TypeTheory/` and
`Complexity/`. No layer imports `Complexity/`, so the row makes no
cycle. Every definition marked "proposed" below is new; the searches
named under **Already in Quince** found no existing one.

## Asymptotic notation

**Statements.** Knuth's 1976 note and *Concrete Mathematics* were not
read (no open copy). The same definitions and facts were read in
Lehman, Leighton and Meyer, *Mathematics for Computer Science*
(revised 2018-06-06), section 14.7, pp. 630–636:

- Definition 14.7.9: for `g ≥ 0`, `f = O(g)` iff there are `c ≥ 0`
  and `x₀` with `|f(x)| ≤ c g(x)` for all `x ≥ x₀`.
- Definition 14.7.13: `f = Θ(g)` iff `f = O(g)` and `g = O(f)`.
  Definition 14.7.15: `f = Ω(g)` means `g = O(f)`.
- Definition 14.7.1: `f = o(g)` iff `lim f(x)/g(x) = 0`.
- Lemma 14.7.2: `c · o(g) = o(g)`, and `x^a = o(x^b)` for
  `0 ≤ a < b`. Lemma 14.7.3: `log_a x = o(x^ε)` for `a > 1`, `ε > 0`.
  Corollary 14.7.4: `x^b = o(a^x)` for `a > 1`.
- Lemma 14.7.7: `o` implies `O`. Lemma 14.7.8: `f = o(g)` excludes
  `g = O(f)`.

Polynomial bounds follow Balbach, *The Cook-Levin theorem* (AFP entry
`Cook_Levin`, release 2026-02-06), section 2.1.4: `big-oh g f` is
`∃ c m. ∀ n > m. g n ≤ c · f n` over `nat`, `big-oh-poly f` is
`∃ d. big-oh f (λn. n^d)`, and `big-oh-poly-composition` closes the
latter under composition with no monotonicity hypothesis.

**Route.**

1. Define `O` over `nat -> R` with `Rabs` on both sides, so that it is
   a preorder with no sign hypothesis, and with section 12's
   `eventually` filter for "for all `x ≥ x₀`". `Ω` is `O` flipped, `Θ`
   is both, and `o` takes every `ε > 0`.
2. Preorder: reflexivity at `c = 1`; transitivity multiplies the
   constants and intersects the two `eventually` sets by
   `isfilter_eventually`.
3. Closure: sums by the triangle inequality and `c₁ + c₂`; products by
   `Rabs_mult` and `c₁ c₂`; the maximum of `|f|` and `|g|` lies between
   half their sum and their sum; composition `f ∘ h` needs only `h`
   unbounded (each `N` is eventually below `h n`).
4. `o` gives `O` at `ε = 1`. If `g` is eventually nonzero, `f = o(g)`
   and `g ≤ c |f|` meet at `ε = 1 / (2c)` in `|g| ≤ |g| / 2`, so `g`
   is eventually zero, a contradiction.
5. The `nat -> nat` form is `O` through `INR`. Its agreement with a
   `nat` constant (Balbach's form) takes `c < INR N` from
   `archimedes`, `INR_mul_nat`, and the order reflection
   `INR_le_inv` (`INR n ≤ INR m -> n ≤ m`), all three in
   `Reals/Archimedean` since S18-3.
6. The growth scale. Powers: `n^a / n^b = n^(-(b-a))`, below `ε` once
   `n ≥ ε^(-1/(b-a))`, by the `power` lemmas. Logarithms: write
   `ln n = (2/ε) ln (n^(ε/2)) ≤ (2/ε) n^(ε/2)` by `ln_Rpower` and
   `ln_le_sub1`, then use the power case. Exponentials: with
   `a = exp (ln a)`, `exp_ge_pow` at `k + 2` bounds `n^k / a^n` by a
   constant over `n²`.
7. Polynomial bounds compose as in Balbach: bound `f` on the finitely
   many small arguments by their maximum, and by `c m^e` beyond; then
   `f (g n) ≤ C + c (c' n^d)^e`, which is `O(n^(de))`.
8. Relate `o` to MCS's limit form by `Un_cv` when `g` is never zero.

**Lemmas in build order.**

```coq
(* proposed shapes, Complexity/Asymptotic *)
Definition big_o (f g : nat -> R) : HProp
  := Build_HProp (merely {c : R & eventually (fun n => Build_HProp (Rabs (f n) ≤ c * Rabs (g n)))}).
Definition big_omega (f g : nat -> R) : HProp := big_o g f.
Definition big_theta (f g : nat -> R) : Type := big_o f g * big_o g f.
Definition little_o (f g : nat -> R) : Type
  := forall eps : R, 0 < eps -> eventually (fun n => Build_HProp (Rabs (f n) ≤ eps * Rabs (g n))).

Lemma big_o_refl (f : nat -> R) : big_o f f.
Lemma big_o_trans (f g h : nat -> R) : big_o f g -> big_o g h -> big_o f h.
Lemma big_theta_sym (f g : nat -> R) : big_theta f g -> big_theta g f.
Lemma big_o_scal (c : R) (f g : nat -> R) : big_o f g -> big_o (fun n => c * f n) g.
Lemma big_o_plus (f g h : nat -> R) : big_o f h -> big_o g h -> big_o (fun n => f n + g n) h.
Lemma big_o_mult (f1 f2 g1 g2 : nat -> R)
  : big_o f1 g1 -> big_o f2 g2 -> big_o (fun n => f1 n * f2 n) (fun n => g1 n * g2 n).
Lemma big_theta_max_plus (f g : nat -> R)
  : big_theta (fun n => Rmax (Rabs (f n)) (Rabs (g n))) (fun n => Rabs (f n) + Rabs (g n)).
Lemma big_o_compose (f g : nat -> R) (h : nat -> nat)
  (hh : forall N : nat, eventually (fun n => Build_HProp (N <= h n)%nat))
  : big_o f g -> big_o (fun n => f (h n)) (fun n => g (h n)).
Lemma little_o_big_o (f g : nat -> R) : little_o f g -> big_o f g.
Lemma little_o_not_big_o (f g : nat -> R)
  (hg : eventually (fun n => Build_HProp (0 < Rabs (g n))))
  : little_o f g -> ~ big_o g f.

Definition big_o_nat (f g : nat -> nat) : HProp
  := big_o (fun n => INR (f n)) (fun n => INR (g n)).
Lemma big_o_nat_iff (f g : nat -> nat)
  : big_o_nat f g
    <-> merely {c : nat & eventually (fun n => Build_HProp (f n <= c * g n)%nat)}.

(* Complexity/GrowthScale *)
Lemma power_little_o (a b : R) (ha : 0 ≤ a) (hab : a < b)
  : little_o (fun n => power (INR n) a) (fun n => power (INR n) b).
Lemma ln_little_o_power (eps : R) (he : 0 < eps)
  : little_o (fun n => ln (INR n)) (fun n => power (INR n) eps).
Lemma pow_little_o_exp (k : nat) (a : R) (ha : 1 < a)
  : little_o (fun n => pow (INR n) k) (fun n => pow a n).
Definition poly_bounded (f : nat -> nat) : HProp
  := Build_HProp (merely {d : nat & big_o_nat f (fun n => nat_pow n d)}).
Lemma poly_bounded_compose (f g : nat -> nat)
  : poly_bounded f -> poly_bounded g -> poly_bounded (fun n => g (f n)).
Lemma little_o_iff_cv (f g : nat -> R) (hg : forall n, 0 < Rabs (g n))
  : little_o f g <-> Un_cv (fun n => f n / g n) 0.
```

**Already in Quince.**

- `Topology/FilterConstructions`: `eventually` on `nat` and
  `isfilter_eventually`. Use them; do not define a second "eventually".
- `Reals/Abs` (`Rabs`, `Rabs_pos`), `Reals/AbsTriangle` (`Rabs_triang`,
  `Rabs_mult`), `Reals/MinMax` (`Rmax`, `Rmax_l`, `Rmax_r`,
  `Rmax_lub`).
- `Reals/Axioms`: `archimedes`, `INR_add`; `Reals/Archimedean`:
  `INR_le`, `INR_lt`, `INR_le_inv`, `INR_mul_nat`, `INR_nat_pow`.
- `Analysis/Ln` (`ln_le_sub1`, `ln_le`, `ln_pow`),
  `Analysis/Rpower` (`ln_Rpower`), `Analysis/RealPower` (`power`,
  `power_plus`, `power_le_base`, `power_pos`),
  `Analysis/ExpPolyDecay` (`exp_ge_pow`, and `poly_exp_decay` for the
  real-variable form), `Analysis/Sequences` (`Un_cv`).
- The kernel's `nat_pow` and `nat_max`.
- No `big_o`, `little_o`, `big_theta` or asymptotic class exists
  (searched by `grep` for these names and for `landau`, `asymp`).

**Obstacles.**

- Scope: the row's "composition with monotone maps" is true on the
  inside (`f ∘ h` for `h` unbounded, monotone or not), but false on the
  outside: `2n = O(n)`, yet `2^(2n)` is not `O(2^n)`, and `n ↦ 2^n` is
  monotone. Outer composition needs a map of polynomial growth
  (`F (c x) ≤ C F x`). State the inside form and polynomial bounds, as
  above.
- Numerals: `2` in `(2/ε)` is fine; constants above `4` in
  `hierarchy_scope` must be written as products (`pitfalls.md`,
  Notations).
- `power 0 e = 0` and `ln 0` is unspecified, but every statement here
  is eventual, so `n = 0` never matters. Keep it that way: do not state
  pointwise bounds at `n = 0`.
- `big_theta` is a product of two `HProp`s and so a proposition itself;
  if instance search needs `IsHProp (big_theta f g)`, add the instance.
- MCS is CC BY-SA and the AFP entry is BSD: take statements, copy no
  proof text (licensing standard).
- Nothing here needs `ExcludedMiddle`: `R`'s order is decidable by
  `Rle_lt_dec`.

**Split.** (a) `Complexity/Asymptotic`, route steps 1–5 and 8, one
batch. (b) `Complexity/GrowthScale`, steps 6–7, one batch.

**Checked against.** Lehman, Leighton and Meyer (2018), pp. 630–636,
text and the rendered pp. 630 and 632; Balbach, AFP `Cook_Levin`,
section 2.1.4 (text); Knuth (1976) and *Concrete Mathematics* not read.
The statements typechecked at `05b6a89`.

**(a) landed** on 2026-10-30 as `Complexity/Asymptotic` and
`Complexity/AsymptoticSmall`, with the layer row, the README and
`LAYER_IMPORTS`; the statements above, plus `eventually_map`,
`eventually_map2`, `big_o_intro`, `big_o_abs_const` (the constant may
be taken nonnegative), `big_theta_refl`, `big_theta_trans`,
`big_o_scal_l` and `INR_le_inv` (now in `Reals/Archimedean`). `strip_truncations` opens every
truncated hypothesis, `eventually` ones included, so a hypothesis
stripped as a side effect has to be given back as `tr e`. `field_paths`
leaves a `Logic.and` of `Req` disequalities, each closed by
`Rlt_Req_neq'`. `Rinv_l` is `x * / x = 1`; the other order is
`Ring.Rinv_l_left`. Both files compile in a few seconds. For (b), route
steps 6–7.

**(b) landed** on 2026-10-30 as `Complexity/GrowthScale` and
`PolyBound` (split off for length), with
`big_o_little_o_trans`, `little_o_big_o_trans` and `little_o_scal`
added to `AsymptoticSmall`, through which every growth fact goes: `ln`
is `O(n^(ε/2))`, and `n^k` is `o(n^(k+1))` with `n^(k+1) = O(aⁿ)` by
`exp_ge_pow`. `power_little_o` needs no `0 ≤ a`, and
`log_little_o_power` no `a > 1`. Polynomial bounds pass through
`poly_bounded_offset` (`f n ≤ b + c n^d` everywhere, `b` from
`max_below`), as Balbach's proof does. Pitfalls met: `strip_truncations`
fails with "Failed to progress" when the goal is `little_o`, a product
of truncations rather than one, so introduce `eps` first; `cbn` unfolds
`pow x (S k)` into `x * pow x k`; `INR 1 = 1` is `cbn; ring_paths`;
`Rle_of_eq` takes both sides explicitly. The file compiles in a few
seconds.

## Asymptotic notation (a2)

Continues `docs/hints/18-complexity.md`'s "Asymptotic notation". Ready:
(a) is present.

**Statements.** Lehman, Leighton and Meyer (2018).

- F1 (Definition 14.7.5, p. 631). For `f, g : ℝ → ℝ` with `g` nonnegative,
  `f = O(g)` iff `limsup_{x→∞} |f(x)|/g(x) < ∞`. The limit superior is
  footnote 6, p. 631: `limsup h(x) = lim_{x→∞} lub_{y≥x} h(y)`.
- F2 (Lemma 14.7.6, p. 631). If `f` has a finite or infinite limit at
  infinity, its limit and limit superior are the same.
- F3 (Definition 14.7.9, p. 632). `f = O(g)` iff there are `c ≥ 0` and
  `x_0` with `|f(x)| ≤ c g(x)` for all `x ≥ x_0`. The book calls it
  equivalent (p. 632) without proof; Quince's `big_o` is F3.

The book takes F2 for granted (p. 631) and proves neither F2 nor the
equivalence. Departures: sequences `nat → ℝ`, as Quince's `big_o`;
`|g|` in place of `g`, as `big_o`; `g` eventually nonzero (see Faults).
"`limsup u < ∞`" is stated as `limsup_finite u`, eventual boundedness
above, which needs no limit superior as a number: for a sequence bounded
below (here `|f|/|g| ≥ 0`) the two agree classically. F2 is stated with a
relational `IsLimsup`.

**Route.**

1. L1-L2: `limsup_finite`, `IsLimsup` (eventually `≤ l + ε`, frequently
   `≥ l − ε`); L3: `IsLimsup u l` gives `limsup_finite u`; L4: uniqueness.
2. L5 (F1 ⇔ F3, given `0 < |g|` eventually): divide or multiply by `|g n|`
   under `eventually_map2` of the hypothesis and the bound.
3. L6 (F2, finite): from `Un_cv` both halves of `IsLimsup` follow with the
   same `N`.
4. L7 (F2, infinite): `cv_infty u` and an eventual bound `M` meet at
   `M + 1 < u n ≤ M`.
5. L8-L9: the uses of Lemmas 14.7.7 and 14.7.8 (p. 632): a finite limit of
   `|f|/|g|` gives `f = O(g)`; an infinite one gives `¬ f = O(g)`.

**Lemmas in build order.**

L1-L2 (definitions), with a test.

```coq
Definition limsup_finite (u : nat -> R) : HProp
  := Build_HProp (merely {M : R & eventually (fun n => Build_HProp (u n ≤ M))}).

Definition IsLimsup (u : nat -> R) (l : R) : Type
  := forall eps : R, 0 < eps ->
       prod (eventually (fun n => Build_HProp (u n ≤ l + eps)))
            (forall N : nat, merely {n : nat & prod (N <= n)%nat (l - eps ≤ u n)}).

Example limsup_finite_const (c : R) : limsup_finite (fun _ => c)
  := tr (c; tr (0%nat; fun n _ => Rle_refl c)).
```

L3. A limit superior is finite.

```coq
Lemma limsup_finite_of (u : nat -> R) (l : R) : IsLimsup u l -> limsup_finite u.
```

L4. The limit superior is unique.

```coq
Lemma limsup_unique (u : nat -> R) (l l' : R) : IsLimsup u l -> IsLimsup u l' -> l = l'.
```

L5 (F1 ⇔ F3).

```coq
Theorem big_o_iff_limsup (f g : nat -> R)
  (hg : eventually (fun n => Build_HProp (0 < Rabs (g n))))
  : big_o f g <-> limsup_finite (fun n => Rabs (f n) / Rabs (g n)).
```

L6 (F2, finite limit).

```coq
Theorem cv_limsup (u : nat -> R) (l : R) : Un_cv u l -> IsLimsup u l.
```

L7 (F2, infinite limit).

```coq
Theorem cv_infty_limsup (u : nat -> R) : cv_infty u -> ~ limsup_finite u.
```

L8, L9.

```coq
Corollary big_o_of_cv (f g : nat -> R) (l : R)
  (hg : eventually (fun n => Build_HProp (0 < Rabs (g n))))
  (h : Un_cv (fun n => Rabs (f n) / Rabs (g n)) l)
  : big_o f g.

Corollary not_big_o_of_cv_infty (f g : nat -> R)
  (hg : eventually (fun n => Build_HProp (0 < Rabs (g n))))
  (h : cv_infty (fun n => Rabs (f n) / Rabs (g n)))
  : ~ big_o f g.
```

**Already in Quince.** `Complexity/Asymptotic` (`big_o`, which is
`merely {c & eventually (|f n| ≤ c |g n|)}`, `eventually_map`),
`AsymptoticSmall` (`little_o_big_o`, `little_o_not_big_o`,
`little_o_iff_cv`, which asks `0 < |g n|` for every `n`),
`Topology/FilterConstructions` (`eventually`), `Analysis/Sequences`
(`Un_cv`), `Analysis/ProductDivergent` (`cv_infty`), `Reals/Completeness`
(`completeness`). Quince has no limit superior of a real sequence:
Bolzano-Weierstrass (b) in section 5 (absent, with a hint) proposes
`limsup u hb` for bounded sequences. L1-L9 do not need it; if it lands
first, add `IsLimsup u (limsup u hb)` as a bridge rather than a second
definition.

**Obstacles.** No excluded middle beyond the cuts' (every step is an
eventual bound).
Under `nat_scope`, `*` in `{x : A & P * Q}` is the product of numbers
(`pitfalls.md`, Notations); write `prod` as above.

**Split.** One session: (x1), L1-L9; locators Definition 14.7.5 and
Lemma 14.7.6, p. 631, Definition 14.7.9, p. 632.

**Faults in the source.** Checked on the rendered pp. 631-632.

1. Definition 14.7.5 (p. 631) allows `g` to vanish, but `|f(x)|/g(x)` is
   then undefined, and Definition 14.7.9 (p. 632) is not equivalent to it:
   `f = g = 0` satisfies 14.7.9 and leaves 14.7.5's quotient undefined.
   Corrected: `g` positive from some point on.
2. The proof of Lemma 14.7.8 (p. 632) computes `1/0 = ∞`; it needs `f`
   positive from some point on for `g/f` to be defined.

**Checked against.** Lehman, Leighton and Meyer, *Mathematics for Computer
Science* (2018), pp. 631–632 (rendered pages). The Quince declarations named
were found by `git grep` at `5b0ed38c`; the statements typecheck at
`f34319d0`, with their proofs `Admitted` unless a proof is shown, in a
scratch file outside the repository.

## Recurrences

**Statements.**

- Lehman, Leighton and Meyer (2018), Theorem 22.4.2 (Master Theorem),
  p. 1015, for `T(n) = a T(n/b) + g(n)`: if `g = O(n^(log_b a - ε))`
  then `T = Θ(n^(log_b a))`; if `g = Θ(n^(log_b a) log^k n)` with
  `k ≥ 0` then `T = Θ(n^(log_b a) log^(k+1) n)`; if
  `g = Ω(n^(log_b a + ε))` and `a g(n/b) < c g(n)` for some `c < 1` and
  large `n`, then `T = Θ(g)`. Its p. 1013 says that a zero boundary
  value can give `T = 0`, a case the statement ignores.
- Leighton, "Notes on better master theorems for divide-and-conquer
  recurrences" (MIT, 1996-10-09), Theorem 1, p. 2 (Akra–Bazzi):
  `T(x) = Σ aᵢ T(bᵢ x) + g(x)` for `x > x₀` with `aᵢ > 0`,
  `bᵢ ∈ (0, 1)`, and `g` of polynomial growth (`c₁ g(x) ≤ g(u) ≤ c₂ g(x)`
  for `u ∈ [bᵢ x, x]`). With `p` the real root of `Σ aᵢ bᵢ^p = 1`,
  `T(x) = Θ(x^p (1 + ∫₁ˣ g(u) / u^(p+1) du))`. Theorem 2, p. 6: the
  same when `bᵢ x` is perturbed by `hᵢ(x)` with
  `|hᵢ(x)| ≤ x / log^(1+ε) x`, which covers floors and ceilings.
- Eberl's AFP entry `Akra_Bazzi` (release 2026-02-06), section 5:
  the master theorem for `f : nat ⇒ real` with integer subterms
  `tᵢ x = bᵢ x + hᵢ(x)` (`akra-bazzi-term`), lemmas `master1`,
  `master2-1` to `master2-3`, `master3`. Eberl's 2017 paper itself was
  not read (no open copy found).
- Lehman, Leighton and Meyer (2018), section 22.3, pp. 1004–1006:
  Theorem 22.3.1, a linear combination of solutions of a homogeneous
  linear recurrence is a solution; the characteristic equation; a
  root `r` gives the solution `rⁿ`, and a root of multiplicity `k`
  gives `rⁿ, n rⁿ, …, n^(k-1) rⁿ`.
- CLRS, chapter 4, was not read (closed).

**Route.**

1. Work over `nat` with the kernel's division, which is the floor:
   `T (S n) = a T (S n / b) + g (S n)` for a natural `b ≥ 2`. Count
   the base-`b` digits of `n`; `b^(L-1) ≤ n < b^L` for `n ≥ 1`.
2. Unfold: `T n = a^L T 0 + Σ_{j<L} a^j g (n / b^j)`, by induction on
   `n` with `nat_div_div_l` for the iterated quotient.
3. `a^L` is `Θ(n^e)` with `e = ln a / ln b`, since `a^L` is
   `exp (L ln a)` and `L` is within 1 of `ln n / ln b`. The hypothesis
   `T 0 > 0` makes this term a lower bound; it is the boundary case of
   p. 1013 made explicit.
4. Case 1: `g (n / b^j) ≤ C (n / b^j)^(e-ε)`, and the sum becomes
   `n^(e-ε) Σ (b^ε)^j`, a geometric sum (`GP_finite`) whose ratio
   exceeds 1, dominated by its last term `≈ n^ε`. Case 2: the ratio is
   1, and the sum is `n^e Σ_{j<L} (ln (n / b^j))^k`, which is
   `Θ(n^e (ln n)^(k+1))`. Case 3: the regularity condition gives
   `a^j g (n / b^j) ≤ c^j g n`, so the sum lies between `g n` and
   `g n / (1 - c)`; `n^e = o(g)` absorbs the first term.
5. The floor costs care when `n / b^j` is small: `g = Θ(...)` holds
   only eventually, so split the sum at the first `j` with
   `n / b^j` below the threshold. The remaining terms are boundedly
   many values of `g` times `a^j`, which is `O(n^e)`.
6. Akra–Bazzi (far): `p` exists by the intermediate value theorem,
   since `Σ aᵢ bᵢ^p` falls strictly from `∞` to `0`. Leighton's proof is
   an induction over the intervals `(x₀ + j - 1, x₀ + j]`, with his
   Lemma 1 bounding `x^p ∫_{bᵢx}^x g(u)/u^(p+1) du` between `c₃ g` and
   `c₄ g`. The integral needs section 5's integration rows, and the
   integer form needs Theorem 2 or Eberl's discrete version.
7. Linear recurrences over a commutative ring: closure under linear
   combinations is ring algebra; a solution is fixed by its first `d`
   values (strong induction); `rⁿ` solves the recurrence iff `r` is a
   root of the characteristic polynomial, by `peval` being a ring map.

**Lemmas in build order.**

```coq
(* Complexity/MasterTheorem; the Context hypotheses are used by the proofs *)
Section Master.
  Context (a : R) (ha : 0 < a) (b : nat) (hb : (2 <= b)%nat)
    (g : nat -> R) (hg : forall n, 0 ≤ g n)
    (T : nat -> R) (hT0 : 0 < T 0%nat)
    (hT : forall n, T (S n) = a * T (S n / b)%nat + g (S n)).

  Fixpoint digits_fuel (fuel n : nat) : nat :=
    match fuel with
    | O => O
    | S k => match n with O => O | S _ => S (digits_fuel k (n / b)%nat) end
    end.
  Definition digits (n : nat) : nat := digits_fuel n n.

  Lemma digits_div (n : nat) : digits (S n) = S (digits (S n / b)%nat).
  Lemma digits_pow_bounds (n : nat)
    : (nat_pow b (digits (S n) - 1) <= S n)%nat * (S n < nat_pow b (digits (S n)))%nat.
  Lemma master_unfold (n : nat)
    : T n = pow a (digits n) * T 0%nat
            + sum_range (fun j => pow a j * g (n / nat_pow b j)%nat) (digits n).
  Definition crit_exp : R := ln a / ln (INR b).
  Lemma pow_digits_theta
    : big_theta (fun n => pow a (digits n)) (fun n => power (INR n) crit_exp).
  Theorem master_case1 (eps : R) (he : 0 < eps)
    (h : big_o g (fun n => power (INR n) (crit_exp - eps)))
    : big_theta T (fun n => power (INR n) crit_exp).
  Theorem master_case2 (k : nat)
    (h : big_theta g (fun n => power (INR n) crit_exp * pow (ln (INR n)) k))
    : big_theta T (fun n => power (INR n) crit_exp * pow (ln (INR n)) (S k)).
  Theorem master_case3 (eps : R) (he : 0 < eps)
    (h : big_omega g (fun n => power (INR n) (crit_exp + eps)))
    (c : R) (hc : c < 1)
    (reg : eventually (fun n => Build_HProp (a * g (n / b)%nat ≤ c * g n)))
    : big_theta T g.
End Master.

(* Complexity/LinearRecurrence *)
Section Linear.
  Context {A : Type} `{IsCommutativeRing A} (d : nat) (c : nat -> A).

  Definition IsLinRecSolution (f : nat -> A) : Type
    := forall n, f (n + d)%nat = sum_range (fun i => c i * f (n + i)%nat) d.
  Lemma linrec_combination (s t : A) (f h : nat -> A)
    : IsLinRecSolution f -> IsLinRecSolution h -> IsLinRecSolution (fun n => s * f n + t * h n).
  Lemma linrec_unique (f h : nat -> A) (hf : IsLinRecSolution f) (hh : IsLinRecSolution h)
    (init : forall i, (i < d)%nat -> f i = h i) : forall n, f n = h n.
  Definition charpoly : poly (R := A)
    := npow var d - sum_range (fun i => const (c i) * npow var i) d.
  Lemma charpoly_root_iff (r : A)
    : peval idmap r charpoly = 0 <-> npow r d = sum_range (fun i => c i * npow r i) d.
  Lemma linrec_root_pow (r : A) (hr : peval idmap r charpoly = 0)
    : IsLinRecSolution (fun n => npow r n).
End Linear.
```

**Already in Quince.**

- The kernel's `Spaces.Nat.Division`: `n / m` (the floor),
  `nat_div_div_l` (`(n / m) / k = n / (m * k)`), `nat_div_lt`,
  `nat_div_mod_spec`.
- `Analysis/GeometricSeries.GP_finite` (over `sum_f_R0`, which
  `Reals/Sum` defines as `sum_range f (S N)`), `GP_sum`.
- `Hierarchy/RangeSum` (`sum_range`, `sum_range_le`,
  `sum_range_const`), `Hierarchy/Power.npow`, `Reals/Pow.pow`.
- `Analysis/RealPower`, `Analysis/Ln`, `Analysis/ExpPolyDecay` as in
  the row above.
- `Algebra/Polynomial` (`poly`, `var`, `const`), `Algebra/PolyRing`
  (`iscommutativering_poly`, `isringhom_const`), `Algebra/PolyEval`
  (`peval`, `isringhom_peval`, `peval_const`), `Algebra/RingHom`
  (`isringhom_id`).

**Obstacles.**

- The master theorem is stated here for one subproblem `a T (n / b)`
  with `b` natural and the floor. MCS states it for `T(n/b)` over the
  reals; Leighton's Theorem 2 and Eberl's `akra-bazzi-term` are what
  justify the floor. Several subproblems of different sizes
  (`T (n / 3) + T (2n / 3)`) need Akra–Bazzi.
- Case 2 at `n = 1`: `ln 1 = 0` makes the bound function zero there,
  harmless because `Θ` is eventual.
- Leighton's Lemma 1 proof, p. 3, defines `c₃` with `c₂` where the line
  above it has `c₁` (read on the rendered page); `c₁` is meant.
- Akra–Bazzi needs `∫₁ˣ g(u) / u^(p+1) du` (section 5's integration
  rows) and the root `p` (the intermediate value theorem); neither is
  needed for the master theorem above.
- Scope: the row's "linear recurrences by the characteristic
  polynomial" overlaps section 30's meromorphic asymptotics row
  (rational generating functions, Fibonacci). This row should own the
  algebraic statements (solutions, roots), and section 30 the
  generating-function route. The closed form for distinct roots,
  every solution a combination `Σ sᵢ rᵢⁿ`, needs Vandermonde
  invertibility from section 11 and is not in the lemmas above.

**Split.** (a) master theorem cases 1–3 with the floor, steps 1–5, one
or two batches (unfolding and case 3, then cases 1 and 2). The map
splits it as (a1) steps 1–3, (a2) case 3, (a3a) case 1 and (a3b)
case 2 ((a3) was split on 2026-10-30).
(b) linear recurrences, step 7, one batch. (c) Akra–Bazzi, step 6, far,
after section 5's integration and the IVT are in use here; the map
splits it (2026-10-30) as (c1) the exponent `p`, (c2) Leighton's
Lemma 1, (c3) his Theorem 1 over the reals, (c4) his Theorem 2 with
floors (far); (c4) is split (2026-10-30) as (c4a) Theorem 2 from
conditions on `x₀`, (c4b) those conditions from the bound on `hᵢ`, and
(c4c) floors and ceilings over the naturals; (c4b) is split again as
(c4b1) the correction past a threshold and (c4b2) the theorem as
stated.

**Checked against.** Lehman, Leighton and Meyer (2018), pp. 1004–1006,
1013 and 1015 (text, and the rendered pp. 1013 and 1015); Leighton
(1996), pp. 2–6 (text, and the rendered p. 3); Eberl, AFP
`Akra_Bazzi`, sections 4–5 (text); CLRS chapter 4 and Eberl (2017) not
read. The statements typechecked at `05b6a89`.

**(a1) landed** on 2026-10-30 as `Complexity/DivideConquer`:
`digits b n` by fuel (`digits_fuel_enough`, `digits_div`),
`digits_pow_bounds` stated for `n.+1` with `L - 1` written as
`digits b (n.+1 / b)`, `master_unfold`, `crit_exp`,
`pow_digits_exp` (`a^L = n^e exp (s ln a)` with `s ∈ [0, 1]`) and
`pow_digits_theta`; since S18-7 (2026-10-31) the digit counts are in
`Combinatorics/DigitCount`; since S18-3, `INR_nat_pow` is in
`Reals/Archimedean` and `nat_div_lt_self` (`n / b < n`) in
`Combinatorics/NatDivModLaws`. The
kernel's `Spaces.Nat.Division` is above the kernel line: import
`Combinatorics/NatDivMod`, `NatDivModLaws`, `NatDivModCancel`, which
carry the same names (`nat_div_div_l`, `nat_leq_mul_div_l`,
`nat_div_mod_spec`). For (a2), case 3 starts from `master_unfold`: the
`j = 0` term gives `T ≥ g` for `n ≥ 1`, and `pow_digits_theta` with
`n^e = o(n^(e+ε))` (`power_little_o`) and `big_o_little_o_trans`
absorbs the first term.

**(a2) landed** on 2026-10-30 as `Complexity/MasterTheorem`, by a
shorter route than the one above: neither `master_unfold` nor
`pow_digits_theta` is used. `T ≥ 0` by strong induction gives
`g (S n) ≤ T (S n)`; for the upper bound, past a threshold `N ≥ 1`
where `g > 0` and the regularity condition hold, strong induction
gives `T n ≤ K g n` with `K = 1 + 1/(1 - c) + a M S`, where `M` is the
`fold_range Rmax` of `T` below `N` and `S` that of `1 / g` below `b N`
(`n / b < N` gives `n < b N` by `NatDivModLaws.nat_lt_mul_div_succ`).
The `Ω` hypothesis only makes `g` eventually positive
(`master_case3_pos` takes that directly). `g ≥ 0` and `T 0 ≥ 0` are
hypotheses. (a3) needs `master_unfold` and the geometric sums.

**(a3a) landed** on 2026-10-30 as `Complexity/MasterCase1`, again
without `master_unfold` or `GP_finite`: the substitution method in
digit form. With `L = digits b n` and `g (S m) ≤ C r^L` for all `m`
(`0 < r < a`), strong induction gives `T (S m) ≤ K a^L - D r^L` with
`D (a - r) = C r` (`master_digits_upper`); `digits_div` makes the floor
exact, and the case `S m / b = 0` fixes `K = T 0 + (C + D) r / a`.
`master_lower` gives `a^L T 0 ≤ T n` for `g ≥ 0`. The book's
`O(n^(e - ε))` becomes `O(r^L)` for `r = exp (ln a - ε ln b)`, since
`crit_exp r b = e - ε` and `pow_digits_theta` at `r`; the `n` below the
`O`'s threshold join `C` through `fold_range Rmax` of `g n / r^L`.
For (a3b), the same digit form should serve: with `g (S m) ≤ C a^L L^k`
(natural `k`; `ln n` is within `ln b` of `L ln b`), the invariant
`T n ≤ K a^L L^(k+1)` closes with `K ≥ C` and `T 0`, as
`(L - 1)^(k+1) ≤ L^(k+1) - L^k`. The lower bound holds only past the
`Θ`'s threshold, so it needs `T ≥ 0` and an invariant that starts at
the threshold's digit count.

**(a3b) landed** on 2026-10-30 as `Complexity/MasterCase2`, for a
natural `k` (the book's `k ≥ 0` is real; a real `k` needs `power` in
place of `pow` throughout). As planned above: `ln_digits_theta` and
`big_o_pow` turn the `Θ` hypothesis into `g = Θ(a^L L^k)`
(`scale_theta`); the upper invariant has `K = T 0 + C`; the lower one
is `a^L (L - L0)^(k+1) ≤ (k + 1) M T n` from `L0 = digits b N` on, by
`pow_succ_step`, and `L ≥ 2 L0` (for `n ≥ b^(2 L0)`) gives
`L ≤ 2 (L - L0)`. The digit and `ln` lemmas went into
`Complexity/DivideConquer`, `big_o_pow` into `Complexity/Asymptotic`.

**(b) landed** on 2026-10-30 as `Complexity/LinearRecurrence`, with
the statements above and `linrec_ext`, `linrec_zero`, `linrec_sum`,
`eval_linrec_charpoly` and `linrec_sum_roots` (`Σ_j s j (r j)^n` for roots
`r j`); `linrec_pow_iff` is the hint's `linrec_root_pow` with its
converse. The ring map's sum lemma, `ringhom_sum_range`, went into
`Algebra/RingHom`. A section-level `Local Instance` of `IsSemiRing A`
from `issemiring_isring` lets `sum_range_mult_l` find its class under
a commutative ring `Context`. Repeated roots (`n rⁿ` for a double
root, through the formal derivative) and the closed form for distinct
roots (Vandermonde, section 11) are not done. The examples over `Int`
compute `eval` of `linrec_charpoly` by `idpath`. `charpoly` and
`eval_charpoly` were taken by `LinearAlgebra/CharPoly`, so the
hint's names gained the `linrec_` prefix.

**(c1) landed** on 2026-10-30 as `Complexity/AkraBazziExponent`:
`ab_sum k a b p = Σ_{i<k} a i Rpower (b i) p`, continuous
(`continuity_ab_sum`, by `continuity_exp`) and strictly decreasing
(`ab_sum_lt`, from `ln (b i) < 0`); at least `1` at
`ab_lo = - ln (a 0) / ln (b 0)` and at most `1` at
`ab_hi = Σ_i |- ln A / ln (b i)|`, `A = Σ a`; `ab_exponent` by
`ivt_value_rev` on `[min ab_lo ab_hi, ab_hi]`, `contr_ab_exponent` by
`ab_sum_inj`. `Rpower` (`exp (p ln b)`) rather than `power` keeps the
sum continuous in `p` without a case on `b i > 0`; `ab_sum_power`
converts. `linarith` closes the steps with products once the products'
signs are given as hypotheses (`Rmult_le_pos` on differences), and
reads `/ 4` as a constant. Leighton's Lemma 1 (c2) needs
`x^p = Rpower x p` against section 5's integral over `[bᵢ x, x]`.

**(c2) landed** on 2026-10-30 as `Complexity/LeightonLemma`:
`poly_growth b c1 c2 g` for one ratio, `Rpower_window` (`u^q` on
`[b x, x]` between `x^q min (1, b^q)` and `x^q max (1, b^q)`, by cases
on the sign of `q`), `leighton_lemma1` from `RiemannInt_bounds` with the
integrability of `g u / Rpower u (p + 1)` on `[b x, x]` as a hypothesis
(polynomial growth does not give it), and `leighton_lemma1_uniform` over
`i < k` by `range_bounds`. `field_lra` closes the constant algebra once
`Rpower x (p + 1)` is rewritten to `Rpower x p * x`; a goal whose only
side condition is `1 ≠ 0` needs `field_paths; exact Req_1_neq_0`. For
(c3), Leighton's induction over `(x₀ + j - 1, x₀ + j]` needs
`∫₁ˣ` split at `bᵢ x` (`Analysis/IntegralAdditive`) and the same
integrability hypothesis on `[1, x]`.

**(c3) landed** on 2026-10-30 as `Complexity/AkraBazzi`:
`akra_bazzi_bounds` (`c₅ x^p (1 + G x) ≤ T x ≤ c₆ x^p (1 + G x)` for
`x ≥ 1`) and `akra_bazzi_theta` (`Θ` along `INR n`). Leighton's
intervals became an induction on `n` for `x ≤ x₀ + n`, with
`archimedes` eliminated into the bound, an HProp (`below_some_level`).
Section variables that `linarith` sees become arguments of every lemma
whose proof calls it, so a lemma used outside its section takes a long
positional list; the theorem stays in the section, and Lemma 1's
constants are lemma arguments, not a second `Context`. For (c4), the
perturbed arguments `b i x + h i x` break the identity
`(b i x)^p = b i^p x^p` that `ab_bound_shift` uses; Leighton's
conditions 4(a)-(d), p. 5, replace it.

**(c4a) landed** on 2026-10-30 as `Complexity/AkraBazziPerturbed`,
with `AkraBazzi`'s facts about `G` moved to a section of their own
(`ab_G_nonneg`, `ab_G_split`, `ab_G_le`, `ab_bound_base` take
`p g G hg0 hint hG`, `ab_G_split` without `hg0`) and
`below_some_level` lifted out with a lower bound `l` in place of `1`.

**S18-5 fixed** on 2026-10-31: (c3)'s own induction in `AkraBazzi` was
(c4a)'s with `h = 0`, `φ = 0`, so `akra_bazzi_bounds` and
`akra_bazzi_theta` moved to `Complexity/AkraBazziTheorem1` as instances
of `akra_bazzi_perturbed_bounds` and `_theta`, with `x₁ = 1`,
`β = 1 / x₀` and `β' = 1 - 1 / x₀` (`b i x₀ ≥ 1` and `(1 - b i) x₀ ≥ 1`
are `β ≤ b i ≤ β'`); `AkraBazzi` keeps `ab_bound`, `G`,
`below_some_level` and `ab_sum_scale`. `b i < 1` dropped out as a
hypothesis. Passing named section lemmas as the side conditions lets
the theorem and its corollary share them in one `exact` each.

**S18-8 fixed** on 2026-11-05: `AkraBazziPerturbed` (483 lines) split
into `Complexity/LeightonLemma2` (`leighton_lemma2`),
`Complexity/AkraBazziPerturbedSteps` (`perturbed_range` to
`perturbed_upper_all`) and `AkraBazziPerturbed` (the theorem, its `Θ`
and the example), with no statement changed. The steps file sets
`Default Proof Using "All"`, so every step takes the section's whole
`Context`; the theorem's file repeats that `Context` and applies each
step through a local notation `steps f` that supplies all of it.
Two flaws in the notes' proof shape the statement. Their 4(a) bounds
`(bᵢ x + hᵢ x)^p` below by `bᵢ^p x^p (1 - 1/(bᵢ log^(1+ε) x))^p`,
true for `p ≥ 0` only (for `p < 0` the minimum is at `1 + ...`). And
the stronger hypothesis `T x ≥ c₅ x^p (1 + φ x) (1 + G x)` with
`φ = 1/log^(ε/2) x` fails near `x = 1`, where `φ` is unbounded, so the
base case cannot be `[1, x₀]`. The file takes any `φ ∈ [0, 1/2]` on
`[x₁, ∞)` and the two inequalities the step needs (`h4a`, `h4b`) as
hypotheses, the arguments in `[β x, β' x]`, and `T` bounded on
`[x₁, x₀]`; `x₁ ≤ β x₀` keeps every argument at or above `x₁`. Lemma 2
needs no new integral facts: the window `[y, x]` sits inside
`[β x, x]`, so `integrand_window` at `β` bounds the integrand and the
length lies between `(1 - β') x` and `(1 - β) x`. With `φ ≤ 1/2`,
`2 c₅ c₄ ≤ 1` and `c₆ c₃ ≥ 2` absorb `g x`. For (c4b): with
`φ = 1/ln^(ε/2) x` (`Rpower (ln x) (-(ε/2))`) and
`|hᵢ x| ≤ x / ln^(1+ε) x`, take `y = bᵢ x (1 + t)`,
`|t| ≤ 1/(bᵢ ln^(1+ε) x)`; `(1 + t)^p ≥ 1 - 2|p||t|` for `|t| ≤ 1/2`
(by `exp z ≥ 1 + z` and `|ln (1 + t)| ≤ 2|t|`), while
`φ y - φ x ≥ c / ln^(1+ε/2) x` for some `c > 0`, since
`ln y ≤ ln x - δ` with `δ > 0` once `y ≤ β' x`; the gain
`ln^(-1-ε/2)` beats the loss `ln^(-1-ε)`. The upper condition is the
mirror image. `T` bounded on `[x₁, x₀']` for the new `x₀'` follows
from the recurrence by the same induction on `n`.

**(c4b1) landed** on 2026-10-30 as `Complexity/AkraBazziCorrection`,
by the plan above: `ln_one_plus_abs`, `one_plus_pow_bounds` (the upper
bound as `(1 + t)^p (1 - s) ≤ 1`, from `exp_tangent` at `0`, so no
division), `phi_gap` (from `exp_tangent` and `ln_le_sub1`),
`ab_phi_step` at one `x` and `ab_phi_conditions` with an explicit `X`.
(c4b) is split (2026-10-30): (c4b2) is Leighton's Theorem 2 as stated.
For it, `ab_phi_conditions` needs `β < bᵢ < β'`; take
`β = min bᵢ / 2`, `β' = (1 + max bᵢ) / 2` (`range_bounds`), then
`x₁ = X` and `x₀ ≥ max (X / β, 1 / (1 - β'))` for
`AkraBazziPerturbed`, whose `poly_growth β` is a hypothesis Leighton's
condition 3 does not give for `x < x₀`. `T` bounded on `[x₁, x₀]` needs
the arguments to stay at or above `1` past Leighton's `x₀` and below
`x - 1`, both from the window once `x` is large, and an induction on
`n` as in `AkraBazzi.below_some_level`; `k ≥ 1` follows from
`ab_sum k a b p = 1`.

**(c4b2) landed** on 2026-10-30 as `Complexity/AkraBazziTheorem2`.
`AkraBazziPerturbed` now takes Leighton's condition 3 on
`[bᵢ x + hᵢ(x), x]` for `x > x₀` in place of `poly_growth β`, through
`leighton_lemma2`'s growth on `[y, x]` alone and the new
`LeightonLemma.integrand_window_at`; that settles the open point, since
condition 3 gives growth on `[y, x]` only. The ratios avoid `k ≥ 1`:
`β = min (min bᵢ / 2) (1/4)` and `β' = max (1 - min (1 - bᵢ) / 2)
(3/4)` (two calls of `range_bounds`; its upper bound is at least `1`,
so it cannot give `β'`), and `Σ aᵢ > 0` comes from
`1 = Σ aᵢ bᵢ^p ≤ (Σ aᵢ) max bᵢ^p`. `T` bounded on `[1, x₀ + n]`
(`recurrence_bounded`) needs `g` bounded on a compact, which
`ab_g_bounded` reads off an upper Darboux sum of `g / u^(p+1)`
(`DarbouxSums.upper_sum_bound`). Both `n` and that bound are merely
given, so the theorem is the `Θ` (a proposition), not the constants.
Condition 1 (`T` well defined) is the hypothesis that every argument
lies in `[1, x - 1]` past `x₀`. Next, (c4c): the ceiling
`hᵢ(x) = ⌈bᵢ x⌉ - bᵢ x` has `|hᵢ| < 1`, and with `t = 1 + ε` the
minimum of `x / ln^t x` over `x > 1` is `(e/t)^t`, at least `1` when
`t ≤ e`; take `ε` small, or `x₀` large.

**(c4c) landed** on 2026-10-30 as `Analysis/NatRound`,
`Complexity/AkraBazziNatSteps` and `Complexity/AkraBazziNat`. The
ceiling and floor of a real are `minimal_n` over the decidable
`x ≤ INR n` (Archimedes gives the witness merely). The theorem takes a
rounding `r` within `1` of the identity on `[0, ∞)` and `T : nat → R`;
`ab_extend N` is `T ⌈x⌉` up to `N` and the recurrence past it, so the
real recurrence holds past `N` with `hᵢ x = r(bᵢ x) - bᵢ x`, and it
agrees with `T` at naturals `n ≥ 1`. `ε = 1` needs no threshold:
`ln L ≤ L / 2` (through `√L`) gives `x / ln² x ≥ 1` for every `x > 1`.
`N` is any natural past `2 / min bᵢ + 2 / min (1 - bᵢ) + n₀ + 2`, so
past it every argument lies in `(1, x - 1)`; up to it
`nat_recurrence_bounded` bounds `T`. Condition 3 is asked for real
`x > n₀` on `[r(bᵢ x), x]`, since `g` is real. The next absent row of
section 18 in map order is Cost semantics and amortisation; its
statements are under the next heading.

## Recurrences (b2)

Continues "Recurrences". Ready: (b) is present.

**Statements.** Lehman, Leighton and Meyer (2018), 22.3.2, p. 1006.

- F1. If `r` is a repeated root of the characteristic equation with
  multiplicity `k`, then `rⁿ, n rⁿ, …, n^{k−1} rⁿ` are all solutions to the
  recurrence `f(n) = a_1 f(n − 1) + ⋯ + a_d f(n − d)`.

The book gives no proof. Departures: Quince's form
`f(n + d) = Σ_{i<d} c_i f(n + i)` over a commutative ring, so `c_i` is the
book's `a_{d−i}`; "multiplicity `k`" is stated as divisibility,
`charpoly = G · (x − r)^k`.

**Route.**

1. A polynomial acts on sequences by shifts: `(F · f)(n) = Σ_i F_i f(n + i)`.
   Define it on coefficient lists (`lapply`), show it respects `peq`, and
   pass to `poly` with `Quotient_rec` (L1-L2).
2. It is additive, `const a` multiplies, `var` shifts (L3-L5), and it is
   multiplicative, `(F G) · f = F · (G · f)` (L6), by induction on `F`'s
   list with `a :: F = const a + var · F`.
3. `(x − r) · f = f(n + 1) − r f(n)` (L7) and linearity in `f` (L8).
4. L9: `f` solves the recurrence iff `charpoly · f = 0`, from
   `linrec_charpoly = x^d − Σ c_i x^i`.
5. L10: `(x − r) · (nʲ rⁿ) = Σ_{l<j} C(j, l) r n^l rⁿ`, by
   `binomial_theorem` at `a = n`, `b = 1`.
6. L11: `(G (x − r)^k) · (nʲ rⁿ) = 0` for `j < k`, by induction on `k`
   with L6, L8 and L10. L12 from L9 and L11.

**Lemmas in build order.** In a section with
`` `{Funext} {A : Type} `{IsCommutativeRing A} `` and
`Local Instance shift_issemiring : IsSemiRing A := issemiring_isring.`

L1-L2. The action on lists and on polynomials, with a test.

```coq
  Fixpoint lapply (p : list A) (f : nat -> A) (n : nat) : A
    := match p with
       | nil => 0
       | a :: p => a * f n + lapply p f (S n)
       end.

  Lemma lapply_peq (f : nat -> A) (n : nat) (p q : list A) (h : peq p q)
    : lapply p f n = lapply q f n.

  Definition papply (F : poly (R := A)) (f : nat -> A) (n : nat) : A
    := Quotient_rec peq A (fun p => lapply p f n) (lapply_peq f n) F.

  Example papply_class (p : list A) (f : nat -> A) (n : nat)
    : papply (pclass p) f n = lapply p f n := idpath.
```

L3-L8.

```coq
  Lemma papply_plus (F G : poly (R := A)) (f : nat -> A) (n : nat)
    : papply (F + G) f n = papply F f n + papply G f n.
  Lemma papply_mult (F G : poly (R := A)) (f : nat -> A) (n : nat)
    : papply (F * G) f n = papply F (papply G f) n.
  Lemma papply_const (a : A) (f : nat -> A) (n : nat) : papply (const a) f n = a * f n.
  Lemma papply_var (f : nat -> A) (n : nat) : papply var f n = f (S n).
  Lemma papply_linear_factor (r : A) (f : nat -> A) (n : nat)
    : papply (linear_factor r) f n = f (S n) - r * f n.
  Lemma papply_combination (F : poly (R := A)) (s t : A) (f g : nat -> A) (n : nat)
    : papply F (fun k => s * f k + t * g k) n = s * papply F f n + t * papply F g n.
```

L9. Solutions are the kernel of the characteristic polynomial.

```coq
  Theorem linrec_papply_iff (d : nat) (c : nat -> A) (f : nat -> A)
    : IsLinRecSolution d c f <-> forall n, papply (linrec_charpoly d c) f n = 0.
```

L10. `(n + 1)ʲ r^{n+1} − r nʲ rⁿ = Σ_{l<j} C(j, l) r n^l rⁿ`.

```coq
  Lemma linear_factor_pow_mono (r : A) (j n : nat)
    : papply (linear_factor r) (fun k => npow (of_nat k) j * npow r k) n
      = sum_range (fun l => of_nat (nat_choose j l) * r * (npow (of_nat n) l * npow r n)) j.
```

L11, L12 (F1).

```coq
  Theorem papply_pow_mono_zero (r : A) (k : nat) (G : poly (R := A)) (j : nat) (hj : (j < k)%nat)
    : forall n, papply (G * npow (linear_factor r) k) (fun m => npow (of_nat m) j * npow r m) n = 0.

  Theorem linrec_root_multiplicity (d : nat) (c : nat -> A) (r : A) (k : nat)
    (G : poly (R := A)) (hG : linrec_charpoly d c = G * npow (linear_factor r) k)
    (j : nat) (hj : (j < k)%nat)
    : IsLinRecSolution d c (fun n => npow (of_nat n) j * npow r n).
```

Tests over `Int`: `f(n + 2) = −4 f(n) + 4 f(n + 1)`, characteristic
polynomial `(x − 2)²`, and `n 2ⁿ` checked at `n = 1`:

```coq
Definition dr_coeff (i : nat) : Int := match i with O => - 4 | _ => 4 end.

Example dr_charpoly_root : eval (linrec_charpoly 2 dr_coeff) 2 = 0 := idpath.

Example dr_double_root_at_one
  : (of_nat 3 * npow (2 : Int) 3)
    = sum_range (fun i => dr_coeff i * (of_nat (1 + i) * npow 2 (1 + i)%nat)) 2
  := idpath.
```

**Already in Quince.** `Complexity/LinearRecurrence` (`IsLinRecSolution`,
`linrec_charpoly`, `eval_linrec_charpoly`, `linrec_combination`,
`linrec_pow_iff`, `linrec_sum_roots`), `Algebra/PolyRoots`
(`linear_factor`, `factor_theorem`), `Polynomial` (`poly`, `pclass`,
`var`, `const`), `PolyCongruence` (`peq`), `PolyEval` (`eval`),
`Combinatorics/Binomial` (`binomial_theorem`, `binom_term`),
`BinomialCoefficient` (`nat_choose`), `Hierarchy/OrderedRing`
(`of_nat`). Missing: the shift action L1-L8.

**Obstacles.** `linear_factor` needs `Funext`; keep it in the section.
`binomial_theorem` is stated over a semiring; `LinearRecurrence` uses the
local instance `issemiring_isring`, as above. `Quotient_rec` needs the
`peq` respect proof (L1); `srapply Quotient_ind_hprop` on a polynomial
leaves an `IsHProp` side goal (`pitfalls.md`, Instance search: missing or
wrong instances). See the preamble on `Check` and memory.

**Split.**

1. (x1) L1-L9: the shift action; about two files.
2. (x2) L10-L12: F1; locator 22.3.2, p. 1006.

**Faults in the source.** None found; the statement is given without proof.

**Checked against.** Lehman, Leighton and Meyer, *Mathematics for Computer
Science* (2018), p. 1006 (rendered pages). The Quince declarations named
were found by `git grep` at `5b0ed38c`; the statements typecheck at
`f34319d0`, with their proofs `Admitted` unless a proof is shown, in a
scratch file outside the repository.

## Cost semantics and amortisation

**Statements.**

- Danielsson, "Lightweight semiformal time complexity analysis for
  purely functional data structures" (POPL 2008, author's version),
  section 3, p. 2: a tick `✓ : Thunk n a → Thunk (1 + n) a`,
  `return : a → Thunk 0 a`, and
  `(>>=) : Thunk m a → (a → Thunk n b) → Thunk (m + n) b`; append
  `(++) : Seq a m → Seq a n → Thunk (1 + 2 * m) (Seq a (m + n))`, with
  one tick per clause. Section 9.3, p. 8: the invariant
  `credit Σ₂ + n ≤ credit Σ₁ + time τ` for a run of `n` steps from heap
  `Σ₁` to `Σ₂`, so the annotated time bounds the actual steps plus the
  increase in credit: an amortised bound.
- Niu, Sterling, Grodin and Harper, "A cost-aware logical framework"
  (arXiv 2107.04663v2), section 1, p. 3: a cost monad is the writer
  monad `C × −` for a monoid `(C, 0, +)`, and
  `step^c (step^d e) ≡ step^(c+d) e`. Section 5.1.2, p. 22: the
  counting model takes computation types to algebras for `C × −`.
- Tarjan (1985) was not read (closed). The potential method was read in
  Erickson, *Algorithms*, lecture 9 "Amortized Analysis" (Fall 2013),
  section 9.2.4, p. 4: with `aᵢ = cᵢ + Φᵢ - Φᵢ₋₁`,
  `Σ aᵢ = Σ cᵢ + Φₙ - Φ₀`, so a potential with `Φᵢ ≥ Φ₀` gives
  `Σ cᵢ ≤ Σ aᵢ`; the binary counter, with `Φ` the number of 1 bits,
  has amortised cost 2 per increment (section 9.1 and p. 4).

**Route.**

1. Define the writer monad over any monoid `(M, op, e)`: return pairs
   with `e`, bind combines the two costs by `op`. The three monad laws
   are the monoid laws. Package it as a `Monad hset_precategory` under
   `Funext` and take its `kleisli`: that is the Kleisli category the
   row asks for, through section 7's files.
2. Costs are the writer at `(nat, +, 0)`. Write `cret`, `cbind` and
   `tick` directly on `nat * A`, and check by an `Example` that `cbind`
   is the writer's bind (it is, by `idpath`).
3. Danielsson's graded rules become bounds on the first component:
   `cret` costs 0, `tick` adds 1, `cbind` adds the bounds.
   Danielsson's append, with a tick per clause, costs exactly
   `1 + 2 · length xs` and returns `xs ++ ys`.
4. The potential method in Danielsson's subtraction-free form: for
   each step `i`, actual cost plus potential after is at most the
   amortised cost plus potential before. Running `n` steps telescopes
   to `cost + Φ(final) ≤ Σ aᵢ + Φ(start)`; drop `Φ(final) ≥ 0` for the
   amortised bound. Over `nat`, `Φ ≥ 0` is free and no subtraction
   appears.
5. The binary counter as the test: `incr` on a little-endian `list
   Bool`, `Φ = ones`; each step satisfies the step condition with
   amortised cost 2, so `n` increments from `nil` cost at most `2n`.

**Lemmas in build order.**

```coq
(* Complexity/Cost *)
Section Writer.
  Context `{Funext} {M : Type} (op : M -> M -> M) (e : M) `{!IsMonoid op e}.

  Definition writer_ret {A : Type} (a : A) : M * A := (e, a).
  Definition writer_bind {A B : Type} (m : M * A) (f : A -> M * B) : M * B
    := (op (fst m) (fst (f (snd m))), snd (f (snd m))).
  Lemma writer_ret_bind {A B : Type} (a : A) (f : A -> M * B) : writer_bind (writer_ret a) f = f a.
  Lemma writer_bind_ret {A : Type} (m : M * A) : writer_bind m writer_ret = m.
  Lemma writer_bind_assoc {A B C : Type} (m : M * A) (f : A -> M * B) (g : B -> M * C)
    : writer_bind (writer_bind m f) g = writer_bind m (fun a => writer_bind (f a) g).
  Definition writer_monad : Monad hset_precategory.
  Definition writer_kleisli : PreCategory := kleisli writer_monad.
End Writer.

Definition Cost (A : Type) : Type := nat * A.
Definition cost {A : Type} (m : Cost A) : nat := fst m.
Definition cret {A : Type} (a : A) : Cost A := (0%nat, a).
Definition cbind {A B : Type} (m : Cost A) (f : A -> Cost B) : Cost B
  := ((fst m + fst (f (snd m)))%nat, snd (f (snd m))).
Definition tick {A : Type} (m : Cost A) : Cost A := (S (fst m), snd m).
Example cbind_writer {A B : Type} (m : Cost A) (f : A -> Cost B)
  : cbind m f = writer_bind (M := nat) plus m f := idpath.
Lemma cost_cbind {A B : Type} (m : Cost A) (f : A -> Cost B)
  : cost (cbind m f) = (cost m + cost (f (snd m)))%nat.

Definition IsCostBounded {A : Type} (m : Cost A) (k : nat) : Type := (cost m <= k)%nat.
Lemma bounded_cret {A : Type} (a : A) : IsCostBounded (cret a) 0%nat.
Lemma bounded_tick {A : Type} (m : Cost A) (k : nat) : IsCostBounded m k -> IsCostBounded (tick m) (S k).
Lemma bounded_cbind {A B : Type} (m : Cost A) (f : A -> Cost B) (k1 k2 : nat)
  : IsCostBounded m k1 -> (forall a, IsCostBounded (f a) k2) -> IsCostBounded (cbind m f) (k1 + k2)%nat.

Fixpoint append_c {A : Type} (xs ys : list A) : Cost (list A) :=
  match xs with
  | nil => tick (cret ys)
  | x :: xs' => tick (cbind (append_c xs' ys) (fun r => tick (cret (x :: r))))
  end.
Lemma cost_append_c {A : Type} (xs ys : list A) : cost (append_c xs ys) = S (2 * length xs)%nat.
Lemma append_c_value {A : Type} (xs ys : list A) : snd (append_c xs ys) = app xs ys.

(* Complexity/Amortised *)
Section Potential.
  Context {St : Type} (step : nat -> St -> Cost St) (phi : St -> nat) (amort : nat -> nat)
    (h : forall i s, (cost (step i s) + phi (snd (step i s)) <= amort i + phi s)%nat).

  Fixpoint run (n : nat) (s : St) : Cost St :=
    match n with
    | O => cret s
    | S k => cbind (run k s) (step k)
    end.
  Theorem potential_run (n : nat) (s : St)
    : (cost (run n s) + phi (snd (run n s)) <= sum_range amort n + phi s)%nat.
  Corollary amortised_bound (n : nat) (s : St)
    : (cost (run n s) <= sum_range amort n + phi s)%nat.
End Potential.

Fixpoint incr (bs : list Bool) : Cost (list Bool) :=
  match bs with
  | nil => tick (cret (true :: nil))
  | false :: bs' => tick (cret (true :: bs'))
  | true :: bs' => tick (cbind (incr bs') (fun r => cret (false :: r)))
  end.
Fixpoint ones (bs : list Bool) : nat :=
  match bs with nil => 0%nat | true :: bs' => S (ones bs') | false :: bs' => ones bs' end.
Lemma incr_potential (bs : list Bool)
  : (cost (incr bs) + ones (snd (incr bs)) <= 2 + ones bs)%nat.
Theorem counter_cost (n : nat) : (cost (run (fun _ => incr) n nil) <= 2 * n)%nat.
```

**Already in Quince.**

- `Categories/Monad` (`Monad`, `bind`, `unit_bind`, `bind_unit`,
  `bind_bind`), `Categories/Kleisli` (`kleisli`, `kleisli_adjunction`),
  `Categories/Category.hset_precategory` (under `Funext`).
  `Categories/FunctorAlgebra.maybe_functor` is the model for a functor
  on `hset_precategory` built from a type former.
- `Hierarchy/Monoid.IsMonoid`; `Numbers/Nat` gives
  `iscommutativemonoid_plus_nat`, the `(nat, +, 0)` instance.
- `Hierarchy/RangeSum.sum_range` for `Σ aᵢ`.
- No writer monad, cost type or potential exists (searched for
  `writer`, `cost`, `potential`, `tick`).

**Obstacles.**

- Danielsson's `Thunk n a` carries its cost in the type, as a phantom
  index; the row asks for the writer monad, which carries the cost as
  data. The bounds of step 3 recover Danielsson's typing rules as
  lemmas. A graded monad, if wanted later, is a separate node.
- `writer_monad`'s functor sends an `HSet` `X` to `Build_HSet (M * X)`,
  which needs `IsHSet M`; `IsMonoid` provides it through `sg_set`.
- `S` names the successor: a section variable `S` for the state type
  shadows it and breaks `run`'s match (met in the scratch file); call
  it `St`.
- The list notation `::` needs `Local Open Scope list_scope`.
- Lazy evaluation and Danielsson's `pay` (section 8) are out of scope:
  the writer model is strict.
- Erickson's notes are CC BY-NC-SA: statements only.

**Split.** (a) `Complexity/Cost`, steps 1–3, one batch. (b)
`Complexity/Amortised`, steps 4–5, one batch.

**Checked against.** Danielsson (2008, author's version), pp. 2 and 8
(text, and the rendered p. 2); Niu et al., arXiv 2107.04663v2, pp. 3
and 22 (text); Erickson, lecture 9 (Fall 2013), pp. 1–4 (text); Tarjan
(1985) not read. The statements typechecked at `05b6a89`.


**Landed** on 2026-10-30 as `Complexity/Cost` and
`Complexity/Amortised`, along the route above. The writer functor's
`Build_Functor` leaves the `IsHSet (M × X)` goal first (`exact _`, as
`maybe_functor`); `rkl` takes only `C`, so a Kleisli `Example` names
`rkl (C := hset_precategory) X`. `cret`, `cbind` and the cost monad's
bind are the writer's by `idpath`. `induction` on a `list` fails when
the goal is a `<=` (it cannot generalise the list; "Cannot remove");
`simple_list_induction` from `Hierarchy/List` works. No `lia` exists
for `nat`: rearrange with `nat_add_assoc`, `nat_add_comm`,
`nat_add_succ_r` and `nat_add_monotone`. The next absent row of
section 18 is Lower bounds by counting.
## Lower bounds by counting

**Statements.** Knuth's volume 3 and CLRS section 8.1 were not read
(closed). The theorem was read in Morin, *Open Data Structures (in
Java)*, edition 0.1G, section 11.1.4, Theorem 11.5, p. 237: for any
deterministic comparison-based sorting algorithm and any `n ≥ 1`, some
input of length `n` makes it perform at least `log(n!) = n log n - O(n)`
comparisons. The proof there: the comparison tree must have at least
`n!` leaves, else two permutations share a leaf and one is sorted
wrongly; a binary tree with `k` leaves has height at least `log k`. The
estimate `log(n!) = n log n - O(n)` is left there as Exercise 11.11.

**Route.**

1. A decision tree is a binary tree with a query at each node and an
   answer at each leaf; evaluation follows the query's Boolean answer
   on the input; the depth on an input counts the queries asked.
2. Counting: if evaluation is injective on a finite input type `X` and
   every depth is at most `k`, then `|X| ≤ 2^k`. By induction on the
   tree: a node splits `X` into the decidable subsets answering `true`
   and `false`, each injected into a subtree of depth bound `k - 1`.
   Or send each input to its path, a list of at most `k` Booleans, and
   apply the kernel's `leq_inj_finite`.
3. Worst case: `X` finite and inhabited, and the depth decidable, so
   some input has maximal depth (finite search). Step 2 then gives
   `|X| ≤ 2^(depth at that input)`.
4. Sorting: inputs are permutations `Fin n <~> Fin n` (the relative
   order of `n` distinct keys), a query `(i, j)` asks whether the key
   at `i` is below the key at `j`, and a leaf names the positions in
   increasing order. Correctness says the leaf reached on `s` is the
   inverse of `s`, so evaluation is injective. With `fcard_aut`,
   `|X| = n!`, so `n! ≤ 2^k`, which is `k ≥ ⌈log₂ n!⌉`.
5. `ln n! = Θ(n ln n)`: `n! ≤ nⁿ` gives the upper bound, and
   `(n - n/2)^(n/2) ≤ n!` gives `ln n! ≥ (n/2) ln (n/2)`, at least
   `(n/4) ln n` for `n ≥ 4`. Both are elementary over `nat`, then `ln`
   by `ln_pow` and `ln_le`. Stirling's bounds in
   `Analysis/StirlingSequence` give the same, but under
   `ExcludedMiddle`; the elementary route needs none.

**Lemmas in build order.**

```coq
(* Complexity/DecisionTree *)
Inductive DTree (Q L : Type) : Type :=
| dleaf : L -> DTree Q L
| dnode : Q -> DTree Q L -> DTree Q L -> DTree Q L.
Arguments dleaf {Q L} _.
Arguments dnode {Q L} _ _ _.

Section Eval.
  Context {Q L X : Type} (ans : Q -> X -> Bool).

  Fixpoint deval (t : DTree Q L) (x : X) : L :=
    match t with
    | dleaf l => l
    | dnode q t1 t2 => if ans q x then deval t1 x else deval t2 x
    end.
  Fixpoint ddepth (t : DTree Q L) (x : X) : nat :=
    match t with
    | dleaf _ => O
    | dnode q t1 t2 => S (if ans q x then ddepth t1 x else ddepth t2 x)
    end.
  Fixpoint dheight (t : DTree Q L) : nat :=
    match t with
    | dleaf _ => O
    | dnode _ t1 t2 => S (nat_max (dheight t1) (dheight t2))
    end.
  Lemma ddepth_le_dheight (t : DTree Q L) (x : X) : (ddepth t x <= dheight t)%nat.
  Theorem dtree_count `{Finite X} (t : DTree Q L)
    (inj : forall x y : X, deval t x = deval t y -> x = y)
    (k : nat) (hk : forall x, (ddepth t x <= k)%nat)
    : (fcard X <= nat_pow 2 k)%nat.
  Corollary dtree_worst `{Finite X} (t : DTree Q L)
    (inj : forall x y : X, deval t x = deval t y -> x = y) (hX : (0 < fcard X)%nat)
    : merely {x : X & (fcard X <= nat_pow 2 (ddepth t x))%nat}.
End Eval.

(* Complexity/SortingBound *)
Section Sorting.
  Context `{Funext} (n : nat).

  Definition cmp (q : Fin n * Fin n) (s : Fin n <~> Fin n) : Bool
    := if dec (fin_to_nat (s (fst q)) < fin_to_nat (s (snd q)))%nat then true else false.
  Definition IsSortingTree (t : DTree (Fin n * Fin n) (Fin n -> Fin n)) : Type
    := forall (s : Fin n <~> Fin n) (k : Fin n), s (deval cmp t s k) = k.
  Lemma sorting_tree_inj (t : DTree (Fin n * Fin n) (Fin n -> Fin n)) (ht : IsSortingTree t)
    : forall s s' : Fin n <~> Fin n, deval cmp t s = deval cmp t s' -> s = s'.
  Theorem sorting_lower_bound (t : DTree (Fin n * Fin n) (Fin n -> Fin n)) (ht : IsSortingTree t)
    (k : nat) (hk : forall s, (ddepth cmp t s <= k)%nat)
    : (factorial n <= nat_pow 2 k)%nat.
  Corollary sorting_worst_case (t : DTree (Fin n * Fin n) (Fin n -> Fin n)) (ht : IsSortingTree t)
    : merely {s : Fin n <~> Fin n & (factorial n <= nat_pow 2 (ddepth cmp t s))%nat}.
End Sorting.

Lemma factorial_le_pow (n : nat) : (factorial n <= nat_pow n n)%nat.
Lemma pow_half_le_factorial (n : nat) : (nat_pow (n - n / 2) (n / 2) <= factorial n)%nat.
Theorem ln_fact_theta : big_theta (fun n => ln (Rfact n)) (fun n => INR n * ln (INR n)).
```

**Already in Quince.**

- `Combinatorics/FiniteTypes`: `fcard_aut` (`fcard (X <~> X) =
  factorial (fcard X)`, under `Funext`), `leq_inj_finite` (an
  embedding between finite types bounds the cardinality: the
  pigeonhole principle), `fcard_sum`, `finite_decidable_hprop`,
  `fin_to_nat`; `Spaces.Nat.Factorial` (`factorial`,
  `nat_factorial_succ`); `Spaces.Nat.Division` for `n / 2`.
- `Combinatorics/Counting` (`fcard_fin`, `fcard_subset_fin`),
  `Combinatorics/FinSearch` and `BoundedSearch` for the maximal depth,
  `Combinatorics/FinInjective` (`isequiv_fin_injective`).
- `Analysis/TaylorPoly.Rfact` (`INR (factorial k)`), `Analysis/Ln`
  (`ln_pow`, `ln_le`, `ln_mult`); `Analysis/StirlingSequence`
  (`stirling_log_lower`, `stirling_log_decreasing`) for the other route.
- `Algebra/PairSums` has `nat_ltb` and `fin_ltb`, but `Algebra/` is
  not the place to import them from for a comparison; `dec` on the
  kernel's `lt` does the job.
- No decision tree exists (searched for `DTree`, `decision`).

**Obstacles.**

- Section 4's list permutations (`Combinatorics/Permutation`) are not
  what is counted here: the inputs are the kernel's equivalences
  `Fin n <~> Fin n`, whose number is `fcard_aut`. The row's "section
  4's finite types and permutations" points at the right row, but read
  it as `Combinatorics/FiniteTypes`, not the list files.
- `Finite (Fin n <~> Fin n)` is the kernel's `finite_aut`, which
  needs `Funext`.
- The model counts comparisons only and assumes distinct keys, as the
  source does; randomised algorithms (Morin p. 238) are out of scope.
- `n / 2` is the kernel's floor division at `nat`; `2` in
  `nat_pow 2 k` is a `nat` numeral, so keep these statements in
  `%nat`.

**Split.** (a) `Complexity/DecisionTree`, steps 1–3, one batch. (b)
`Complexity/SortingBound`, steps 4–5, one batch.

**(a) landed** on 2026-10-30 as `Complexity/DecisionTree`, by the path
route of step 2: `dpath t k x : Fin k -> Bool` (the newest coordinate
`inr tt` holds the root's answer), `dpath_deval`, then
`isembedding_isinj_hset` (from `Universes.HSet`), `leq_inj_finite`,
`fcard_arrow`, `fcard_bool` (`Combinatorics/FiniteSumTypes`) and
`fcard_fin` (`Combinatorics/Counting`); `dtree_count` takes `Funext`.
The lemmas named above are in `Combinatorics/FiniteClosure`
(`fcard_aut`, `finite_aut`, `fcard_arrow`) and
`Combinatorics/FiniteInjSurj` (`leq_inj_finite`), not
`FiniteTypes`. The worst case uses `finite_argmax_nat`, since
2026-10-31 an instance of `Combinatorics/FinArgmax.argmax_merely_by`
(as `FiniteArgmax`'s real-valued one is), and takes `merely X`
in place of `0 < fcard X`: for (b), `tr equiv_idmap` inhabits
`Fin n <~> Fin n`.

**(b) landed** on 2026-10-30 as `Complexity/SortingBound` and
`Complexity/LogFactorial`. Step 5 went another way: in place of
`(n - n/2)^(n/2) ≤ n!` with real halves, `nⁿ ≤ (n!)⁴` over `nat`
(`pow_le_factorial_pow4`), through `NatDouble`'s `nat_parity` (`n = h + h` or
`h + h + 1`, no division), `pow_succ_le_factorial` (`(a+1)^m a! ≤
(a+m)!`), `nat_pow_mul_l` and `nat_pow_add_r`; then `ln_pow` on both
sides gives `n ln n ≤ 4 ln n!`, and `ln_fact_theta` takes `N = 1`.
`nat_cring` lives in `NumberTheory/`, which `Complexity/` may not
import; the nat steps use `nat_add_l_monotone`, `leq_mul_r`,
`nat_mul_monotone` instead. `(A = B) + (C = D)` under `nat_scope`
parses `+` as `nat_add`: write `sum`/`prod`. A Boolean sorting
example on `Fin 2` cases each `s i` by a two-way lemma and rewrites
(no `destruct ... eqn:`).

**Checked against.** Morin, *Open Data Structures (in Java)*, edition
0.1G, pp. 235–237 (text, and the rendered p. 237); Knuth, volume 3, and
CLRS section 8.1 not read. The statements typechecked at `05b6a89`.

## Lower bounds by counting (b2)

Continues "Lower bounds by counting". Ready: (b) is present.

**Statements.** Morin, *Open Data Structures* (Java), edition 0.1G;
`log` is base 2 (1.3.1, p. 10).

- F1 (Theorem 11.6, p. 238). For any integer `n ≥ 1` and any comparison
  sorting algorithm, deterministic or randomized, the expected number of
  comparisons on a random permutation of `{1, …, n}` is at least
  `log(n!)` (the theorem adds `= n log n − O(n)`, which is row (c)).
- F2 (Exercise 11.13, p. 245). A random leaf of a binary tree with `k`
  leaves has expected height at least `log k` (p. 238 says "depth").
- Exercise 11.12 (p. 245) is (a)'s `dtree_count`, as the row says.

The proof of F1 (pp. 237-238) assumes cleaned-up trees with exactly `n!`
leaves and reduces a randomized algorithm to deterministic ones by fixing
its random reals. Departures: F1 is stated for the inputs, so no cleaning
is needed; a randomized algorithm is a finite mixture of sorting trees,
since `Complexity/` may not import `Probability/`.

**Route.**

1. L1-L2: leaf depths of a tree, and Kraft's equality
   `Σ_leaves 2^{−depth} = 1` by induction (`fold_list_app`).
2. L3: equal-weight Jensen for `ln`, from `ln_le_sub1` at `y_x / ȳ`.
3. L4 (F2): L3 at `y = 2^{−depth}` over `Fin k`, `k` the number of
   leaves (move the list sums to `fsum` over `Fin k`), with L2.
4. L5: `Σ_x 2^{−depth(x)} ≤ 1` for an injective evaluation on a finite
   `X`; induction on the tree, splitting `X` by the first answer
   (`fsum_equiv`, `fsum_sum`); at a leaf, injectivity leaves at most one
   input.
5. L6: L3 and L5. L7 (F1, one tree): `X = (Fin n ≃ Fin n)`,
   `fcard = n!` (`fcard_aut`), injectivity from `sorting_tree_inj`.
6. L8 (F1, randomized): average L7 over the weights.

**Lemmas in build order.**

L1. Leaf depths, left to right, with a test.

```coq
Fixpoint dleaf_depths {Q L : Type} (t : DTree Q L) : list nat
  := match t with
     | dleaf _ => cons O nil
     | dnode _ t1 t2 => app (list_map S (dleaf_depths t1)) (list_map S (dleaf_depths t2))
     end.

Example dleaf_depths_three
  : dleaf_depths (dnode tt (dleaf 0%nat) (dnode tt (dleaf 1%nat) (dleaf 2%nat)))
    = cons 1%nat (cons 2%nat (cons 2%nat nil))
  := idpath.

Example dleaf_kraft_three
  : list_map (fun d => pow (/ 2) d) (dleaf_depths (dnode tt (dleaf 0%nat) (dnode tt (dleaf 1%nat) (dleaf 2%nat))))
    = cons (pow (/ 2) 1) (cons (pow (/ 2) 2) (cons (pow (/ 2) 2) nil))
  := idpath.
```

L2. `Σ_leaves 2^{−depth} = 1`.

```coq
Lemma dleaf_kraft {Q L : Type} (t : DTree Q L)
  : list_sum (A := R) (list_map (fun d => pow (/ 2) d) (dleaf_depths t)) = 1.
```

L3. `(1/|X|) Σ ln y ≤ ln((1/|X|) Σ y)`.

```coq
Lemma ln_mean_le `{Funext} {X : Type} `{Finite X} (y : X -> R) (hy : forall x, 0 < y x)
  (hX : (0 < fcard X)%nat)
  : fsum (fun x => ln (y x)) / INR (fcard X) ≤ ln (fsum y / INR (fcard X)).
```

L4 (F2). The mean leaf depth is at least `log₂ k`.

```coq
Theorem dleaf_mean_depth {Q L : Type} (t : DTree Q L)
  : ln (INR (length (dleaf_depths t)))
    ≤ ln 2 * (list_sum (A := R) (list_map INR (dleaf_depths t)) / INR (length (dleaf_depths t))).
```

L5. Kraft's inequality on inputs.

```coq
Lemma dtree_kraft `{Funext} {Q L X : Type} `{Finite X} (ans : Q -> X -> Bool) (t : DTree Q L)
  (inj : forall x y : X, deval ans t x = deval ans t y -> x = y)
  : fsum (fun x => pow (/ 2) (ddepth ans t x)) ≤ 1.
```

L6. The mean depth over inputs is at least `log₂ |X|`.

```coq
Theorem dtree_mean_depth `{Funext} {Q L X : Type} `{Finite X} (ans : Q -> X -> Bool) (t : DTree Q L)
  (inj : forall x y : X, deval ans t x = deval ans t y -> x = y) (hX : (0 < fcard X)%nat)
  : ln (INR (fcard X)) ≤ ln 2 * (fsum (fun x => INR (ddepth ans t x)) / INR (fcard X)).
```

L7 (F1, one tree).

```coq
Theorem sorting_mean_bound `{Funext} (n : nat) (t : DTree (Fin n * Fin n) (Fin n -> Fin n))
  (ht : IsSortingTree n t)
  : ln (Rfact n) ≤ ln 2 * (fsum (fun s : Fin n <~> Fin n => INR (ddepth (cmp n) t s)) / Rfact n).
```

L8 (F1, a finite mixture of trees).

```coq
Corollary sorting_mean_bound_mixture `{Funext} (n : nat) {B : Type} `{Finite B}
  (w : B -> R) (hw : forall b, 0 ≤ w b) (sw : fsum w = 1)
  (t : B -> DTree (Fin n * Fin n) (Fin n -> Fin n)) (ht : forall b, IsSortingTree n (t b))
  : ln (Rfact n)
    ≤ ln 2 * fsum (fun b => w b * (fsum (fun s : Fin n <~> Fin n => INR (ddepth (cmp n) (t b) s)) / Rfact n)).
```

**Already in Quince.** `Complexity/DecisionTree` (`DTree`, `deval`,
`ddepth`, `dtree_count`, `dtree_worst`), `SortingBound` (`cmp`,
`IsSortingTree`, `sorting_tree_inj`, `sorting_lower_bound`,
`sorting_worst_case`), `LogFactorial` (`ln_fact_theta`),
`Combinatorics/FiniteSum` (`fsum`), `FiniteSumRing` (`fsum_const`,
`fsum_le`), `FiniteSumTypes` (`fsum_equiv`, `fsum_sum`), `FiniteClosure`
(`fcard_aut`), `ListSum` (`list_sum`, `fold_list_app`), `Hierarchy/List`
(`list_map`, `app`, `length`), `Analysis/TaylorPoly` (`Rfact`),
`Analysis/Ln` (`ln_le_sub1`, `ln_mult`, `ln_pow`, `ln_le`). Missing:
L1-L8.

**Obstacles.** `IsSortingTree` and `cmp` take `n` explicitly outside their
section. L5's induction needs `X` split by a Boolean, finite on each
side; decidable equality on `Bool` suffices, no excluded middle.

**Split.**

1. (x1) L1-L4 (F2 is L4); locator Exercise 11.13, p. 245.
2. (x2) L5-L8 (F1); locator Theorem 11.6, p. 238. Needs (x1).

**Faults in the source.** Checked on the rendered pp. 238 and 245.
Exercise 11.13 (p. 245) asks for the expected "height" of a leaf; the
discussion that cites it (p. 238) says "depth", which is meant. The
remark on cleaned-up trees (pp. 237-238) is an assumption, not a fault.

**Checked against.** Morin, *Open Data Structures* (Java), edition 0.1G, p.
10 (page text), pp. 237–238, 245 (rendered pages). The Quince declarations
named were found by `git grep` at `5b0ed38c`; the statements typecheck at
`f34319d0`, with their proofs `Admitted` unless a proof is shown, in a
scratch file outside the repository.

## A reasonable machine model and complexity classes

**Statements.**

- Forster, Kunze and Roth, "The weak call-by-value λ-calculus is
  reasonable for both time and space" (arXiv 1902.07515v1; POPL 2020).
  Definition 1, p. 2: for a closed `s` reducing
  `s = s₀ ≻ s₁ ≻ ⋯ ≻ s_k = λx.u`, time is `k` and space is
  `max_i ‖sᵢ‖`. Definitions 3–4, p. 6: de Bruijn terms, capturing
  substitution, and the deterministic weak call-by-value step
  `(λs)(λt) ≻ s[0 := λt]`, `s ≻ s'` gives `st ≻ s't`, and `t ≻ t'`
  gives `(λs)t ≻ (λs)t'`; the only closed irreducible terms are
  abstractions. Size, section 2.1: `‖n‖ = 1 + n`, `‖λs‖ = 1 + ‖s‖`,
  `‖st‖ = 1 + ‖s‖ + ‖t‖`. Theorem 2, p. 3: for `T, S ∈ Ω(n)`,
  L and Turing machines simulate each other on Boolean functions of
  strings with polynomial overhead in time and constant-factor
  overhead in space.
- Gäher and Kunze, "Mechanising complexity theory: the Cook-Levin
  theorem in Coq" (ITP 2021), section 3, pp. 5–6: Definition 1
  (polynomial and polynomially bounded functions), Definition 2
  (polynomial-time computable: L-computable in time `t ‖⌜x⌝‖` with
  `t` polynomially bounded, and the result size polynomially bounded),
  Definition 3 (P), Definition 4 (NP by verifiers), Definition 5
  (polynomial-time many-one reductions), Definition 6 (NP-hard,
  NP-complete), Lemma 7 (NP closed under reduction, hardness
  transfers, `⪯p` a preorder); Theorem 20, p. 14 (Cook–Levin: SAT is
  NP-complete).
- Balbach, AFP `Cook_Levin`, section 3.1, pp. 366–367: `DTIME`, `P`,
  `NP` by a verifier with certificates of length exactly `p(|x|)`,
  `≤p`, `NP-hard`, `NP-complete`, over strings of bits and Turing
  machines; section 8.4, p. 872, `NP-complete-SAT`.

**Route.**

1. Terms are section 17's well-scoped syntax at `lam_sig`; closed
   terms are `Tm lam_sig 0`, and `inst` is Forster's `s[0 := u]`, so
   no capturing substitution is defined. Define the step as an
   inductive relation on closed terms (the three rules).
2. Determinism, by induction on the first step; closed normal forms
   are exactly the abstractions (`IsNormalForm` from section 17).
3. Time is a path of length `k` (`gpaths_of_length`) to an
   abstraction; determinism makes `(t, k)` unique. Space is the
   maximum size along that path; define size with the unary index of
   `debruijn_index`.
4. Scott encodings of `Bool` and `list Bool`; computability of
   `f : list Bool -> Y` in time `T` (a term `s_f` with `s_f ⌜x⌝`
   reaching `⌜f x⌝` within `T (length x)` steps).
5. P, NP by verifiers, reductions and NP-hardness as in Gäher and
   Kunze, over bit strings as in Balbach, with input size the length.
   Then Lemma 7's closure facts and `P ⊆ NP`. The proofs compose
   L-terms: running `s_g` and then `s_f` takes the two times plus a
   constant, the second measured at the size of `g`'s result. So a
   reduction must bound its result size, as Gäher and Kunze's
   Definition 2 does: in L a few steps can build an exponentially large
   term (their remark after Definition 2).
6. Far target: Cook–Levin. Gäher and Kunze's chain (their Figure 1)
   goes from a generic problem through a heap machine, multi-tape and
   one-tape Turing machines and covering cards to SAT. That needs a
   Turing machine model, so it is not a step of this node; split it
   off.

**Lemmas in build order.**

```coq
(* Complexity/WeakCbv; Ter is Tm lam_sig *)
Inductive lstep : Ter 0 -> Ter 0 -> Type :=
| lstep_beta (s : Ter 1) (t : Ter 1) : lstep (lam_app (lam_abs s) (lam_abs t)) (inst s (lam_abs t))
| lstep_appl (s s' t : Ter 0) : lstep s s' -> lstep (lam_app s t) (lam_app s' t)
| lstep_appr (s : Ter 1) (t t' : Ter 0) : lstep t t' -> lstep (lam_app (lam_abs s) t) (lam_app (lam_abs s) t').

Definition IsAbs (t : Ter 0) : Type := {u : Ter 1 & t = lam_abs u}.
Lemma lstep_functional (s t t' : Ter 0) : lstep s t -> lstep s t' -> t = t'.
Lemma lstep_normal_abs (t : Ter 0) : IsNormalForm lstep t <-> IsAbs t.
Definition time_bs (s t : Ter 0) (k : nat) : Type := gpaths_of_length lstep s t k * IsAbs t.
Lemma time_bs_unique (s t t' : Ter 0) (k k' : nat)
  : time_bs s t k -> time_bs s t' k' -> (t = t') * (k = k').
Fixpoint tsize {n : nat} (t : Ter n) : nat.            (* to be written *)

(* Complexity/ComplexityClasses; poly_bounded from Complexity/GrowthScale *)
Definition enc_bool (b : Bool) : Ter 0.                 (* to be written *)
Definition enc_list (x : list Bool) : Ter 0.            (* to be written *)
Definition IsLComputableIn {X Y : Type} (encX : X -> Ter 0) (encY : Y -> Ter 0)
  (size : X -> nat) (f : X -> Y) (T : nat -> nat) : Type
  := {sf : Ter 0 & forall x, {k : nat & time_bs (lam_app sf (encX x)) (encY (f x)) k
                                        * (k <= T (size x))%nat}}.
Definition InP (p : list Bool -> Type) : Type
  := {f : list Bool -> Bool & {T : nat -> nat &
       IsLComputableIn enc_list enc_bool (@length Bool) f T * poly_bounded T
       * forall x, p x <-> f x = true}}.
Definition pair_code (x y : list Bool) : list Bool.     (* to be written *)
Definition InNP (p : list Bool -> Type) : Type
  := {R : list Bool -> list Bool -> Type & {b : nat -> nat &
       InP (fun z => {x : list Bool & {y : list Bool & (z = pair_code x y) * R x y}})
       * (forall x y, R x y -> p x)
       * (forall x, p x -> {y : list Bool & (length y <= b (length x))%nat * R x y})
       * poly_bounded b}}.
Definition PolyReduces (p q : list Bool -> Type) : Type
  := {g : list Bool -> list Bool & {T : nat -> nat & {r : nat -> nat &
       IsLComputableIn enc_list enc_list (@length Bool) g T * poly_bounded T
       * poly_bounded r * (forall x, (length (g x) <= r (length x))%nat)
       * forall x, p x <-> q (g x)}}}.
Lemma polyreduces_refl (p : list Bool -> Type) : PolyReduces p p.
Lemma polyreduces_trans (p q r : list Bool -> Type)
  : PolyReduces p q -> PolyReduces q r -> PolyReduces p r.
Lemma inP_inNP (p : list Bool -> Type) : InP p -> InNP p.
Lemma inNP_polyreduces (p q : list Bool -> Type) : InNP q -> PolyReduces p q -> InNP p.
Definition NPHard (p : list Bool -> Type) : Type
  := forall q : list Bool -> Type, InNP q -> PolyReduces q p.
Lemma nphard_polyreduces (p q : list Bool -> Type) : NPHard p -> PolyReduces p q -> NPHard q.
```

**Already in Quince.**

- `TypeTheory/Binding` (`Tm`, `lam_sig`, `lam_app`, `lam_abs`,
  `debruijn_index`, `rename`) and `TypeTheory/Substitution` (`subst`,
  `inst`, `subst_inst`): the terms and Forster's substitution.
- `TypeTheory/Rewriting` (`reduces`, `IsConfluent`) and
  `TypeTheory/NormalForm` (`IsNormalForm`, `NormalFormOf`);
  `Combinatorics/GraphPaths.gpaths_of_length` is `s ≻ᵏ t`.
- `poly_bounded` and `poly_bounded_compose` from this section's first
  row.
- No machine model, encoding or complexity class exists (searched for
  `lstep`, `InP`, `InNP`, `Turing`).

**Obstacles.**

- Gäher and Kunze's Definition 4, item 3, reads `‖⌜y⌝‖ ≤ f ‖⌜y⌝‖` (seen
  on the rendered p. 5); the bound is meant on the input, `f ‖⌜x⌝‖`, as
  `InNP` states it.
- Their Definition 2 measures input size by the size of the Scott
  encoding; with bit strings, `length` and that size differ by a
  constant factor, so `poly_bounded` is unaffected. State it once as a
  lemma when it is first needed.
- Their footnote 2 calls a single step nondeterministic; Forster et
  al.'s Definition 4 is deterministic. `lstep` is the deterministic
  one, so `time_bs_unique` holds.
- `IsLComputableIn` demands a term for every function, and writing
  L-terms for a verifier by hand is impractical. Forster and Kunze
  extract terms with a certified compiler; Quince has none. Until it
  does, prove the closure lemmas from composition of terms and bound
  only small concrete programs. That limits what the node can show.
- Theorem 2 (invariance with Turing machines) needs a Turing machine
  model; choose L as the row allows, and leave the invariance theorem
  unproved and unstated.
- `*` between types needs `Local Open Scope type_scope` after
  `hierarchy_scope`, as in the scratch file.
- `Tm`'s constructors take a function argument, so `Example`s
  comparing terms must read them back into a first-order type
  (`proofs.md`, numerals and `o`; `Binding.lam_tree` does it).

**Split.** (a) `Complexity/WeakCbv`, steps 1–3, one batch. (b)
encodings and computability, step 4, one batch. (c)
`Complexity/ComplexityClasses`, step 5, one batch. (d) Cook–Levin, a far
target needing a Turing machine node and a term compiler, several
batches; add a row for it when (c) lands.

**(a) landed** on 2026-10-30 as `Complexity/WeakCbv` (the step) and
`WeakCbvMeasures` (time and space), with
`gpaths_of_length_concat` added to `Combinatorics/GraphPaths`; the map
also has rows (b), (c) and (d) now. `lstep_functional` needs no
Funext: `lam_app_inj` and `lam_abs_inj` are `ap` of read-back
functions (`app_left`, `app_right`, `abs_body`), and induction on the
first step runs over an equation of sources (`lstep_functional_at`).
Progress, and so `lstep_normal_abs`, takes `Funext`: an operation's
arguments are a function, equal to the one `lam_app` builds only
pointwise (`top_true_eta`, `top_false_eta`); the induction over `Tm`
uses a motive that asks nothing of terms in scope `S n`. Size is
`ltsize (lam_tree t)`; `path_space` is the maximum along a path, and
`space_bs_unique` follows from `time_bs_unique` and
`path_space_unique`. For (b): `lsteps_appl`, `lsteps_appr` and
`lsteps_app_beta` compose step sequences, with lengths `k + (l + 1)`.
Under `nat_scope`, `A + B` and `A * B` between types need `%type`.

**(b) landed** on 2026-10-30 as `Complexity/ScottEncoding` (the
encodings at every scope, `enc_bool_at` and `enc_list_at`; their
trees, decoding and injectivity; the size bounds
`length x <= tsize (enc_list x) <= 9 * length x + 4`; under Funext,
`subst_lam_app` (since moved to `TypeTheory/Substitution`),
`subst_enc_list_at` and `subst_wk0`) and
`Complexity/LComputable` (`IsLComputableIn` with the program an
abstraction `λ s`, so composition is a run inside an argument and needs
no decomposition of a run; `lcomputable_id`, `lcomputable_mono`,
`lcomputable_compose`, `lcomputable_compose_bounded`, and the worked
programs `lcomputable_negb` and `lcomputable_is_nil`). A concrete run
is a nested `(_; (step, ...))` ending in `idpath`: substitution into
an abstraction computes, into an application it does not (the
arguments are a function), so each step whose target needs it is
`lstep_to` along `inst_app2` or `subst_lam_app`, with the target given
as `t' :=` so unification does not face an evar. For (c): `InP` and
the reductions take `enc_list`, `enc_bool` and `length`;
`lcomputable_compose_bounded` should give `polyreduces_trans` once `T_f` is
monotone and the result size bounded, which Definition 2's last clause
gives.

**(c) split, its (a) landed** on 2026-10-30 as
`Complexity/ComplexityClasses`, with section 3 of `Complexity/PolyBound`
(`poly_bound c d n = c (n + 1)^d`, monotone; `poly_bounded_of_le`,
`poly_bounded_le_poly_bound`, `poly_bounded_le`, `poly_bounded_id`,
`poly_bounded_add`). The map row is now "Complexity classes (a)" and
"(b)". The classes are propositions (`merely`), so a monotone bound can
be chosen inside a proof; `IsPolyTime` is Gäher and Kunze's Definition
2 and `polytime_compose` raises `f`'s bounds to `poly_bound`s before
`lcomputable_compose_bounded`. NP's verifier decides on Scott pairs
`enc_pair (x, y) = λc. c ⌜x⌝ ⌜y⌝` measured by `pair_size`, so no bit
string pairing is needed; `lcomputable_fst` (four steps) gives
`inP_inNP`. For (b): `inNP_polyreduces` needs a program for
`(x, y) ↦ (g x, y)` given `g`'s program `λ s_g`, e.g.
`λz. z (λab. (λu. λc. c u b) ((λ s_g) a))` with `s_g` weakened by
`wk0`, run inside an argument by `lsteps_appr`; then compose with the
verifier by `polytime_compose`. The certificate bound becomes
`b_q ∘ r_g` after raising `b_q` to a `poly_bound`.
`nphard_polyreduces` is `polyreduces_trans`. `strip_truncations` also
opens every `poly_bounded` hypothesis in context; give it back as `tr`.

**(c)'s (b) landed** on 2026-10-30 as `Complexity/NPHardness`:
`lam_map_fst` is `λz. z (λab. (λu. λc. c u b) ((λ s_g) a))`, and
`lcomputable_map_fst` runs it in `5 + T` steps for a monotone `T`;
`polytime_map_fst`, `inNP_polyreduces` (Lemma 7.1), `NPHard`,
`NPComplete`, `nphard_polyreduces` (Lemma 7.2),
`npcomplete_polyreduces` and `nphard_inP`. Substitution under two
binders computes (`subst_abs2` is `idpath`), and a weakened closed term
is fixed by every substitution (`subst_wk0_any`). In a run, give
`lstep_beta_abs` its body explicitly when the redex is an `inst` that
has not been unfolded, or unification fails on a scope. The next
section 18 row is Cook-Levin, which needs a Turing machine model and a
compiler to L-terms that no row defines.

**Checked against.** Forster, Kunze and Roth, arXiv 1902.07515v1,
pp. 2–3 and 6 (LaTeX source and text, and the rendered p. 2); Gäher
and Kunze (ITP 2021), pp. 5–6 and 14 (text, and the rendered p. 5);
Balbach, AFP `Cook_Levin`, sections 2.1.4, 3.1 and 8.4 (text). The
statements typechecked at `05b6a89`.

## A reasonable machine model (a2)

Continues "A reasonable machine model and complexity classes". Ready: (a)
is present.

**Statements.** Forster, Kunze and Roth, arXiv 1902.07515v1, p. 3.

- F1. `n̄ = λfx. f(f(⋯(f x)⋯))` (`n` times), `true = λxy.x`,
  `s_E = λx. true true (x 2̄ (λx.x))`.
- F2. `s_E n̄ ≻⁴ (λy.true) (2̄(2̄ ⋯ (2̄ (λx.x))))` (`n` copies), then `O(n)`
  steps to `(λy.true) t_n`, then one step to `true`, with
  `‖t_n‖ ∈ Ω(2ⁿ)`.
- F3. `‖s_E n̄‖_T ∈ Θ(n)` and `‖s_E n̄‖_S ≥ ‖(λy.true) t_n‖ ∈ Ω(2ⁿ)`.

Sharper than the source, with Quince's measures: the time is exactly
`n + 5`; `t_n` is `v_n`, where `v_0 = λx.x` and `v_{k+1} = λx. v_k (v_k x)`,
and `‖v_n‖ = 6 · 2ⁿ − 4`.

**Route.** Quince's `lstep` runs the function first and contracts only
when the argument is an abstraction.

1. L1-L3: `church`, `size_explode`, `church_tower`, `double_value`, with
   tests through `lam_tree`.
2. L4: `lam_tree (wk0 t) = lam_tree t`, by induction on `t`.
3. L5: `‖v_n‖ + 4 = 6 · 2ⁿ` from `‖v_{k+1}‖ = 2 ‖v_k‖ + 4` and L4.
4. L6: `2̄ v_k ≻ v_{k+1}`, one `lstep_beta`; the contractum is
   `λx. v_k↑ (v_k↑ x)`, equal to `double_value (S k)` up to the renaming
   facts `subst_wk0_any` and `subst_wk0`.
5. L7: the four steps: `lstep_beta`; `lstep_appl` (`true true`);
   `lstep_appr`, `lstep_appl` (`n̄ 2̄`); `lstep_appr` (the abstraction
   applied to `λx.x`).
6. L8: `church_tower n` reaches `v_n` in `n` steps, by `lstep_appr` under
   `2̄` and L6.
7. L9 (time), L10 (space): concatenate with `gpaths_of_length_concat`,
   then one final `lstep_beta`; for space, `(λy.true) v_n` lies on the
   path, so `path_space ≥ ‖v_n‖`; the path is unique (`space_bs_unique`).

**Lemmas in build order.**

L1-L3 (definitions), with tests.

```coq
Fixpoint church_body (n : nat) : Ter 2
  := match n with
     | O => tvar var0
     | S k => lam_app (tvar var1) (church_body k)
     end.

Definition church (n : nat) : Ter 0 := lam_abs (lam_abs (church_body n)).

Example lam_tree_church_two
  : lam_tree (church 2) = lt_abs (lt_abs (lt_app (lt_var 1) (lt_app (lt_var 1) (lt_var 0))))
  := idpath.

Definition size_explode : Ter 0
  := lam_abs (lam_app (lam_app (wk0 (enc_bool true)) (wk0 (enc_bool true)))
                      (lam_app (lam_app (tvar var0) (wk0 (church 2))) (wk0 lam_id))).

Example lam_tree_size_explode
  : lam_tree size_explode
    = lt_abs (lt_app (lt_app (lt_abs (lt_abs (lt_var 1))) (lt_abs (lt_abs (lt_var 1))))
                     (lt_app (lt_app (lt_var 0) (lam_tree (church 2))) (lt_abs (lt_var 0))))
  := idpath.

Fixpoint church_tower (n : nat) : Ter 0
  := match n with
     | O => lam_id
     | S k => lam_app (church 2) (church_tower k)
     end.

Fixpoint double_value (n : nat) : Ter 0
  := match n with
     | O => lam_id
     | S k => lam_abs (lam_app (wk0 (double_value k)) (lam_app (wk0 (double_value k)) (tvar var0)))
     end.

Example tsize_double_value_two : tsize (double_value 2) = 20 := idpath.
Example tsize_double_value_three : tsize (double_value 3) = 44 := idpath.
```

L4. Weakening keeps the de Bruijn tree.

```coq
Lemma lam_tree_wk0 {n : nat} (t : Ter 0) : lam_tree (wk0 (n := n) t) = lam_tree t.

Example lam_tree_wk0_church_two : lam_tree (wk0 (n := 3) (church 2)) = lam_tree (church 2) := idpath.
```

L5. `‖v_n‖ = 6 · 2ⁿ − 4`.

```coq
Lemma tsize_double_value (n : nat) : tsize (double_value n) + 4 = 6 * nat_pow 2 n.
```

L6. `2̄ v_k ≻ v_{k+1}`.

```coq
Lemma lstep_church_two (k : nat)
  : lstep (lam_app (church 2) (double_value k)) (double_value (S k)).
```

L7. The first four steps.

```coq
Lemma size_explode_prefix (n : nat)
  : gpaths_of_length lstep (lam_app size_explode (church n))
      (lam_app (lam_abs (wk0 (enc_bool true))) (church_tower n)) 4.
```

L8. The tower takes `n` steps.

```coq
Lemma church_tower_steps (n : nat) : gpaths_of_length lstep (church_tower n) (double_value n) n.
```

L9, L10 (F3).

```coq
Theorem size_explode_time (n : nat)
  : time_bs (lam_app size_explode (church n)) (enc_bool true) (n + 5).

Theorem size_explode_space (n m : nat)
  (h : space_bs (lam_app size_explode (church n)) m (enc_bool true))
  : tsize (double_value n) <= m.
```

**Already in Quince.** `Complexity/WeakCbv` (`lstep`, its constructors
`lstep_beta`, `lstep_appl`, `lstep_appr`, `lam_id`, `IsAbs`),
`WeakCbvMeasures` (`time_bs`, `time_bs_unique`, `ltsize`, `tsize`,
`path_space`, `space_bs`, `space_bs_unique`), `ScottEncoding`
(`enc_bool`, `wk0`, `subst_wk0`), `NPHardness` (`subst_wk0_any`),
`TypeTheory/Binding` (`lam_app`, `lam_abs`, `var0`, `var1`, `lam_tree`,
`rename`), `Substitution` (`inst`, `lift_sub`), `Combinatorics/GraphPaths`
(`gpaths_of_length`, `gpaths_of_length_concat`). Missing: L1-L10.

**Obstacles.** L6 and L7 state their targets with `wk0`; `inst` produces
renamings that equal `wk0` only up to a path. Either prove the paths
(`subst_wk0_any` and a rename-composition lemma, under `Funext`) and
transport, or state the targets as the `inst` terms. No classical step.

**Split.**

1. (x1) L1-L5: terms and sizes.
2. (x2) L6-L10: the reduction, time and space; locator p. 3. Needs (x1).

**Faults in the source.** Checked on the rendered p. 3 and by the
reduction above. The text says that the application `n̄ 2̄` reduces to a
normal form `t_n` of size `Ω(2ⁿ)`. In the weak calculus `n̄ 2̄` reduces in one
step to the abstraction `λx. 2̄(2̄ ⋯ (2̄ x))`, of size `O(n)`, which is
already normal. The exponential term is the value of the tower
`2̄(2̄ ⋯ (2̄ (λx.x)))`, as the displayed reduction on the same page has it.
Read `t_n` as that value (`v_n` here).

**Checked against.** Forster, Kunze and Roth, arXiv 1902.07515v1, p. 3
(rendered pages). The Quince declarations named were found by `git grep` at
`5b0ed38c`; the statements typecheck at `f34319d0`, with their proofs
`Admitted` unless a proof is shown, in a scratch file outside the
repository.

## A reasonable machine model (b3)

Continues "A reasonable machine model and complexity classes". Blocked on
(b2), which is absent, and on a Turing machine model, which Quince does
not have: `theories/` has no Turing machine definition at `5b0ed38c`
(`git grep -i turing` finds only mentions in comments); the nearest
machine model is the Minsky machines of `Logic/` (section 19). Far
target: statements, prerequisites and a split.

**Statements.** Forster, Kunze and Roth, arXiv 1902.07515v1, Theorem 2,
p. 3. Let `Σ` be a finite alphabet with `{true, false} ⊆ Σ`,
`f : Σ* → {true, false}`, and `T, S ∈ Ω(n)`.

- F1 (Theorem 2, 1). If `f` is L-computable in time `T` and space `S`,
  then a Turing machine computes `f` in time `O(poly(T(n)))` and space
  `O(S(n))`.
- F2 (Theorem 2, 2). If a Turing machine computes `f` in time `T` and
  space `S`, then `f` is L-computable in time `O(poly(T(n)))` and space
  `O(S(n))`.

L-computability in time and space is defined on the same page; it is row
(b2). Not typechecked: neither (b2)'s notion nor a Turing machine exists.
The proofs are in the paper's later sections, not read here.

**Already in Quince.** `Complexity/LComputable` (`IsLComputableIn`,
`lcomputable_compose`), `ScottEncoding` (`enc_list`), `WeakCbvMeasures`
(`time_bs`, `space_bs`). Missing: (b2), a Turing machine model with time
and space, the simulation in both directions.

**Split.**

1. (x1) Row (b2) first.
2. (x2) A Turing machine model with time and space (a new row would be
   needed; not proposed here).
3. (x3) F2: L simulates Turing machines.
4. (x4) F1: Turing machines simulate L within `O(S)` space; the paper's
   main technical part, far target.

**Checked against.** Forster, Kunze and Roth, arXiv 1902.07515v1, p. 3
(rendered pages). The Quince declarations named were found by `git grep` at
`5b0ed38c`; the statements typecheck at `f34319d0`, with their proofs
`Admitted` unless a proof is shown, in a scratch file outside the
repository.
