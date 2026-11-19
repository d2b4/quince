# Hints: 13. Measure theory

Hints for the absent original nodes of section 13 of the [concept
map](../concept-map/13-measure-theory.md); [README.md](README.md) says what
a hint holds. The statements below typecheck, with their proofs `Admitted`
unless a proof is shown, against Quince `f34319d0`.

The rows follow Tao, *An Introduction to Measure Theory* (2011), author's
preliminary version (printed page = PDF page − 16), and Axler, *Measure,
Integration & Real Analysis* (2020) (printed page = PDF page − 15).

## Density in `Lᵖ` (d2)

**Statements.**

- F1. Axler, *Measure, Integration & Real Analysis* (2020), Exercise
  7A.23(b), p. 201: suppose `1 ≤ p < ∞` and `f ∈ Lᵖ(R)`. For `t > 0`
  define `f_t : R → R` by `f_t(x) = f(tx)`. Then
  `lim_(t→1) ‖f − f_t‖ₚ = 0`. *Departures:* the limit is stated as
  ε–δ, with `δ` merely given, as `lp_translate_small` states (d). `t > 0`
  is not a hypothesis. The proof chooses `δ ≤ 1/2`, so every `t` within
  `δ` of 1 is at least `1/2`. The row writes `‖f(t ·) − f‖ₚ`, the same
  number.
- L2 follows Exercise 3A.15(b), p. 86: `∫ f(tx) dλ(x) = (1/|t|) ∫ f dλ`
  for `t ≠ 0`. Quince has this as `integral_dilate`.

**Route.** The route is (d)'s route with dilation in place of
translation.

1. L1: `f(c ·)` is measurable by `measurable_compose` with
   `measurable_scale`. `|f(c ·)|ᵖ` is `|f|ᵖ` dilated, so it is integrable
   by `integrable_dilate`.
2. L2 is `integral_dilate` at `x ↦ |f x|ᵖ`, which is measurable by
   `measurable_power` for `0 < p`. L3 follows from L2 by
   `power_mult_distr`.
3. L4: for `t ≥ 1/2` and `p ≥ 1`, `(1/|t|)^(1/p) ≤ max(1, 1/t) ≤ 2`. Split
   on `1/t ≤ 1` and use `power_le_base` or `power_le_exp`. At `t = 1/2`
   and `p = 1` the bound 2 is attained.
4. L5: `g` is continuous and zero where `M ≤ |x|`, as
   `continuous_dense_lp` returns it. For `|t − 1| < 1/2`, `g − g(t ·)`
   vanishes off `|x| < L`, where `L = 2|M| + 1`. `Heine_cor2` on
   `[−2L, 2L]` gives a modulus. For `|x| ≤ L`,
   `|x − tx| ≤ |t − 1| L`, so `|g x − g(tx)| ≤ η` on `[−L, L]` once
   `|t − 1|` is small. `islp_of_rind_bound` then gives `Lᵖ`
   membership, and the norm is at most `η (2L)^(1/p)`. This is
   `translate_small_continuous` with dilation.
5. F1: `continuous_dense_lp` at `ε/4` gives `g`, and L5 at `ε/4` gives
   `δ₁`. Put `δ = min(1/2, δ₁)`. By `minkowski_minus` twice,
   `‖f − f_t‖ ≤ ‖f − g‖ + ‖g − g_t‖ + ‖g_t − f_t‖`. By L3 and L4,
   `‖g_t − f_t‖ = |t|^(−1/p) ‖g − f‖ ≤ 2 ‖f − g‖`. The total is below
   `ε/4 + ε/4 + ε/2 = ε`.

Tested by hand: for `f = χ_[0, 1]` and `c = 2`,
`∫ |f(2x)|ᵖ dx = λ([0, 1/2]) = 1/2 = (1/2) ∫ |f|ᵖ`, as L2 says. For the
same `f`, `t = 1 + h` with `h > 0`, and `p = 1`,
`f − f_t = χ_(1/t, 1]`, so `‖f − f_t‖₁ = 1 − 1/t → 0`, as F1 says. L4 at
`t = 1/2`, `p = 1` is `2 ≤ 2`.

**Lemmas in build order.** Imports and context, modelled on
`Measure/IntegralDilate` and `TranslateContinuous`:

```coq
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs Dist MinMax.
From Quince.Analysis Require Import Continuity RealPower.
From Quince.Measure Require Import ExtendedReal SigmaAlgebra MeasurableMap Borel MeasurableReal Measure
  LebesgueBorel Integrable LpIntegrable Minkowski IntegralDilate.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section Dilate.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.
```

L1. `f(c ·) ∈ Lᵖ` for `c ≠ 0`.

```coq
Lemma islp_dilate (p c : R) (hc : c <> 0) (f : R -> R) `{!IsLp lebesgue p f}
  : IsLp lebesgue p (fun x => f (c * x)).
Admitted.
```

L2. `∫ |f(cx)|ᵖ dx = |c|⁻¹ ∫ |f|ᵖ`.

```coq
Lemma lp_integral_dilate (p : R) (hp : 0 < p) (c : R) (hc : c <> 0) (f : R -> R)
  `{!IsMeasurableMap f}
  : lp_integral lebesgue p (fun x => f (c * x)) = / Rabs c * lp_integral lebesgue p f.
Admitted.
```

L3. `‖f(c ·)‖ₚ = |c|^(−1/p) ‖f‖ₚ`.

```coq
Lemma lp_norm_dilate (p : R) (hp : 0 < p) (c : R) (hc : c <> 0) (f : R -> R)
  `{!IsMeasurableMap f}
  : lp_norm lebesgue p (fun x => f (c * x)) = power (/ Rabs c) (/ p) * lp_norm lebesgue p f.
Admitted.
```

L4. `|t|^(−1/p) ≤ 2` for `t ≥ 1/2` and `p ≥ 1`.

```coq
Lemma dilate_factor_le (p t : R) (hp : 1 ≤ p) (ht : / 2 ≤ t)
  : power (/ Rabs t) (/ p) ≤ 2.
Admitted.
```

L5. `‖g − g(t ·)‖ₚ < ε` for `t` near 1, for a continuous `g` zero off a
bounded set.

```coq
Lemma dilate_small_continuous (p : R) (hp : 0 < p) (g : R -> R) `{!IsMeasurableMap g}
  (cg : forall x, continuity_pt g x) (M : R) (hM : forall x, M ≤ Rabs x -> g x = 0)
  (eps : R) (he : 0 < eps)
  : merely {d : R & prod (0 < d) (forall t, Rabs (t - 1) < d
      -> prod (IsLp lebesgue p (fun x => g x - g (t * x)))
           (lp_norm lebesgue p (fun x => g x - g (t * x)) < eps))}.
Admitted.
```

F1. Exercise 7A.23(b).

```coq
Theorem lp_dilate_small (p : R) (hp : 1 ≤ p) (f : R -> R) `{!IsLp lebesgue p f}
  (eps : R) (he : 0 < eps)
  : merely {d : R & prod (0 < d) (forall t, Rabs (t - 1) < d
      -> lp_norm lebesgue p (fun x => f x - f (t * x)) < eps)}.
Admitted.
```

**Already in Quince.**

- `Measure/IntegralDilate`: `integral_dilate`
  (`integral lebesgue (fun x => g (c * x)) = / Rabs c * integral lebesgue g`),
  `integrable_dilate`, `lintegral_undilate`, `measurable_scale`. Its
  section assumes `Univalence`, `ExcludedMiddle` and `HasTrChoice 0 nat`.
- `Measure/LpIntegrable`: `IsLp`, `lp_integral`, `lp_norm`
  (`power (lp_integral p f) (/ p)`), `islp_minus` (`1 ≤ p`),
  `measurable_power`, `lp_norm_scal`. `Measure/Minkowski`: `minkowski`,
  `minkowski_minus`.
- `Measure/ContinuousDense`: `continuous_dense_lp` (any `0 < p`). It
  returns a continuous `g`, an `M` with `g x = 0` when `M ≤ |x|`, `IsLp` of
  `f − g`, and `‖f − g‖ₚ < ε`.
- `Measure/LpIndicatorBound`: `islp_of_rind_bound`.
  `Analysis/UniformContinuity`: `Heine_cor2`. `Analysis/RealPower`:
  `power_le_base`, `power_le_exp`, `power_mult_distr`, `power_one`.
- Models: `Measure/LpTranslate` (`islp_translate`, `lp_norm_translate`)
  for L1–L3, and `Measure/TranslateContinuous`
  (`translate_small_continuous`, `lp_translate_small`,
  `lp_translate_uniform`) for L5 and F1.

Quince lacks `Lᵖ` statements for dilation. The row's "over (d)" is right,
since (d)'s files are the model and supply nothing L1–F1 calls directly.

**Obstacles.** The hint assumes `ExcludedMiddle` and `HasTrChoice 0 nat`,
as `continuous_dense_lp` and the Lebesgue integral do, and `Univalence`,
as `IntegralDilate`'s section does. Minkowski needs `1 ≤ p`, so F1 keeps
Axler's `1 ≤ p`. Pitfalls:

- "Universes: measures and σ-algebras", entry "Measurable maps on `R`".
  `f ∘ (c ·)` can land a universe up. Build its measurability where it
  is used, from the instance `measurable_scale`, as `IntegralDilate`
  does.
- "Notations". In a scratch file, `{d : R & (0 < d) * …}%type` read
  `t * x` as a product of types. Write `prod (…) (…)`, as L5 and F1 do.

**Split.**

- (x1) `Lᵖ` dilation: L1–L4; Exercise 3A.15(b), p. 86, for L2.
- (x2) Continuity: L5, F1; Exercise 7A.23(b), p. 201. Needs (x1).

**Faults in the source.** None found. The hypotheses (`1 ≤ p < ∞`,
`t > 0`) were read on the rendered page.

**Checked against.** Axler, *Measure, Integration & Real Analysis* (2020),
pp. 86, 201 (rendered pages). The Quince declarations named were found by
`git grep` at `5b0ed38c`; the statements typecheck at `f34319d0`, with their
proofs `Admitted` unless a proof is shown, in a scratch file outside the
repository.

## The Carathéodory extension theorem (b2)

**Statements.** Tao (2011, preliminary version), Exercise 1.7.8,
p. 188, read on the rendered page. Tao takes for `A` the subsets of
`R` that are finite unions of half-open intervals `[a, b)`, and
`μ₀ : A → [0, +∞]` with `μ₀(E) = +∞` for non-empty `E` and `μ₀(∅) = 0`.

- F1. (i) `μ₀` is a pre-measure (Definition 1.7.7, p. 185).
- F2. (ii) `⟨A⟩`, the σ-algebra `A` generates, is the Borel σ-algebra
  `B[R]` (Definition 1.4.16, p. 87: generated by the open sets).
- F3. (iii) The Hahn–Kolmogorov extension `μ : B[R] → [0, +∞]` of `μ₀`
  (Theorem 1.7.8, p. 185; the extension is the outer measure of covers
  in its proof, pp. 186–187) gives every non-empty Borel set measure
  `+∞`.
- F4. (iv) Counting measure `#`, or more generally `c #` for
  `c ∈ (0, +∞]`, is another extension of `μ₀` on `B[R]`.

The exercise shows that row (b)'s σ-finiteness (Exercise 1.7.7,
p. 187) cannot be dropped. Here the only member of `A` of finite
`μ₀`-measure is `∅`, so no cover of `R` by such members exists.

This hint departs from the source in three places, on purpose:

- `A` allows the ends `a = −∞` and `b = +∞`. As written, `A` is not a
  Boolean algebra (see Faults), and a pre-measure needs one.
- F4 uses `∞ ⬝ λ` (`E ↦ ∞ ⬝ λ(E)`) in place of `c #`. Quince has no
  counting measure on `R`, and `∞ ⬝ λ` needs only Lebesgue measure. It
  agrees with `μ₀` on `A` because every non-empty member has positive
  length. It gives `{0}` measure `0`, by Tao's convention
  `+∞ · 0 = 0` (p. xi), where `μ` gives `+∞`. It is not one of Tao's
  `c #`.
- F1 and F3 hold for every family `A`, so they are stated for any
  `A`; nothing in them uses intervals.

**Route.**

1. Define `μ₀ = infty_inhabited`: `∞` on an inhabited subset, `0`
   otherwise, by `LEM` on `merely {x & E x}` (L1). It is a pre-measure
   on any family (L2, F1): if the union of a disjoint sequence is
   inhabited, some term is, and a partial sum is already `∞`; if not,
   every term is empty.
2. F3 for every inhabited subset `E` (L3): a cover `F` of `E` has a
   member holding a point of `E`, whose `μ₀` is `∞`, so every sum of a
   cover is `∞` and `hk_outer A μ₀ E = ∞`. The proof compiled.
3. The algebra (L4, L5). `ext_ico a b` is `[a, b)` with
   `a, b : R + Unit`, where `inr tt` means `−∞` below and `+∞` above.
   These intervals form a semialgebra (`IsSetSemialgebra`). The meet
   of `ext_ico a b` and `ext_ico a' b'` is `ext_ico (max a a') (min b
   b')`. The complement of `ext_ico a b` is the disjoint union of
   `ext_ico (−∞) a` and `ext_ico (max a b) (+∞)`; the `max` keeps the
   two pieces disjoint when `b < a`. `half_open_algebra` is
   SemialgebraAlgebra's `finite_disjoint_unions` of them, an algebra by
   `issetalgebra_finite_disjoint_unions`, which also asks `⊥` to be a
   member (`ext_ico 0 0`).
4. F2, one inclusion (L6). Each `ext_ico a b` is Borel: a half-line,
   or LebesgueIntervals' `ico`. So every member of the algebra is Borel,
   and `generated_least` carries the generated σ-algebra into
   `measurable_R`.
5. F2, the other inclusion (L7). An open `U` is the union of RealGrid's
   `grid_piece U i` (`open_sup_grid_piece`), each an open interval or
   empty, and `(c, d)` is the union of the `ext_ico (c + 1/(k+1)) d`.
   So open sets lie in the generated σ-algebra, and `generated_least`
   over `is_open` gives the rest (`measurable_R` is `borel R`).
6. `∞ ⬝ μ` is a measure for any measure `μ` (L8): over a disjoint
   sequence, multiply the partial sums by `∞` and use SigmaFinite's
   `sup_seq_mult_r`, which holds for every `c`, `∞` included.
7. `∞ ⬝ λ` extends `μ₀` (L9, F4). For `U` in the algebra, decide
   whether `U` is inhabited. If `x ∈ U`, then `x` lies in a piece
   `ext_ico a b`, which holds `[x, x + δ)` with `δ = 1` when `b = +∞`
   and `δ = b − x` otherwise. So `λ(U) ≥ δ > 0` (`emeasure_mono`,
   `lebesgue_ico`), and `∞ ⬝ λ(U) = ∞` by `mult_infty_nonzero` (stated
   as `a * infty = infty`, so commute first). If `U`
   is empty, it is `⊥` and `λ(⊥) = 0`.
8. They differ at `{0}` (L10, compiled): `λ({0}) = 0` by
   `lebesgue_point`, and `∞ ⬝ 0 = 0` by `ennreal_mult_zero_r`, while
   L3 gives `hk_outer` the value `∞` there.
9. The row (L11). `hk_outer` is a measure on the generated σ-algebra
   (`ismeasure_hk_generated`). `∞ ⬝ λ` is a measure on the Borel sets
   (L8), so on the generated σ-algebra by `ismeasure_sub` and L6. Both
   agree with `μ₀` on the algebra (`hk_outer_algebra`, L9), and they
   differ at `point 0` (L3, L10).

**Lemmas in build order.**

L1, L2. The function `E ↦ ∞` if `E` is inhabited, else `0`; a
pre-measure on any family `A`.

```coq
Definition infty_inhabited `{ExcludedMiddle} {X : Type} (E : X -> HProp) : ennreal
  := match LEM (merely {x : X & E x}) _ with inl _ => infty | inr _ => 0 end.
Lemma infty_inhabited_in `{ExcludedMiddle} {X : Type} (E : X -> HProp) (x : X) (e : E x)
  : infty_inhabited E = infty.
Global Instance ispremeasure_infty_inhabited `{ExcludedMiddle} {X : Type}
  (A : (X -> HProp) -> Type) : IsPreMeasure A infty_inhabited.
```

L3 (F3). `hk_outer A μ₀ E = ∞` for every inhabited `E`. The proof
compiled.

```coq
Theorem hk_outer_infty_inhabited `{Univalence} `{ExcludedMiddle} {X : Type}
  (A : (X -> HProp) -> Type) (E : X -> HProp) (x : X) (e : E x)
  : hk_outer A infty_inhabited E = infty.
```

L4, L5. The intervals `[a, b)` with ends in `R ∪ {±∞}`, a semialgebra;
the algebra of their finite disjoint unions.

```coq
Definition ray_lo (a : R + Unit) : R -> HProp
  := match a with inl a => fun x => Build_HProp (a ≤ x) | inr _ => fun _ => Build_HProp Unit end.
Definition ray_hi (b : R + Unit) : R -> HProp
  := match b with inl b => fun x => Build_HProp (x < b) | inr _ => fun _ => Build_HProp Unit end.
Definition ext_ico (a b : R + Unit) : R -> HProp := ray_lo a ⊓ ray_hi b.
Definition is_ext_ico (U : R -> HProp) : Type
  := merely {ab : (R + Unit) * (R + Unit) & U = ext_ico (fst ab) (snd ab)}.
Global Instance issetsemialgebra_ext_ico `{Univalence} `{ExcludedMiddle}
  : IsSetSemialgebra is_ext_ico.
Lemma is_ext_ico_bot `{Univalence} : is_ext_ico ⊥.
Definition half_open_algebra : (R -> HProp) -> Type := finite_disjoint_unions is_ext_ico.
Global Instance issetalgebra_half_open `{Univalence} `{ExcludedMiddle}
  : IsSetAlgebra half_open_algebra
  := issetalgebra_finite_disjoint_unions is_ext_ico is_ext_ico_bot.
```

L6, L7 (F2). Members of the algebra are Borel; the generated
σ-algebra is the Borel σ-algebra, as two inclusions.

```coq
Lemma half_open_borel `{Univalence} `{ExcludedMiddle} (U : R -> HProp) (h : half_open_algebra U)
  : measurable_R U.
Theorem generated_half_open_borel `{Univalence} `{ExcludedMiddle} (U : R -> HProp)
  (g : measurable_generated half_open_algebra U)
  : measurable_R U.
Theorem borel_generated_half_open `{Univalence} `{ExcludedMiddle} (U : R -> HProp)
  (b : measurable_R U)
  : measurable_generated half_open_algebra U.
```

L8. `E ↦ ∞ ⬝ μ(E)` is a measure.

```coq
Definition infty_mult {X : Type} (mu : (X -> HProp) -> ennreal) (E : X -> HProp) : ennreal
  := infty * mu E.
Lemma ismeasure_infty_mult `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}
  (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu}
  : IsMeasure (infty_mult mu).
```

L9 (F4), L10. `∞ ⬝ λ = μ₀` on the algebra; `∞ ⬝ λ({0}) = 0`. The proof
of L10 compiled.

```coq
Lemma infty_lebesgue_half_open `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}
  (U : R -> HProp) (h : half_open_algebra U)
  : infty_mult lebesgue U = infty_inhabited U.
Lemma infty_lebesgue_point `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}
  : infty_mult lebesgue (point 0) = 0.
Proof. exact (ap (fun w => infty * w) (lebesgue_point 0) @ ennreal_mult_zero_r _). Qed.
```

L11 (the row). Two measures on the generated σ-algebra extend `μ₀` and
differ.

```coq
Theorem hk_extension_not_unique `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}
  : (@IsMeasure R (measurable_generated half_open_algebra) (hk_outer half_open_algebra infty_inhabited)
     * @IsMeasure R (measurable_generated half_open_algebra) (infty_mult lebesgue)
     * (forall U, half_open_algebra U -> hk_outer half_open_algebra infty_inhabited U = infty_inhabited U)
     * (forall U, half_open_algebra U -> infty_mult lebesgue U = infty_inhabited U)
     * (hk_outer half_open_algebra infty_inhabited (point 0) <> infty_mult lebesgue (point 0)))%type.
```

Test, with a real proof in a scratch file: `μ₀` at `{0}` is `∞`.

```coq
Example infty_inhabited_point `{ExcludedMiddle} : infty_inhabited (point 0) = infty
  := infty_inhabited_in (point 0) 0 idpath.
```

**Already in Quince.**

- `Measure/SetAlgebra`: `IsSetAlgebra`, `IsPreMeasure` (`μ₀ ⊥ = 0` and
  countable additivity inside `A`, as Tao's Exercise 1.7.4 (i),
  p. 185, allows).
- `Measure/HahnKolmogorov`: `hk_outer` (the outer measure of covers,
  for any family `A` and `μ₀`), `le_hk_outer`, `hk_outer_algebra`,
  `ismeasure_hk_generated`.
- `Measure/SetSemialgebra`: `IsSetSemialgebra`, `IsFiniteSplit`.
  `Measure/SemialgebraAlgebra`: `finite_disjoint_unions`,
  `issetalgebra_finite_disjoint_unions` (it takes `C ⊥` as an
  argument), `fdu_member`.
- `Measure/SigmaGenerated`: `measurable_generated`, `generated_least`.
  `Measure/Borel`: `measurable_R` (`borel R`). `Measure/RealGrid`:
  `grid_piece`, `open_sup_grid_piece`.
- `Measure/LebesgueBorel`: `lebesgue`, `lebesgue_point`.
  `Measure/LebesgueIntervals`: `ico`, `measurable_ico`, `lebesgue_ico`,
  `point`.
- `Measure/Measure`: `IsMeasure`, `ismeasure_sub`, `emeasure_mono`.
  `Measure/SigmaFinite`: `sup_seq_mult_r`, `mult_infty_nonzero`.
  `Measure/ExtendedArith`: `ennreal_mult_zero_r`. `Measure/MeasureSum`:
  `esum_term_le`.
- `Measure/MeasureScale`'s `ismeasure_scale` scales by a finite
  constant only, so L8 is new.

Quince lacks L1–L11; there is no algebra of intervals on `R` yet. The
row's "over (b)" holds: (b) is `Measure/HahnKolmogorovUnique`.

**Obstacles.**

- `infty_inhabited` decides inhabitedness by `LEM`, and the algebra's
  laws use `ExcludedMiddle`, as SetAlgebra's do. L11 also takes
  `HasTrChoice 0 nat`, through `ismeasure_hk_generated` and Lebesgue
  measure.
- L6 and L7 compare two generated σ-algebras.
  (`pitfalls.md`, Universes: measures and σ-algebras, "Generated
  σ-algebras"): an inclusion proved by `generated_least` into a
  `measurable_generated` target raises the universe; prove it
  directly, `intros M s hG`, if `generated_least` fails.
- In L11, the two measures sit on one σ-algebra instance. If `exact`
  fails with equal printed types, pass the measurability through
  `ismeasure_sub` explicitly.

**Split.**

- (b2x1) L1–L5 and L8, in two new files: `Measure/HalfOpenAlgebra`
  (L4, L5) and `Measure/HahnKolmogorovNotUnique` (L1–L3, L8). Locators:
  Exercise 1.7.8 (i), (iii), p. 188; Definition 1.7.7, p. 185;
  Theorem 1.7.8, p. 185, with its proof, pp. 186–187.
- (b2x2) L6, L7, L9–L11: L6 and L7 in `HalfOpenAlgebra`, the rest in
  `HahnKolmogorovNotUnique`. Locators: Exercise 1.7.8 (ii), (iv),
  p. 188; Definition 1.4.16, p. 87.

**Faults in the source.**

- Exercise 1.7.8, p. 188: as written, `A` is not a Boolean algebra.
  Definition 1.1.1, p. 5, takes the ends of an interval to be real
  numbers `a ≤ b`, so every member of `A` is bounded, but
  `R \ [0, 1)` is not; Definition 1.4.1, p. 80, asks a Boolean algebra
  to hold complements. Definition 1.7.7 defines a pre-measure only on
  a Boolean algebra. Corrected form: allow `a = −∞` and `b = +∞`, or
  take the algebra the intervals `[a, b)` generate. Checked against
  the page text of pp. 5 and 80 and the rendered p. 188.
- Exercise 1.7.8 (iv), p. 188: `c ∈ (0, +∞]` admits `c = +∞`. By the
  convention `+∞ · 0 = 0` (p. xi), `+∞ · #` is `+∞` on non-empty sets
  and `0` on `∅`, which is the extension `μ` of (iii) itself, not
  another one. Corrected form: `c ∈ (0, +∞)`. Checked by hand against
  the rendered p. 188 and the page text of p. xi.

**Checked against.** Tao (2011, preliminary version), p. 188 (rendered
page), pp. 5, 80, 87, 90–91, 185–187 and xi (page text). The scratch
file is `a scratch file`.

**Checked against.** Tao, *An Introduction to Measure Theory* (2011),
author's preliminary version, p. 188 (rendered pages), pp. 5, 80, 87,
185–187 (page text). The Quince declarations named were found by `git grep`
at `5b0ed38c`; the statements typecheck at `f34319d0`, with their proofs
`Admitted` unless a proof is shown, in a scratch file outside the
repository.

## Integration on `R`ⁿ (a1b)

**Statements.** Tao (2011, preliminary version):

- F1. Exercise 1.3.13, p. 66, read on the rendered page: if
  `f : R^d → [0, +∞]` is measurable, then `∫_{R^d} f(x) dx` equals the
  `(d+1)`-dimensional Lebesgue measure of the region
  `{(x, t) ∈ R^d × R : 0 ≤ t ≤ f(x)}`. Tao's hint is Exercise 1.2.22,
  p. 41. "Measurable" is unsigned Lebesgue measurable (Definition
  1.3.8, p. 57).

The Quince form departs from Tao's on purpose. `f` is Borel on
`Fin n -> R`, the measure is `lebesgue_vec n.+1` on Borel sets, and
the region is read in `R`ⁿ⁺¹ with `t` as the last coordinate
(`fin_last`, `vec_init`). For a Lebesgue measurable `f`, Quince's
completion (`Measure/Completion`, `LinearLebesgueIntegral`'s
`lintegral_completion`) would carry it over; that is not part of the
row.

**Route.**

1. The section of the region at `x` is `nonneg_upto (f x)`, the set
   `{t | 0 ≤ t ≤ c}` for `c = f(x)` in `[0, ∞]`. Its measure is `c`
   (L2): for `c = fin r` it is `[0, r]` (`lebesgue_closed_interval`,
   with `of_real t ≤ fin r` iff `t ≤ r` for `t ≥ 0`); for `c = ∞` it
   is `[0, ∞)`, whose measure is at least every `N`, the measure of
   `[0, N]`, so `∞` (L1; Archimedes rules out a finite value).
2. Measurability. `nonneg_upto c` is the meet of `{t ≥ 0}` and
   `{of_real t ≤ c}` (`measurable_le_e`, `measurable_of_real`) (L3). The
   region is the meet of `{y | 0 ≤ y_last}` (`measurable_vec_coord`)
   and `{y | of_real (y_last) ≤ f (vec_init y)}` (`measurable_le_fun`,
   with `vec_init` measurable by `measurable_into_vec`) (L4).
3. F1 (L5). `lebesgue_vec n.+1 E` unfolds to `prod_measure (lebesgue_vec
   n) lebesgue (preimage vec_snoc E)`, and `prod_measure` is by
   definition `∫ λ(E_x) dλⁿ(x)`. The section of the preimage at `x` is
   `nonneg_upto (f x)`, so `lintegral_ext` with L2 finishes. This proof
   compiled, given L2. It needs neither Tonelli nor Exercise 1.2.22:
   Quince's `λⁿ⁺¹` is the product measure by construction, so the
   rectangle formula of Exercise 1.2.22 (ii), at `d' = 1`, is built in.

L5 holds for every `f : (Fin n -> R) -> ennreal`, measurable or not, because
`prod_measure` is defined pointwise. It reads as Tao's statement, a
measure of a measurable set, only together with L4, so state both.

**Lemmas in build order.**

The region, and its section at `x`.

```coq
Definition region_under {n : nat} (f : (Fin n -> R) -> ennreal) : (Fin n.+1 -> R) -> HProp
  := fun y => Build_HProp ((0 ≤ y fin_last) * (of_real (y fin_last) ≤ f (vec_init y))).
Definition nonneg_upto (c : ennreal) : R -> HProp
  := fun t => Build_HProp ((0 ≤ t) * (of_real t ≤ c)).
```

L1, L2, L3. `λ([0, ∞)) = ∞`; `λ({t | 0 ≤ t ≤ c}) = c`; that set is
Borel.

```coq
(* in a section with `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} *)
Lemma lebesgue_nonneg_upto_infty : lebesgue (nonneg_upto infty) = infty.
Lemma lebesgue_nonneg_upto (c : ennreal) : lebesgue (nonneg_upto c) = c.
Lemma measurable_nonneg_upto (c : ennreal) : is_measurable (nonneg_upto c).
```

L4, L5. The region is Borel for Borel `f`; `λⁿ⁺¹(region) = ∫ f dλⁿ`.
The proof of L5 compiled, given L2.

```coq
Theorem measurable_region_under (n : nat) (f : (Fin n -> R) -> ennreal) `{!IsMeasurableMap f}
  : is_measurable (region_under f).
Theorem lebesgue_vec_region_under (n : nat) (f : (Fin n -> R) -> ennreal)
  : lebesgue_vec n.+1 (region_under f) = lintegral (lebesgue_vec n) f.
Proof.
  change (lintegral (lebesgue_vec n)
            (fun x => lebesgue (section_l (preimage vec_snoc (region_under f)) x))
          = lintegral (lebesgue_vec n) f).
  apply lintegral_ext. intro x. exact (lebesgue_nonneg_upto (f x)).
Qed.
```

Test, with a real proof in a scratch file: the section at `x` is
`nonneg_upto (f x)` by computation. By hand at `n = 0` and `f` the
constant `c`: `λ¹` of the region is `λ([0, c]) = c`, and `∫ c` against
the unit mass of `R⁰` is `c`.

```coq
Example region_under_snoc {n : nat} (f : (Fin n -> R) -> ennreal) (x : Fin n -> R) (t : R)
  : region_under f (vec_snoc (x, t)) = nonneg_upto (f x) t := idpath.
```

**Already in Quince.**

- `Measure/LebesgueVec`: `lebesgue_vec` (its successor case is
  `epushforward vec_snoc (prod_measure (lebesgue_vec n) lebesgue)`).
  `Measure/ProductMeasure`: `prod_measure`, defined as
  `lintegral mu (fun x => nu (section_l E x))`.
- `Measure/IntegralAdditive`: `lintegral_ext`. `Measure/Integral`:
  `lintegral`.
- `Measure/LebesgueBorel`: `lebesgue`, `lebesgue_closed_interval`.
- `Measure/SimpleRep`: `measurable_le_e`, `measurable_le_fun`.
  `Measure/MeasurableExtended`: `measurable_of_real`,
  `ishprop_ennreal_le`.
- `Measure/VecSigma`: `vec_init`, `measurable_vec_coord`,
  `measurable_into_vec`. `Topology/CompactBox`: `vec_snoc`.
  `Hierarchy/Fin`: `fin_last`.

Quince lacks L1–L5 and has no statement of the region under a graph.
The name `below` is taken twice (`Measure/ExtendedSup`,
`Probability/BelowLevel`), hence `nonneg_upto`.

**Obstacles.** None classical beyond the section's `ExcludedMiddle`
and `HasTrChoice 0 nat`, which `lebesgue` needs. L4 builds
measurability on `Fin n.+1 -> R` from maps on `R`; if the vector
σ-algebra appears at two levels, see (`pitfalls.md`, Universes:
measures and σ-algebras, "Vectors and `lebesgue_vec`").

**Split.** One session, one new file `Measure/RegionUnder` (L1–L5).
Locators: Exercise 1.3.13, p. 66; Definition 1.3.8, p. 57; Exercise
1.2.22 (ii), p. 41, for why no Tonelli step is needed.

**Checked against.** Tao (2011, preliminary version), p. 66 (rendered
page), pp. 41, 57 (page text). The scratch file is `a scratch file`.

**Checked against.** Tao, *An Introduction to Measure Theory* (2011),
author's preliminary version, p. 66 (rendered pages), pp. 41, 57 (page
text). The Quince declarations named were found by `git grep` at `5b0ed38c`;
the statements typecheck at `f34319d0`, with their proofs `Admitted` unless
a proof is shown, in a scratch file outside the repository.

## Integration on `R`ⁿ (a1c)

**Statements.** Tao (2011, preliminary version), Exercise 1.7.21,
p. 199, read on the rendered page. Let `(X, B_X, μ_X)`, `(Y, B_Y, μ_Y)`,
`(Z, B_Z, μ_Z)` be σ-finite, and identify `(X × Y) × Z` with
`X × (Y × Z)`.

- F1. `(B_X × B_Y) × B_Z = B_X × (B_Y × B_Z)`.
- F2. `(μ_X × μ_Y) × μ_Z = μ_X × (μ_Y × μ_Z)`.

The product σ-algebra is defined on p. 194 (generated by the pullbacks
of the factors'), σ-finiteness in Definition 1.7.10, p. 196, and the
product measure in Proposition 1.7.11, p. 197, as the unique measure
with `μ_X(E) μ_Y(F)` on `E × F`.

The Quince forms differ from Tao's in two ways. The identification is
the map `prod_assoc_r : (X * Y) * Z -> X * (Y * Z)`, and F2 compares
measures of `E` and of its preimage. Quince's `prod_measure` is
`E ↦ ∫ ν(E_x) dμ`, which equals Tao's product on measurable sets by
(f2b)'s `prod_measure_unique_sf`. F2 below needs only `ν` and `ρ`
σ-finite, `μ` any measure; that is the form the proof gives, weaker
in its hypotheses than Tao's.

**Route.** All of it compiled, with `Qed`, in `a scratch file`.

1. `prod_assoc_r` is measurable (L1): its first part is
   `fst ∘ fst`, its second the pair of `snd ∘ fst` and `snd`, each
   measurable by `measurable_fst`, `measurable_snd` and
   `measurable_compose`; `measurable_pair` joins them, twice. Likewise
   `prod_assoc_l` (L2).
2. F1 as two lemmas (L3, L4): the preimage of a measurable set under
   `prod_assoc_r` is measurable, and a set whose preimage is
   measurable is, since `prod_assoc_l` undoes `prod_assoc_r` by
   computation (pairs have η). Stated as one `<->`, F1 failed in the
   scratch file with "universe inconsistency: Cannot enforce ... <=
   ..."; the two halves typecheck and compile separately.
3. The map `(x, y) ↦ ρ(E_(x, y))` is measurable on `X × Y` (L5): it is
   `measurable_section_measure_sf ρ` on the preimage of `E`, by L3.
4. F2 (L6). Both sides unfold, by the definition of `prod_measure`,
   to integrals of `(x, y) ↦ ρ(E_(x, y))`: the left against
   `prod_measure μ ν`, the right iterated, first against `ν`. Tonelli
   (`tonelli_l μ ν en`) equates them.

**Lemmas in build order.**

The two bracketings.

```coq
Definition prod_assoc_r {X Y Z : Type} (q : (X * Y) * Z) : X * (Y * Z)
  := (fst (fst q), (snd (fst q), snd q)).
Definition prod_assoc_l {X Y Z : Type} (p : X * (Y * Z)) : (X * Y) * Z
  := ((fst p, fst (snd p)), snd (snd p)).
```

L1–L4 (F1). Both bracketings are measurable; a set is measurable iff
its preimage under `prod_assoc_r` is.

```coq
(* in a section with `{Univalence} `{ExcludedMiddle} {X Y Z : Type} `{IsSigmaAlgebra X}
   `{IsSigmaAlgebra Y} `{IsSigmaAlgebra Z}, measurable_prod and issigmaalgebra_prod
   as local instances *)
Lemma measurable_prod_assoc_r : IsMeasurableMap (@prod_assoc_r X Y Z).
Lemma measurable_prod_assoc_l : IsMeasurableMap (@prod_assoc_l X Y Z).
Lemma measurable_assoc_r_preimage (E : X * (Y * Z) -> HProp) (mE : is_measurable E)
  : is_measurable (preimage prod_assoc_r E).
Lemma measurable_assoc_l_preimage (E : X * (Y * Z) -> HProp)
  (mE : is_measurable (preimage prod_assoc_r E))
  : is_measurable E.
```

L5, L6 (F2). The section measures are measurable;
`(μ × ν) × ρ = μ × (ν × ρ)` along the bracketing.

```coq
(* further: (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu}
   (nu : (Y -> HProp) -> ennreal) `{!IsMeasure nu} (en : Exhaustion nu)
   (rho : (Z -> HProp) -> ennreal) `{!IsMeasure rho} (er : Exhaustion rho) *)
Lemma measurable_section_measure_assoc (E : X * (Y * Z) -> HProp) (mE : is_measurable E)
  : IsMeasurableMap (fun p : X * Y => rho (fun z => E (fst p, (snd p, z)))).
Theorem prod_measure_assoc (E : X * (Y * Z) -> HProp) (mE : is_measurable E)
  : prod_measure (prod_measure mu nu) rho (preimage prod_assoc_r E)
    = prod_measure mu (prod_measure nu rho) E.
Proof.
  pose proof (measurable_section_measure_assoc E mE).
  exact (tonelli_l mu nu en (fun p : X * Y => rho (fun z => E (fst p, (snd p, z)))))^.
Qed.
```

Test, with a real proof in a scratch file: the bracketings undo each
other by computation.

```coq
Example prod_assoc_l_r {X Y Z : Type} (q : (X * Y) * Z)
  : prod_assoc_l (prod_assoc_r q) = q := idpath.
```

**Already in Quince.**

- `Measure/ProductSigma`: `measurable_prod`, `issigmaalgebra_prod`,
  `measurable_fst`, `measurable_snd`, `section_l`.
  `Measure/SequenceSigma`: `measurable_pair`. `Measure/MeasurableMap`:
  `IsMeasurableMap` (its field `measurable_preimage`),
  `measurable_compose`.
- `Measure/ProductMeasure`: `prod_measure`.
  `Measure/ProductSigmaFinite`: `measurable_section_measure_sf`,
  `ismeasure_prod_measure_sf`. `Measure/Tonelli`: `tonelli_l`, which
  takes an exhaustion of the second factor only.
- `Measure/SigmaFinite`: `Exhaustion`.
- `Measure/ProductSigmaUnique`: `prod_measure_unique_sf`, for reading
  `prod_measure` as Tao's product.

Quince lacks L1–L6 and states no associativity of products. HoTT may
have an associativity equivalence for products that could replace the
two maps (from memory, name not checked); a scratch file did not try
it.

**Obstacles.** None classical beyond the section's `ExcludedMiddle`.
The only trap met is the universe inconsistency of an `<->` across the
two product σ-algebras (route step 2; `pitfalls.md`, Universes:
measures and σ-algebras, "Generated σ-algebras": `IsSigmaAlgebra` is
not cumulative).

**Split.** One session, one new file `Measure/ProductAssoc` (L1–L6).
Locators: Exercise 1.7.21, p. 199; p. 194 (product σ-algebra);
Definition 1.7.10, p. 196; Proposition 1.7.11, p. 197.

**Checked against.** Tao (2011, preliminary version), p. 199 (rendered
page), pp. 194, 196, 197 (page text). The scratch file is
`a scratch file`.

**Checked against.** Tao, *An Introduction to Measure Theory* (2011),
author's preliminary version, p. 199 (rendered pages), pp. 194, 196–197
(page text). The Quince declarations named were found by `git grep` at
`5b0ed38c`; the statements typecheck at `f34319d0`, with their proofs
`Admitted` unless a proof is shown, in a scratch file outside the
repository.

## Integration on `R`ⁿ (a2a)

**Statements.** Tao (2011, preliminary version), Exercise 1.7.19 (iv),
p. 195, read on the rendered page:

- F1. The product of the Borel σ-algebras of `R^d` and `R^d'`
  (`d, d' ≥ 1`) is the Borel σ-algebra of `R^d × R^d' ≡ R^(d+d')`.

The Borel σ-algebra is the one the open sets generate (Definition
1.4.16, p. 87). The Quince form reads `R`ⁿ⁺ᵐ as `R`ⁿ × `R`ᵐ through
VecAppend's `vec_append`, built on `equiv_fin_add`
(`Combinatorics/FinArith`), which puts the `m` coordinates of the
second factor first; any fixed coordinate order serves as
Tao's `≡`. `n` and `m` may be `0`.

The row's own text is right: `Measure/VecGrid` and
`Measure/VecOpenSigma` already show that `measurable_vec n`, generated
by cylinders, is the σ-algebra the open sets generate
(`measurable_vec_isopen` one way, `generated_isopenvec` the other).
What remains is the product.

**Route.**

1. `measurable_vec (n + m) ⊆ product` (L1): `measurable_vec_append`
   is this, read at a set. The proof compiled.
2. `product ⊆ measurable_vec (n + m)` (L2): the pair
   `z ↦ (vec_left z, vec_right z)` is measurable by `measurable_pair`,
   and the preimage of `vec_append⁻¹ E` under it is `E`, by
   `vec_append_split` and `measurable_ext`. The proof compiled.
3. Tao's form with open sets (L3, L4). For L3, a product-measurable
   preimage over the open-generated factors is product-measurable
   over `measurable_vec` factors: the factor σ-algebras are equal by
   `generated_isopenvec` and `measurable_vec_isopen`, so rectangles go
   to rectangles, and the generated product follows by
   `generated_least`. Then L2, then `generated_isopenvec`. L4 runs the
   same steps backwards through L1. L3 and L4 typecheck; their proofs
   are `Admitted`.

If L3 or L4 meets a universe inconsistency that does not give way,
L1 and L2 together with VecOpenSigma's two comparisons already are
F1; the file header can say so instead.

**Lemmas in build order.**

L1, L2. A subset of `R`ⁿ⁺ᵐ is Borel iff its preimage under
`vec_append` is in the product σ-algebra. Both proofs compiled.

```coq
(* in a section with `{Univalence} `{ExcludedMiddle}, measurable_prod and
   issigmaalgebra_prod as local instances *)
Lemma measurable_prod_vec_append (n m : nat) (E : (Fin (n + m) -> R) -> HProp)
  (mE : is_measurable E)
  : is_measurable (preimage (@vec_append n m) E).
Proof. exact (measurable_vec_append n m E mE). Qed.
Lemma measurable_of_prod_vec_append (n m : nat) (E : (Fin (n + m) -> R) -> HProp)
  (mE : is_measurable (preimage (@vec_append n m) E))
  : is_measurable E.
Proof.
  pose proof (measurable_pair (@vec_left n m) (@vec_right n m) _ mE) as w.
  refine (measurable_ext _ _ _ _ w); intros z e.
  - exact (transport E (vec_append_split z) e).
  - exact (transport E (vec_append_split z)^ e).
Qed.
```

L3, L4 (F1 with open sets). The open-generated σ-algebra of `R`ⁿ⁺ᵐ
against the product of the open-generated ones.

```coq
Theorem generated_open_vec_append `{Univalence} `{ExcludedMiddle} (n m : nat)
  (E : fvec (R := R) (n + m) -> HProp)
  (g : @measurable_prod (fvec (R := R) n) (fvec (R := R) m)
         (measurable_generated (IsOpenVec (n := n))) (measurable_generated (IsOpenVec (n := m)))
         (preimage (@vec_append n m) E))
  : measurable_generated (IsOpenVec (n := n + m)) E.
Theorem open_vec_append_generated `{Univalence} `{ExcludedMiddle} (n m : nat)
  (E : fvec (R := R) (n + m) -> HProp)
  (g : measurable_generated (IsOpenVec (n := n + m)) E)
  : @measurable_prod (fvec (R := R) n) (fvec (R := R) m)
      (measurable_generated (IsOpenVec (n := n))) (measurable_generated (IsOpenVec (n := m)))
      (preimage (@vec_append n m) E).
```

Test, with a real proof in a scratch file: a closed box of `R`¹⁺¹
through L1 and back through L2.

```coq
Example measurable_box_round_trip `{Univalence} `{ExcludedMiddle} (a b : Fin (1 + 1) -> R)
  : is_measurable (vec_box a b)
  := measurable_of_prod_vec_append 1 1 _ (measurable_prod_vec_append 1 1 _ (measurable_vec_box _ a b)).
```

**Already in Quince.**

- `Measure/VecAppend`: `vec_append`, `vec_left`, `vec_right`,
  `vec_append_split`, `measurable_vec_append`, `measurable_vec_left`,
  `measurable_vec_right`; `measurable_vec_rect` already uses
  `measurable_pair` on `(vec_left, vec_right)`.
- `Measure/VecOpenSigma`: `generated_isopenvec`.
  `Measure/VecGrid`: `measurable_vec_isopen`. `Analysis/OpenVec`:
  `IsOpenVec`.
- `Measure/SequenceSigma`: `measurable_pair`. `Measure/SigmaAlgebra`:
  `measurable_ext`. `Measure/SigmaGenerated`: `generated_least`.

Quince lacks L1–L4 as statements; L1 is `measurable_vec_append`
applied, and could stay a one-line lemma or be dropped in its favour.

**Obstacles.** None classical beyond `ExcludedMiddle`. L3 and L4 meet
two σ-algebras on one type, the trap of (`pitfalls.md`, Universes:
measures and σ-algebras, "Generated σ-algebras"); prove each inclusion
of generated σ-algebras directly (`intros M s hG`), and read
measurability on vectors through `measurable_vec_change` ("Vectors and
`lebesgue_vec`").

**Split.** One session, one new file `Measure/VecAppendBorel`
(L1–L4). Locators: Exercise 1.7.19 (iv), p. 195; Definition 1.4.16,
p. 87.

**Checked against.** Tao (2011, preliminary version), p. 195 (rendered
page), p. 87 (page text). The scratch file is `a scratch file`.

**Checked against.** Tao, *An Introduction to Measure Theory* (2011),
author's preliminary version, p. 195 (rendered pages), p. 87 (page text).
The Quince declarations named were found by `git grep` at `5b0ed38c`; the
statements typecheck at `f34319d0`, with their proofs `Admitted` unless a
proof is shown, in a scratch file outside the repository.

## Integration on `R`ⁿ (a3b)

**Statements.** Tao (2011, preliminary version), Exercise 1.2.23,
p. 42, read on the rendered page:

- F1. Lebesgue measure `E ↦ m(E)` is the only map from the Lebesgue
  measurable sets to `[0, +∞]` with (i) `m(∅) = 0`, (ii) countable
  additivity over disjoint sequences, (iii) `m(E + x) = m(E)` for
  `x ∈ R^d`, and (iv) `m([0, 1]^d) = 1`.

Tao's hint: first show that `m` agrees with elementary measure on
elementary sets, then that `m` is at most outer measure.

The Quince form departs on purpose: the sets are Borel, not Lebesgue
measurable, and (i), (ii) are `IsMeasure`. The hint's first step is
followed for boxes; its second step is replaced by Quince's
`measure_vec_unique`, by which agreement on closed boxes suffices.
Extending F1 to the completion is not part of the row.

**Route.**

1. A one-variable fact (L1): a map `φ : [0, ∞) → [0, ∞]` with
   `φ(s + t) = φ(s) + φ(t)` and `φ(1)` finite is `φ(t) = t φ(1)`.
   `φ(0) = 0`, since `φ(0) = 2 φ(0)` and `φ(0) ≤ φ(1)`. Then
   `φ(m/k) = (m/k) φ(1)` for naturals `m`, `k ≥ 1`, and `φ` is monotone
   (`φ(s + t) ≥ φ(s)`), so `t` squeezed between `m/k` and `(m+1)/k`
   puts `φ(t)` within `φ(1)/k` of `t φ(1)`. Test: `φ = ∞` on `(0, ∞)`
   and `φ(0) = 0` is additive and not linear, so `φ(1)` finite is
   needed.
2. A product bound (L1b): for `dᵢ ≥ 0` and `0 ≤ ε ≤ 1`,
   `∏ (dᵢ + ε) ≤ ∏ dᵢ + ε ∏ (dᵢ + 1)`, by induction on `n` through the
   last factor, with `ε² ≤ ε` and `∏ dᵢ ≤ ∏ (dᵢ + 1)`. Tested by hand
   at `n = 2`, `d = (1, 1)`, `ε = 1/2`: `2.25 ≤ 1 + 0.5 · 4 = 3`.
3. Translates of half-open boxes are half-open boxes (L2), as
   `vec_shift_box` is for closed ones.
4. One side at a time (L3): for `s, t ≥ 0`, the half-open box from `0`
   with side `s + t` in coordinate `i` (`vec_put a i (s + t)`) is the
   disjoint union of the one with side `s` and the translate, by `s`
   in coordinate `i`, of the one with side `t`. So
   `t ↦ ρ([0, a) with side t at i)` is additive.
5. All sides (L4a, L4b), with `c = ρ([0, 1)ⁿ)` finite. For sides in
   `[0, 1]` every box is inside `[0, 1)ⁿ`, so each one-side map is
   finite at `1`; L1 replaces the sides by `1` one coordinate at a
   time, giving `ρ([0, a)) = (∏ aᵢ) c` (L4a). For larger sides, L3
   gives `ρ` at side `N t` as `N` times `ρ` at side `t`, which brings
   each side below `1` (L4b).
6. `c = 1` (L5): `[0, 1)ⁿ ⊆ [0, 1]ⁿ` gives `c ≤ 1`, and
   `[0, 1]ⁿ ⊆ [0, 1 + ε)ⁿ` with L4b and L1b gives
   `1 ≤ c (1 + 2ⁿ ε)` for every `ε ∈ (0, 1]`, so `1 ≤ c`.
7. Any half-open box (L6): L2 moves `[a, b)` to `[0, b − a)`, so
   `ρ([a, b)) = ∏ (bᵢ − aᵢ)`, which is `lebesgue_vec_ico_box`.
8. Closed boxes (L7): `[a, b) ⊆ [a, b] ⊆ [a, b + ε)`, so `ρ([a, b])`
   lies between `∏ dᵢ` and `∏ dᵢ + ε ∏ (dᵢ + 1)` (L6, L1b) for every
   small `ε`, and `ennreal_le_of_le_plus_eps` closes it.
9. F1 (L8): `measure_vec_unique` with L7. This step compiled.

**Lemmas in build order.**

The vector `a` with coordinate `i` set to `t`.

```coq
Definition vec_put {n : nat} (a : Fin n -> R) (i : Fin n) (t : R) : Fin n -> R
  := fun j => match dec_paths j i with inl _ => t | inr _ => a j end.
```

L1, L1b. An additive map finite at `1` is linear; the product bound.

```coq
Lemma ennreal_additive_linear `{Funext} `{ExcludedMiddle} (phi : R -> ennreal)
  (hadd : forall s t, 0 ≤ s -> 0 ≤ t -> phi (s + t) = phi s + phi t)
  (h1 : phi 1 <> infty) (t : R) (ht : 0 ≤ t)
  : phi t = of_real t * phi 1.
Lemma prod_fin_plus_eps_le (n : nat) (d : Fin n -> R) (hd : forall i, 0 ≤ d i) (eps : R)
  (h0 : 0 ≤ eps) (h1 : eps ≤ 1)
  : prod_fin n (fun i => d i + eps) ≤ prod_fin n d + eps * prod_fin n (fun i => d i + 1).
```

L2. `[a, b) + v = [a + v, b + v)`.

```coq
(* in a section with `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} *)
Lemma vec_shift_ico_box (n : nat) (v a b : Fin n -> R)
  : preimage (vec_shift v) (vec_ico_box a b)
    = vec_ico_box (fun i => a i + v i) (fun i => b i + v i).
```

L3–L7. For a translation-invariant measure `ρ` on `R`ⁿ: additivity in
one side, the value on half-open boxes from `0`, `ρ([0, 1)ⁿ) = 1`, and
agreement with `λⁿ` on half-open and closed boxes.

```coq
(* further: (n : nat) (rho : ((Fin n -> R) -> HProp) -> ennreal) `{!IsMeasure rho}
   (htr : forall v E, is_measurable E -> rho (preimage (vec_shift v) E) = rho E) *)
Lemma invariant_measure_ico_put_plus (a : Fin n -> R) (i : Fin n) (s t : R) (hs : 0 ≤ s) (ht : 0 ≤ t)
  : rho (vec_ico_box (fun _ => 0) (vec_put a i (s + t)))
    = rho (vec_ico_box (fun _ => 0) (vec_put a i s))
      + rho (vec_ico_box (fun _ => 0) (vec_put a i t)).
Lemma invariant_measure_ico_zero_le_one (a : Fin n -> R) (ha : forall i, 0 ≤ a i)
  (ha1 : forall i, a i ≤ 1) (h1 : rho (vec_ico_box (fun _ => 0) (fun _ => 1)) <> infty)
  : rho (vec_ico_box (fun _ => 0) a)
    = of_real (prod_fin n a) * rho (vec_ico_box (fun _ => 0) (fun _ => 1)).
Lemma invariant_measure_ico_zero (a : Fin n -> R) (ha : forall i, 0 ≤ a i)
  (h1 : rho (vec_ico_box (fun _ => 0) (fun _ => 1)) <> infty)
  : rho (vec_ico_box (fun _ => 0) a)
    = of_real (prod_fin n a) * rho (vec_ico_box (fun _ => 0) (fun _ => 1)).
(* further: (hunit : rho (vec_box (fun _ => 0) (fun _ => 1)) = 1) *)
Lemma invariant_measure_ico_unit : rho (vec_ico_box (fun _ => 0) (fun _ => 1)) = 1.
Lemma invariant_measure_ico (a b : Fin n -> R) (hab : forall i, a i ≤ b i)
  : rho (vec_ico_box a b) = lebesgue_vec n (vec_ico_box a b).
Lemma invariant_measure_box (a b : Fin n -> R) (hab : forall i, a i ≤ b i)
  : rho (vec_box a b) = lebesgue_vec n (vec_box a b).
```

L8 (F1). The proof compiled, given L7.

```coq
Theorem lebesgue_vec_unique_translate (E : (Fin n -> R) -> HProp) (mE : is_measurable E)
  : rho E = lebesgue_vec n E.
Proof. exact (measure_vec_unique n rho invariant_measure_box E mE). Qed.
```

Tests, with real proofs in a scratch file: `vec_put` computes at
concrete indices.

```coq
Example vec_put_last (t : R) : vec_put (fun _ : Fin 2 => 0) fin_last t fin_last = t.
Proof. reflexivity. Qed.
Example vec_put_other (t : R) : vec_put (fun _ : Fin 2 => 0) fin_last t fin_zero = 0.
Proof. reflexivity. Qed.
```

**Already in Quince.**

- `Measure/VecBoxUnique`: `measure_vec_unique`, which asks agreement
  on closed boxes `vec_box a b` with `a ≤ b` only.
- `Measure/LebesgueVecInvariant`: `vec_shift`, `vec_shift_box`,
  `lebesgue_vec_translate` (so `λⁿ` meets the hypotheses).
- `Measure/HalfOpenBox`: `vec_ico_box`, `vec_ico_box_sub`,
  `measurable_vec_ico_box`, `lebesgue_vec_ico_box`.
  `Measure/LebesgueVec`: `lebesgue_vec_box`, `prod_fin_nonneg`.
  `LinearAlgebra/PermSum`: `prod_fin`.
- `Measure/Measure`: `emeasure_mono`, `emeasure_join`.
  `Measure/ExtendedArith`: `ennreal_le_of_le_plus_eps`.

Quince lacks L1–L8; it has no additive-implies-linear lemma
(searched: "Cauchy", "additive", "monotone" in `theories/`). The row's
"(a3) has λⁿ translation invariant and measures agreeing on boxes
equal" is right.

**Obstacles.**

- L1's squeeze needs a floor of `t k`; `Analysis/NatRound`'s
  `floor_nat` is what RealGrid uses. No choice enters.
- `htr` quantifies over sets measurable at `ρ`'s instance of
  `measurable_vec`, and L3 applies it to `vec_ico_box` sets. If they
  arrive at another instance, pass them through `measurable_vec_change`
  (`pitfalls.md`, Universes: measures and σ-algebras, "Vectors and
  `lebesgue_vec`").
- Reuse for (a3c): row (a3c)'s Exercise 1.1.3 needs L3–L4 for a set
  function that is additive only on elementary sets. Stating L3–L4 for
  any `ρ` additive and invariant on half-open boxes, rather than for an
  `IsMeasure`, would let (a3c) use them unchanged. That general form
  was not typechecked.

**Split.**

- (a3bx1) L1, L1b and `vec_put`, one new file `Measure/AdditiveLinear`.
  No locator: these are this hint's own steps.
- (a3bx2) L2–L8, one new file `Measure/LebesgueVecUnique`. Locators:
  Exercise 1.2.23, p. 42; Exercise 1.2.20, p. 41 (translation
  invariance, row (a3)'s).

**Checked against.** Tao (2011, preliminary version), p. 42 (rendered
page), p. 41 (page text). The scratch file is `a scratch file`.

**Checked against.** Tao, *An Introduction to Measure Theory* (2011),
author's preliminary version, p. 42 (rendered pages), p. 41 (page text). The
Quince declarations named were found by `git grep` at `5b0ed38c`; the
statements typecheck at `f34319d0`, with their proofs `Admitted` unless a
proof is shown, in a scratch file outside the repository.

## Integration on `R`ⁿ (a3c)

**Statements.** Tao (2011, preliminary version), section 1.1. The
row's locator "Exercise 1.1.15, p. 12" matches this version: Exercise
1.1.15 is on printed p. 12 (PDF p. 28). The published edition's page
was not checked.

- S1. Definition 1.1.1, p. 5: an interval is `[a, b]`, `[a, b)`,
  `(a, b]` or `(a, b)` with real `a ≤ b`, of length `b − a`; a box in
  `R^d` is a product of `d` intervals, of volume the product of their
  lengths; an elementary set is a union of finitely many boxes.
- S2. Exercise 1.1.1, p. 5: elementary sets are closed under `∪`, `∩`,
  `\`, `Δ` and translation.
- S3. Lemma 1.1.2, p. 6: (i) an elementary set is a finite union of
  disjoint boxes; (ii) for any such partition, `m(E) := |B₁| + … +
  |B_k|` does not depend on the partition.
- F1. Exercise 1.1.3, pp. 8–9: a map `m'` from the elementary sets to
  `R⁺` that is non-negative, finitely additive and translation
  invariant is `c m` for some `c ∈ R⁺`; with `m'([0, 1)^d) = 1`,
  `m' ≡ m`. Tao's hint: `c := m'([0, 1)^d)`, then compute
  `m'([0, 1/n)^d)`.
- S4. Definition 1.1.4, p. 9, read on the rendered page: for bounded
  `E`, the Jordan inner measure `sup m(A)` over elementary `A ⊂ E`, the
  outer measure `inf m(B)` over elementary `B ⊃ E`; `E` is Jordan
  measurable when they are equal, and `m(E)` is their value.
  Unbounded sets are not Jordan measurable.
- S5. Exercise 1.1.5, p. 10: for bounded `E`, Jordan measurable iff
  for every `ε > 0` there are elementary `A ⊂ E ⊂ B` with
  `m(B \ A) ≤ ε` (and a third form, not needed).
- S6. Exercise 1.1.6, p. 10: Jordan measurable sets are closed under
  `∪`, `∩`, `\`, `Δ`; Jordan measure is non-negative, finitely
  additive, monotone, finitely subadditive and translation invariant.
- F2. Exercise 1.1.15, p. 12, read on the rendered page: for `d ≥ 1`, a
  map `m'` from the Jordan measurable sets to `R⁺` that is
  non-negative, finitely additive and translation invariant is `c m`
  for some `c ∈ R⁺`; with `m'([0, 1)^d) = 1`, `m' ≡ m`.

The Quince forms depart on purpose:

- Elementary measure is `λⁿ` of the set, not Lemma 1.1.2 (ii)'s sum.
  The sum then equals `λⁿ(E)` by finite additivity of `λⁿ` and L2, so
  (ii) needs no proof by discretisation.
- `m'` is a total function on subsets, with its hypotheses and
  conclusion only on elementary (F1) or Jordan measurable (F2) sets;
  `c` is named, `m'([0, 1)ⁿ)`, and the equation is read in `[0, ∞]`
  through `of_real`.
- Jordan inner and outer measure are `[0, ∞]`-valued, written with
  `sup_set` as HahnKolmogorov's `hk_outer` is; bounded means inside a
  cube `vec_cube n k`. `n = 0` is allowed.

**Route.**

(x1), elementary sets.

1. A box with each end open or closed (`vec_mixed_box a b lc rc`) is
   Borel: a meet of `n` cylinders, as `measurable_vec_ico_box` (L1).
2. Its measure is its volume (L2): it lies between the open and the
   closed box, and the closed box minus it lies in the `2n` faces
   `{xᵢ = aᵢ}`, `{xᵢ = bᵢ}`, each `λⁿ`-null by LinearSingular's
   `lebesgue_vec_hyperplane`; the closed box has `lebesgue_vec_box`.
3. Lemma 1.1.2 (i) (L3). Tao sorts endpoints. In Quince the shorter
   way is a semialgebra: boxes whose sides are intervals with ends in
   `R ∪ {±∞}` and either kind of end. The meet of two is one. The
   complement of one is the disjoint union, over the first coordinate
   `i` whose side `x` leaves, of the boxes with sides `< i` as given,
   side `i` one of the at most two intervals of the complement, and
   later sides `R`. SemialgebraAlgebra's `finite_disjoint_unions` is
   then an algebra holding every box, so an elementary set is a finite
   disjoint union of such boxes. Each piece lies in the bounded set,
   so a non-empty piece has finite ends; an empty piece is `[0, 0)`.
   (b2)'s `ext_ico` is the one-dimensional half-open case.
4. Exercise 1.1.1 (L4a–L4c) from the algebra (join, difference) and
   from `vec_shift` moving a box's ends, as `vec_shift_box` does.

(x2), Jordan measure.

5. Definition 1.1.4 as `jordan_inner`, `jordan_outer`,
   `IsJordanMeasurable`, `jordan_measure` (below).
6. Exercise 1.1.5 (1) ⟺ (2) (L5): from the definitions of `sup_set`
   and of its lower bounds, with `ennreal_le_of_le_plus_eps`.
7. Elementary sets (L6): `E` itself is inner and outer, so both
   measures are `λⁿ(E)`.
8. Exercise 1.1.6 (L7a–L7d): approximate `E` and `F` within `ε` by
   L5; joins and differences of the approximants approximate `E ∪ F`
   and `E \ F`; for disjoint `E`, `F`, the Jordan measure of `E ∪ F`
   lies within `2ε` of the sum. Translation moves the approximants
   (L4c, `lebesgue_vec_translate`).

(x3), Exercise 1.1.3.

9. On half-open boxes from `0`: (a3b)'s L3–L4 argument for `m'` gives
   `m'([0, a)) = c ∏ aᵢ`, `c = m'([0, 1)ⁿ)`, here finite since `m'` is
   real; (a3b)'s L1 applies through `of_real`.
10. On every mixed box: monotonicity of `m'` on elementary sets
    (additivity, `m' ≥ 0`, L4b) and half-open boxes inside and around
    it, with (a3b)'s L1b for the upper bound and its analogue
    `∏ (dᵢ − ε)⁺ ≥ ∏ dᵢ − ε ∏ (dᵢ + 1)` for the lower one (stated here
    by hand, not checked in Rocq).
11. On elementary sets (L8): L3 splits `E` into disjoint boxes, and
    finite additivity of `m'` and of `λⁿ` with step 10 gives `c λⁿ(E)`.

(x4), Exercise 1.1.15.

12. For Jordan measurable `E` and `ε > 0`, L5 gives elementary
    `A ⊆ E ⊆ B` with `λⁿ(B \ A) ≤ ε`. Monotonicity of `m'` on Jordan
    sets (L7b) gives `c λⁿ(A) ≤ m'(E) ≤ c λⁿ(B)` by L8 and L6, and the
    definitions give `λⁿ(A) ≤ m(E) ≤ λⁿ(B)`. So `m'(E)` and `c m(E)`
    differ by at most `c ε` for every `ε` (L9).

**Lemmas in build order.**

Mixed boxes, boxes, elementary sets (definitions for (x1)).

```coq
Definition mixed_lo (c : Bool) (a x : R) : HProp
  := if c then Build_HProp (a ≤ x) else Build_HProp (a < x).
Definition mixed_hi (c : Bool) (b x : R) : HProp
  := if c then Build_HProp (x ≤ b) else Build_HProp (x < b).
(* in a section with `{Funext} *)
Definition vec_mixed_box {n : nat} (a b : Fin n -> R) (lc rc : Fin n -> Bool)
  : (Fin n -> R) -> HProp
  := fun x => Build_HProp (forall i, mixed_lo (lc i) (a i) (x i) * mixed_hi (rc i) (b i) (x i)).
Definition is_vec_mixed_box {n : nat} (B : (Fin n -> R) -> HProp) : Type
  := merely {a : Fin n -> R & {b : Fin n -> R & {lc : Fin n -> Bool & {rc : Fin n -> Bool
       & ((forall i, a i ≤ b i) * (B = vec_mixed_box a b lc rc))%type}}}}.
Definition is_elementary {n : nat} (E : (Fin n -> R) -> HProp) : Type
  := merely {k : nat & {B : Fin k -> (Fin n -> R) -> HProp
       & ((forall j, is_vec_mixed_box (B j)) * (forall x, E x <-> merely {j : Fin k & B j x}))%type}}.
```

L1–L4c (x1). Boxes are Borel with their volume; Lemma 1.1.2 (i);
Exercise 1.1.1.

```coq
(* in a section with `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {n : nat} *)
Lemma measurable_vec_mixed_box (a b : Fin n -> R) (lc rc : Fin n -> Bool)
  : is_measurable (vec_mixed_box a b lc rc).
Lemma lebesgue_vec_mixed_box (a b : Fin n -> R) (lc rc : Fin n -> Bool)
  (hab : forall i, a i ≤ b i)
  : lebesgue_vec n (vec_mixed_box a b lc rc) = of_real (prod_fin n (fun i => b i - a i)).
Theorem elementary_disjoint_boxes (E : (Fin n -> R) -> HProp) (hE : is_elementary E)
  : merely {k : nat & {B : Fin k -> (Fin n -> R) -> HProp
      & ((forall j, is_vec_mixed_box (B j))
         * (forall j j' x, B j x -> B j' x -> j = j')
         * (forall x, E x <-> merely {j : Fin k & B j x}))%type}}.
Lemma elementary_join (E F : (Fin n -> R) -> HProp) (hE : is_elementary E) (hF : is_elementary F)
  : is_elementary (E ⊔ F).
Lemma elementary_diff (E F : (Fin n -> R) -> HProp) (hE : is_elementary E) (hF : is_elementary F)
  : is_elementary (E ⊓ complement F).
Lemma elementary_translate (E : (Fin n -> R) -> HProp) (hE : is_elementary E) (v : Fin n -> R)
  : is_elementary (preimage (vec_shift v) E).
```

Definition 1.1.4 (x2).

```coq
Definition jordan_outer (E : (Fin n -> R) -> HProp) : ennreal
  := sup_set (fun t => forall B, is_elementary B -> subset E B -> t ≤ lebesgue_vec n B).
Definition jordan_inner (E : (Fin n -> R) -> HProp) : ennreal
  := sup_set (fun t => merely {A : (Fin n -> R) -> HProp
                 & (is_elementary A * subset A E * (t ≤ lebesgue_vec n A))%type}).
Definition IsJordanMeasurable (E : (Fin n -> R) -> HProp) : Type
  := (merely {k : nat & subset E (vec_cube n k)} * (jordan_inner E = jordan_outer E))%type.
Definition jordan_measure (E : (Fin n -> R) -> HProp) : ennreal := jordan_outer E.
```

L5–L7d (x2). Exercise 1.1.5 (1) ⟺ (2); elementary sets are Jordan
measurable with `m = λⁿ`; Exercise 1.1.6 (1), (3), (6).

```coq
Theorem jordan_measurable_iff_approx (E : (Fin n -> R) -> HProp)
  (bE : merely {k : nat & subset E (vec_cube n k)})
  : IsJordanMeasurable E
    <-> (forall eps : R, 0 < eps -> merely {A : (Fin n -> R) -> HProp & {B : (Fin n -> R) -> HProp
           & (is_elementary A * is_elementary B * subset A E * subset E B
              * (lebesgue_vec n (B ⊓ complement A) ≤ of_real eps))%type}}).
Lemma jordan_elementary (E : (Fin n -> R) -> HProp) (hE : is_elementary E)
  : IsJordanMeasurable E * (jordan_measure E = lebesgue_vec n E).
Lemma jordan_join (E F : (Fin n -> R) -> HProp) (hE : IsJordanMeasurable E)
  (hF : IsJordanMeasurable F) : IsJordanMeasurable (E ⊔ F).
Lemma jordan_diff (E F : (Fin n -> R) -> HProp) (hE : IsJordanMeasurable E)
  (hF : IsJordanMeasurable F) : IsJordanMeasurable (E ⊓ complement F).
Lemma jordan_measure_join (E F : (Fin n -> R) -> HProp) (hE : IsJordanMeasurable E)
  (hF : IsJordanMeasurable F) (d : forall x, E x -> F x -> Empty)
  : jordan_measure (E ⊔ F) = jordan_measure E + jordan_measure F.
Lemma jordan_translate (E : (Fin n -> R) -> HProp) (hE : IsJordanMeasurable E) (v : Fin n -> R)
  : IsJordanMeasurable (preimage (vec_shift v) E)
    * (jordan_measure (preimage (vec_shift v) E) = jordan_measure E).
```

L8 (x3, F1) and L9 (x4, F2). Uniqueness of elementary and of Jordan
measure.

```coq
Theorem elementary_measure_unique (m' : ((Fin n -> R) -> HProp) -> R)
  (hnn : forall E, is_elementary E -> 0 ≤ m' E)
  (hadd : forall E F, is_elementary E -> is_elementary F -> (forall x, E x -> F x -> Empty)
          -> m' (E ⊔ F) = m' E + m' F)
  (htr : forall E v, is_elementary E -> m' (preimage (vec_shift v) E) = m' E)
  (E : (Fin n -> R) -> HProp) (hE : is_elementary E)
  : of_real (m' E) = of_real (m' (vec_ico_box (fun _ => 0) (fun _ => 1))) * lebesgue_vec n E.
Theorem jordan_measure_unique (m' : ((Fin n -> R) -> HProp) -> R)
  (hnn : forall E, IsJordanMeasurable E -> 0 ≤ m' E)
  (hadd : forall E F, IsJordanMeasurable E -> IsJordanMeasurable F
          -> (forall x, E x -> F x -> Empty) -> m' (E ⊔ F) = m' E + m' F)
  (htr : forall E v, IsJordanMeasurable E -> m' (preimage (vec_shift v) E) = m' E)
  (E : (Fin n -> R) -> HProp) (hE : IsJordanMeasurable E)
  : of_real (m' E) = of_real (m' (vec_ico_box (fun _ => 0) (fun _ => 1))) * jordan_measure E.
```

Tests, with real proofs in a scratch file: a closed box unfolds to
its bounds, and the half-open unit square of `R²` holds its corner.

```coq
Example vec_mixed_box_closed `{Funext} {n : nat} (a b : Fin n -> R) (x : Fin n -> R)
  : vec_mixed_box a b (fun _ => true) (fun _ => true) x
    = Build_HProp (forall i, Build_HProp (a i ≤ x i) * Build_HProp (x i ≤ b i)) := idpath.
Example vec_mixed_box_corner `{Funext}
  : vec_mixed_box (n := 2) (fun _ => 0) (fun _ => 1) (fun _ => true) (fun _ => false) (fun _ => 0).
Proof. intro i. split; [exact (Rle_refl 0) | exact Rlt_0_1]. Qed.
```

By hand at `n = 0`: the elementary sets of the one-point space are
`∅` and the point; additivity forces `m'(∅) = 0`, and L8 reads
`m'(pt) = m'(pt) · 1`.

**Already in Quince.**

- `Measure/HalfOpenBox`: `vec_ico_box`, `measurable_vec_ico_box`,
  `lebesgue_vec_ico_box`. `Measure/LebesgueVec`: `lebesgue_vec_box`,
  `vec_cube`. `Topology/CompactBox`: `vec_box`.
- `Measure/LinearSingular`: `lebesgue_vec_hyperplane` (faces null).
- `Measure/SetSemialgebra`, `Measure/SemialgebraAlgebra`: the
  semialgebra-to-algebra step of route step 3.
- `Measure/LebesgueVecInvariant`: `vec_shift`, `vec_shift_box`,
  `lebesgue_vec_translate`.
- `Measure/ExtendedSupSet`: `sup_set`, `le_sup_set`, `sup_set_le`.
- `Measure/SigmaAlgebra`: `measurable_fin_meet`.
- From (a3b), once landed: `ennreal_additive_linear`,
  `prod_fin_plus_eps_le`, `vec_put` and the L3–L4 argument.

Quince has no Jordan measure, no elementary sets and no box with mixed
ends (searched "Jordan", "elementary" in `theories/` and the maps).
The row's "over (a3)" holds; (x3) also needs (a3bx1).

**Obstacles.**

- Jordan measurability as `jordan_inner E = jordan_outer E` is
  classical, through `sup_set` (`ExcludedMiddle`). Exercise 1.1.5 (2),
  the `ε` form, is the one to work with afterwards.
- L3's case analysis decides order between reals and emptiness of
  pieces, under `ExcludedMiddle`.
- `m'` acts on subsets at one universe; elementary and Jordan
  measurable sets are predicates there, not σ-algebra members, so the
  generated-σ-algebra traps do not arise. Measurability of boxes on
  `Fin n -> R` may need `measurable_vec_change` (`pitfalls.md`,
  Universes: measures and σ-algebras, "Vectors and `lebesgue_vec`").

**Split.**

- (a3cx1) Definitions and L1–L4c: new files `Measure/MixedBox` (L1,
  L2, the semialgebra) and `Measure/ElementarySets` (L3–L4c). Locators:
  Definition 1.1.1, Exercise 1.1.1, p. 5; Lemma 1.1.2, p. 6.
- (a3cx2) Definition 1.1.4 and L5–L7d: new file `Measure/JordanMeasure`.
  Locators: Definition 1.1.4, p. 9; Exercises 1.1.5, 1.1.6, p. 10.
- (a3cx3) L8: new file `Measure/ElementaryUnique`, after (a3bx1).
  Locator: Exercise 1.1.3, pp. 8–9.
- (a3cx4) L9: new file `Measure/JordanUnique`. Locator: Exercise
  1.1.15, p. 12.

**Checked against.** Tao (2011, preliminary version), pp. 9, 12
(rendered pages), pp. 5, 6, 8, 10 (page text). The scratch file is
`a scratch file`.

**Checked against.** Tao, *An Introduction to Measure Theory* (2011),
author's preliminary version, pp. 9, 12 (rendered pages), pp. 5–6, 8–10
(page text). The Quince declarations named were found by `git grep` at
`5b0ed38c`; the statements typecheck at `f34319d0`, with their proofs
`Admitted` unless a proof is shown, in a scratch file outside the
repository.
