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
