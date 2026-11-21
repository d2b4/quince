(** Majorants of power series in one variable. A sequence [A] majorises [a], [A ≫ a], when
    [|a_k| ≤ A_k] for every [k] ([ps_majorises]): Gantumur's (12) at [c = 0] divided by
    [k!], so stated on coefficients and needing no function. Majorants add, and the Cauchy
    product of two majorants majorises the Cauchy product ([ps_majorises_cauchy]). If
    [|a_k| r^k ≤ M] for every [k], with [0 < r], then [M / r^k ≫ a] ([ps_majorises_geom]):
    (13) and (14). A series converging at some [x₀ ≠ 0] has such a bound with [r = |x₀|]
    ([ps_majorant_of_cv]), and the geometric majorant sums to
    [Σ (M / r^k) x^k = M r / (r − x)] for [|x| < r] ([geom_majorant_sum]), the function
    [F (z) = M / (1 − z / r)] of (14). Where a majorant converges, at [ρ ≥ |x|], the series
    of [a] converges absolutely at [x], and its sum is bounded by the majorant's
    ([ps_majorises_abs_cv], [ps_majorises_cv]).

    Original, following T. Gantumur, MATH 580 Lecture Notes 2: The Cauchy–Kovalevskaya
    theorem (McGill, 2011), (12)–(14), p. 5: (12) [|g^{(k)} (c)| ≤ G^{(k)} (c)],
    (13) [|f^{(k)} (0)| / k! ≤ M / r^k], (14) [F (z) = M / (1 − z / r)]. The source states
    (13) for [f] analytic at [0]; here it is derived from convergence at one point.

    Contents:
    1. Majorants
    2. The geometric majorant
    3. Convergence from a majorant

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import AbsTriangle.
From Quince.Reals Require Import Pow.
From Quince.Reals Require Import Sum.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Series.
From Quince.Analysis Require Import AbsoluteSeries.
From Quince.Analysis Require Import GeometricSeries.
From Quince.Analysis Require Import PowLimit.
From Quince.Analysis Require Import CauchyProduct.
From Quince.Analysis Require Import Radius.
From Quince.Analysis Require Import MultiIndex.

Local Open Scope hierarchy_scope.

(** * 1. Majorants *)

(** [A ≫ a]: every coefficient of [a] is bounded in absolute value by that of [A]. *)
Definition ps_majorises `{lem : ExcludedMiddle} `{ua : Univalence} (A a : nat -> R) : Type
  := forall k, Rabs (a k) ≤ A k.

Example ps_majorises_abs `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> R)
  : ps_majorises (fun k => Rabs (a k)) a
  := fun k => Rle_refl _.

Lemma ps_majorises_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} (A a : nat -> R)
    (h : ps_majorises A a) (k : nat)
  : 0 ≤ A k.
Proof. exact (Rle_trans _ _ _ (Rabs_pos _) (h k)). Qed.

Lemma ps_majorises_plus `{lem : ExcludedMiddle} `{ua : Univalence} (A a B b : nat -> R)
    (ha : ps_majorises A a) (hb : ps_majorises B b)
  : ps_majorises (fun k => A k + B k) (fun k => a k + b k).
Proof.
  intros k. refine (Rle_trans _ _ _ (Rabs_triang _ _) _).
  pose proof (ha k). pose proof (hb k). linarith.
Qed.

Lemma ps_majorises_cauchy `{lem : ExcludedMiddle} `{ua : Univalence} (A a B b : nat -> R)
    (ha : ps_majorises A a) (hb : ps_majorises B b)
  : ps_majorises (cauchy_coef A B) (cauchy_coef a b).
Proof.
  intros n. unfold cauchy_coef.
  refine (Rle_trans _ _ _ (sum_f_R0_abs_le _ n) _).
  apply sum_Rle. intros k _. exact (Rabs_mult_le _ _ _ _ (ha k) (hb _)).
Qed.

(** * 2. The geometric majorant *)

(** (13)–(14): coefficients bounded by [M / r^k] are majorised by them. *)
Lemma ps_majorises_geom `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> R) (r M : R)
    (hr : 0 < r) (hM : forall k, Rabs (a k) * pow r k ≤ M)
  : ps_majorises (fun k => M / pow r k) a.
Proof.
  intros k.
  pose proof (pow_lt r k hr) as P.
  assert (pn : pow r k <> 0). { intros e. rewrite e in P. linarith. }
  assert (e : Rabs (a k) = (Rabs (a k) * pow r k) / pow r k).
  { cfield_paths. exact pn. }
  rewrite e. apply Rmult_le_compat_r; [apply Rlt_le_incl, Rinv_pos, P | apply hM].
Qed.

(** A series converging at [x ≠ 0] has a geometric majorant of radius [|x|]. *)
Theorem ps_majorant_of_cv `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> R) (x s : R)
    (hx : x <> 0) (h : infinite_sum (fun k => a k * pow x k) s)
  : merely {M : R & ps_majorises (fun k => M / pow (Rabs x) k) a}.
Proof.
  pose proof (ps_cv_bounded a x s h) as b. strip_truncations. destruct b as [M hM].
  exact (tr (M; ps_majorises_geom a (Rabs x) M (Rabs_pos_lt x hx) hM)).
Qed.

(** The sum of the geometric majorant, [M r / (r − x)] for [|x| < r]. *)
Theorem geom_majorant_sum `{lem : ExcludedMiddle} `{ua : Univalence} (r M x : R) (hr : 0 < r)
    (hx : Rabs x < r)
  : infinite_sum (fun k => M / pow r k * pow x k) (M * r / (r - x)).
Proof.
  assert (rn : r <> 0). { intros e. rewrite e in hr. linarith. }
  assert (q1 : Rabs (x / r) < 1).
  { change (x / r) with (x * / r).
    rewrite Rabs_mult, (Rabs_right (/ r) (Rlt_le_incl _ _ (Rinv_pos _ hr))).
    assert (e : Rabs x * / r = 1 - (r - Rabs x) * / r). { cfield_paths. exact rn. }
    rewrite e. pose proof (Rmult_lt_0_compat _ _ (Rlt_minus_pos _ _ hx) (Rinv_pos _ hr)).
    linarith. }
  assert (xn : r - x <> 0). { intros e. pose proof (Rle_abs x). linarith. }
  assert (e : M * r / (r - x) = M * / (1 - x / r)).
  { cfield_paths. refine (xn, (rn, _)). intros p. apply xn.
    assert (e : r - x = r * (1 - x / r)) by (cfield_paths; exact rn).
    rewrite e, p. cring_paths. }
  rewrite e.
  refine (infinite_sum_ext _ _ _ _ (infinite_sum_scal M _ _ (GP_infinite _ q1))).
  intros k. rewrite <- (pow_mult_inv x r hr k).
  cfield_paths. intros p. pose proof (pow_lt r k hr) as X. rewrite p in X. linarith.
Qed.

(** * 3. Convergence from a majorant *)

Section FromMajorant.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} (A a : nat -> R) (hA : ps_majorises A a)
    (ρ L x : R) (hx : Rabs x ≤ ρ) (hL : infinite_sum (fun k => A k * pow ρ k) L).

  Lemma ps_majorises_term (k : nat) : Rabs (a k * pow x k) ≤ A k * pow ρ k.
  Proof.
    rewrite Rabs_ps_term.
    refine (Rle_trans _ (A k * pow (Rabs x) k) _ _ _).
    - apply Rmult_le_compat_r; [apply pow_le, Rabs_pos | exact (hA k)].
    - apply Rmult_le_compat_l; [exact (ps_majorises_nonneg A a hA k) |].
      exact (pow_incr _ _ _ (Rabs_pos x) hx).
  Qed.

  (** The series of [a] converges absolutely at [x], with sum at most [L]. *)
  Theorem ps_majorises_abs_cv
    : {l : R & prod (infinite_sum (fun k => Rabs (a k * pow x k)) l) (l ≤ L)}.
  Proof.
    assert (b : forall k, Rabs (Rabs (a k * pow x k)) ≤ A k * pow ρ k).
    { intros k. rewrite Rabs_Rabsolu. exact (ps_majorises_term k). }
    destruct (sum_cv_compare _ _ b _ hL) as [l hl].
    exact (l; (hl, infinite_sum_le _ _ _ _ ps_majorises_term hl hL)).
  Qed.

  (** The series of [a] converges at [x], and its sum is at most [L] in absolute value. *)
  Theorem ps_majorises_cv
    : {t : R & prod (infinite_sum (fun k => a k * pow x k) t) (Rabs t ≤ L)}.
  Proof.
    destruct (sum_cv_compare _ _ ps_majorises_term _ hL) as [t ht].
    destruct ps_majorises_abs_cv as [l [hl le]].
    exact (t; (ht, Rle_trans _ _ _ (sum_abs_le _ _ _ ht hl) le)).
  Qed.
End FromMajorant.

(** The geometric majorant with [M = 1] and [r = 2] majorises the coefficients [−1/2^k] of
    [−1 / (1 − x / 2)]. *)
Example ps_majorises_half `{lem : ExcludedMiddle} `{ua : Univalence}
  : ps_majorises (fun k => 1 / pow 2 k) (fun k => - (1 / pow 2 k)).
Proof.
  refine (ps_majorises_geom (fun k => - (1 / pow 2 k)) 2 1 _ (fun k => _)).
  - pose proof Rlt_0_1. linarith.
  - assert (P : 0 < pow 2 k) by (apply pow_lt; pose proof Rlt_0_1; linarith).
    assert (pn : pow 2 k <> 0). { intros e. rewrite e in P. linarith. }
    rewrite Rabs_Ropp, Rabs_right.
    + assert (e : 1 / pow 2 k * pow 2 k = 1) by (cfield_paths; exact pn).
      rewrite e. exact (Rle_refl _).
    + exact (Rlt_le_incl _ _ (Rdiv_pos _ _ Rlt_0_1 P)).
Qed.
