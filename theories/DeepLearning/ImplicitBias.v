(** The direction of gradient descent on separable data, from a
    bounded residual. If [‖w(t) - ŵ ln t‖ ≤ C] for [t ≥ 1] and [ŵ ≠ 0],
    then [w(t)/‖w(t)‖ → ŵ/‖ŵ‖] ([direction_of_bounded_residual]):
    [‖w(t)‖ ≥ ‖ŵ‖ ln t - C] by the reverse triangle inequality
    ([norm_sub_abs_le]), [ŵ ln t] has the direction of [ŵ]
    ([unit_scalar]), and two vectors' directions differ by at most
    [2 ‖x - y‖ / ‖x‖] ([unit_sub_le]), here [2C / ‖w(t)‖]. For the
    logistic risk's gradient-descent iterates and the maximum-margin
    separator [ŵ] (DeepLearning MaxMargin), nonzero once there is a
    point, this is [gd_direction]. Theorem 9 (map row (b3)) is the
    proof of the bounded residual for almost every dataset.

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7: the limit [w(t)/‖w(t)‖ → ŵ/‖ŵ‖] in
    Theorem 3, p. 4, there from [w(t) = ŵ log t + ρ(t)] with
    [‖ρ(t)‖ = O(log log t)], here from a bounded residual, the case
    the theorem gives for almost every dataset.

    Contents:
    1. Directions of vectors
    2. Gradient descent

    Layer: DeepLearning.
    Dependencies: DeepLearning LogisticSeparable, MaxMargin;
    Optimization GradientDescent; Topology InnerNorm; Analysis Sqrt,
    Exp, Ln; LinearAlgebra DotProduct, EuclideanNorm, InnerProduct;
    Algebra Module, FreeModule; Reals Axioms, Derived, Ring, Order,
    Inequalities, Abs, AbsTriangle, Archimedean; Numbers Linarith;
    Hierarchy FinSets, Operations, Notations, Orders; HoTT Basics,
    Types, Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Orders.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle
  Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm InnerProduct.
From Quince.Analysis Require Import Sqrt Exp Ln.
From Quince.Topology Require Import InnerNorm.
From Quince.Optimization Require Import GradientDescent.
From Quince.DeepLearning Require Import LogisticSeparable MaxMargin.

Local Open Scope hierarchy_scope.

#[local] Existing Instance isinnerproduct_dot.

(** * 1. Directions of vectors *)

Section Unit.

  Context `{Funext} {d : nat}.

  Local Notation nrm := (inner_norm (dot (n := d))).

  (** [|‖x‖ - ‖y‖| ≤ ‖x - y‖]. *)
  Lemma norm_sub_abs_le (x y : fvec (R := R) d) : Rabs (nrm x - nrm y) ≤ nrm (x - y).
  Proof.
    assert (e1 : x = (x - y) + y)
      by (apply path_forall; intro j; change (x j = x j - y j + y j); ring_paths).
    assert (e2 : y = - (x - y) + x)
      by (apply path_forall; intro j; change (y j = - (x j - y j) + x j); ring_paths).
    pose proof (inner_norm_triangle dot (x - y) y) as t1.
    pose proof (inner_norm_triangle dot (- (x - y)) x) as t2.
    rewrite <- e1 in t1. rewrite <- e2, inner_norm_neg in t2; [|exact isinnerproduct_dot].
    apply Rabs_le; linarith.
  Qed.

  (** [‖x‖ ‖x/‖x‖ - y/‖y‖‖ ≤ 2 ‖x - y‖]. *)
  Lemma unit_sub_le (x y : fvec (R := R) d) (hx : 0 < nrm x) (hy : 0 < nrm y)
    : nrm x * nrm (scalar (/ nrm x) x - scalar (/ nrm y) y) ≤ 2 * nrm (x - y).
  Proof.
    set (a := nrm x) in *. set (b := nrm y) in *.
    assert (e : scalar (/ a) x - scalar (/ b) y
                = scalar (/ a) (x - y) + scalar ((b - a) * (/ a * / b)) y).
    { apply path_forall; intro j.
      change (/ a * x j - / b * y j = / a * (x j - y j) + (b - a) * (/ a * / b) * y j).
      field_paths. split; [exact (Rlt_Req_neq' _ hy) | exact (Rlt_Req_neq' _ hx)]. }
    rewrite e.
    pose proof (inner_norm_triangle dot (scalar (/ a) (x - y))
                  (scalar ((b - a) * (/ a * / b)) y)) as t.
    rewrite !inner_norm_scalar, !Rabs_mult in t; [|exact isinnerproduct_dot..].
    change (nrm y) with b in t.
    rewrite (Rabs_pos_eq (/ a) (Rlt_le_incl _ _ (Rinv_pos _ hx))),
      (Rabs_pos_eq (/ b) (Rlt_le_incl _ _ (Rinv_pos _ hy))) in t.
    pose proof (norm_sub_abs_le x y) as k. change (Rabs (a - b) ≤ nrm (x - y)) in k.
    set (r := nrm (scalar (/ a) (x - y) + scalar ((b - a) * (/ a / b)) y)) in *.
    set (D := nrm (x - y)) in *.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hx) t) as t2.
    assert (e2 : a * (/ a * D + Rabs (b - a) * (/ a * / b) * b) = D + Rabs (b - a))
      by (field_paths; split; [exact (Rlt_Req_neq' _ hy) | exact (Rlt_Req_neq' _ hx)]).
    rewrite e2 in t2. rewrite Rabs_minus_sym in k. linarith.
  Qed.

  (** [a y / ‖a y‖ = y / ‖y‖] for [a > 0]. *)
  Lemma unit_scalar (a : R) (ha : 0 < a) (y : fvec (R := R) d) (hy : 0 < nrm y)
    : scalar (/ nrm (scalar a y)) (scalar a y) = scalar (/ nrm y) y.
  Proof.
    rewrite (inner_norm_scalar dot a y), (Rabs_pos_eq a (Rlt_le_incl _ _ ha)).
    set (b := nrm y) in *. apply path_forall; intro j.
    change (/ (a * b) * (a * y j) = / b * y j).
    field_paths. split; [exact (Rlt_Req_neq' _ hy) | exact (Rlt_Req_neq' _ ha)].
  Qed.

  (** If [‖w(t) - ŵ ln t‖ ≤ C] for [t ≥ 1] and [ŵ ≠ 0], then
      [w(t)/‖w(t)‖ → ŵ/‖ŵ‖]: [‖w(t)‖ ≥ ‖ŵ‖ ln t - C] grows, and the
      unit vectors differ by at most [2C / ‖w(t)‖]. *)
  Theorem direction_of_bounded_residual (w : nat -> fvec (R := R) d) (wh : fvec (R := R) d)
    (hwh : 0 < nrm wh) (C : R)
    (hC : forall t : nat, (1 <= t)%nat -> nrm (w t - scalar (ln (INR t)) wh) ≤ C)
    (eps : R) (he : 0 < eps)
    : merely {T : nat & forall t, (T <= t)%nat ->
        nrm (scalar (/ nrm (w t)) (w t) - scalar (/ nrm wh) wh) < eps}.
  Proof.
    pose proof (Rle_trans _ _ _ (inner_norm_nonneg dot _) (hC 1%nat (Nat.Core.leq_refl 1))) as C0.
    set (n := nrm wh) in *. set (K := (C + 2 * C / eps) / n + 1).
    assert (q0 : 0 ≤ 2 * C / eps)
      by (apply Rmult_le_pos; [apply Rmult_le_pos; [exact (Rlt_le_incl _ _ Rlt_0_2)|exact C0]
                              | exact (Rlt_le_incl _ _ (Rinv_pos _ he))]).
    assert (K0 : 0 < K).
    { assert (0 ≤ (C + 2 * C / eps) / n)
        by (apply Rmult_le_pos; [linarith | exact (Rlt_le_incl _ _ (Rinv_pos _ hwh))]).
      pose proof Rlt_0_1. unfold K. linarith. }
    pose proof (archimedes (exp K)) as hm. strip_truncations. destruct hm as [m hm].
    apply tr. exists m. intros t ht.
    pose proof (Rlt_le_trans _ _ _ hm (INR_le _ _ ht)) as hT.
    pose proof (ln_increasing _ _ (exp_pos K) hT) as hl. rewrite ln_exp in hl.
    assert (t1 : (1 <= t)%nat).
    { apply (INR_lt_inv 0 t). change (INR 0) with (0 : R).
      exact (Rlt_trans _ _ _ (exp_pos K) hT). }
    set (L := ln (INR t)) in *. set (x := w t). set (y := scalar L wh).
    pose proof (hC t t1) as hr. change (nrm (x - y) ≤ C) in hr.
    assert (L0 : 0 < L) by linarith.
    assert (ny : nrm y = L * n)
      by (unfold y; rewrite (inner_norm_scalar dot L wh), (Rabs_pos_eq L (Rlt_le_incl _ _ L0));
          reflexivity).
    pose proof (fst (Rabs_le_bounds _ _ (norm_sub_abs_le x y))) as lo. rewrite ny in lo.
    assert (Kn : K * n = C + 2 * C / eps + n)
      by (unfold K; field_paths; split; [exact (Rlt_Req_neq' _ he) | exact (Rlt_Req_neq' _ hwh)]).
    pose proof (Rmult_lt_compat_r _ _ _ hwh hl) as Ln.
    assert (hx : 2 * C / eps + n < nrm x) by linarith.
    assert (x0 : 0 < nrm x) by linarith.
    assert (y0 : 0 < nrm y) by (rewrite ny; exact (Rmult_lt_0_compat _ _ L0 hwh)).
    pose proof (unit_sub_le x y x0 y0) as u. unfold y in u at 2 3.
    rewrite (unit_scalar L L0 wh hwh) in u. fold n in u.
    change (nrm x * nrm (scalar (/ nrm x) x - scalar (/ n) wh) ≤ 2 * nrm (x - y)) in u.
    set (U := nrm (scalar (/ nrm x) x - scalar (/ n) wh)) in *.
    pose proof (Rmult_lt_compat_l _ _ _ he hx) as ex.
    assert (e3 : eps * (2 * C / eps + n) = 2 * C + eps * n)
      by (field_paths; exact (Rlt_Req_neq' _ he)).
    rewrite e3 in ex. pose proof (Rmult_lt_0_compat _ _ he hwh) as en.
    apply (Rmult_lt_reg_l (nrm x)); [exact x0|].
    assert (sym : nrm x * eps = eps * nrm x) by ring_paths. linarith.
  Qed.

End Unit.

(** * 2. Gradient descent *)

Section Descent.

  Context `{Funext} {d N : nat} (X : Fin N -> fvec (R := R) d).

  (** Gradient descent on the logistic risk: a bounded residual
      [w(t) - ŵ ln t], with [ŵ] the maximum-margin separator and one
      point, gives the direction [w(t)/‖w(t)‖ → ŵ/‖ŵ‖]. *)
  Theorem gd_direction (i0 : Fin N) (L : R) (w0 wh : fvec (R := R) d)
    (hwh : IsMaxMargin X wh) (C : R)
    (hC : forall t : nat, (1 <= t)%nat ->
       norm sqrt (gd_iter L (emp_grad X) w0 t - scalar (ln (INR t)) wh) ≤ C)
    (eps : R) (he : 0 < eps)
    : merely {T : nat & forall t, (T <= t)%nat ->
        norm sqrt (scalar (/ norm sqrt (gd_iter L (emp_grad X) w0 t)) (gd_iter L (emp_grad X) w0 t)
                   - scalar (/ norm sqrt wh) wh) < eps}.
  Proof.
    refine (direction_of_bounded_residual (gd_iter L (emp_grad X) w0) wh _ C hC eps he).
    rewrite inner_norm_at. exact (sqrt_lt_pos _ (max_margin_pos X i0 wh hwh)).
  Qed.

End Descent.
