(** The direction of gradient descent on separable data, from a
    residual small against [ln t]. If [‖w(t) - ŵ ln t‖ ≤ A ln ln t + C]
    for [t > T] and [ŵ ≠ 0], then [w(t)/‖w(t)‖ → ŵ/‖ŵ‖]
    ([direction_of_loglog_residual]). Since [ln y ≤ y/k + ln k - 1] for
    every [k > 0] ([ln_le_sub1] at [y/k]), [A ln L + C ≤ c L] for every
    [c > 0] once [L] is large ([ln_le_lin]), so the residual is at most
    [c ln t]; then [‖w(t)‖ ≥ ‖ŵ‖ ln t - c ln t] by the reverse triangle
    inequality ([norm_sub_abs_le]), [ŵ ln t] has the direction of [ŵ]
    ([unit_scalar]), and two vectors' directions differ by at most
    [2 ‖x - y‖ / ‖x‖] ([unit_sub_le]), here [2 c ln t / ‖w(t)‖], less
    than [ε] for [c = ε‖ŵ‖ / (2(2 + ε))]. A bounded residual is the case
    [A = 0], [T = 0] ([direction_of_bounded_residual]). Theorem 9 (map
    row (b3)) is the proof of the bounded residual for almost every
    dataset.

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7: the limit [w(t)/‖w(t)‖ → ŵ/‖ŵ‖] in
    Theorem 3, p. 4, there from [w(t) = ŵ log t + ρ(t)] with
    [‖ρ(t)‖ = O(log log t)].

    Contents:
    1. A log is eventually below every line
    2. Directions of vectors

    Layer: DeepLearning.
    Dependencies: Topology InnerNorm; Analysis Sqrt,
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

Local Open Scope hierarchy_scope.

#[local] Existing Instance isinnerproduct_dot.

(** * 1. A log is eventually below every line *)

(** [A ln L + C ≤ c L] for [L ≥ L₀], for any [c > 0]: with
    [k = 2|A|/c + 1], [ln L ≤ L/k + ln k - 1] and [|A|/k ≤ c/2]. *)
Lemma ln_le_lin (A C c : R) (hc : 0 < c)
  : {L0 : R & ((1 ≤ L0) * forall L, L0 ≤ L -> A * ln L + C ≤ c * L)%type}.
Proof.
  set (a := Rabs A). set (k := 2 * a / c + 1).
  assert (a0 : 0 ≤ a) by apply Rabs_pos.
  assert (q0 : 0 ≤ 2 * a / c)
    by (apply Rmult_le_pos; [apply Rmult_le_pos; [exact (Rlt_le_incl _ _ Rlt_0_2)|exact a0]
                            | exact (Rlt_le_incl _ _ (Rinv_pos _ hc))]).
  assert (k0 : 0 < k) by (pose proof Rlt_0_1; unfold k; linarith).
  set (D := a * (ln k - 1) + C).
  assert (q1 : 0 ≤ 2 * Rabs D / c)
    by (apply Rmult_le_pos; [apply Rmult_le_pos; [exact (Rlt_le_incl _ _ Rlt_0_2)|apply Rabs_pos]
                            | exact (Rlt_le_incl _ _ (Rinv_pos _ hc))]).
  exists (2 * Rabs D / c + 1). split; [linarith|].
  intros L hL.
  assert (L0 : 0 < L) by (pose proof Rlt_0_1; linarith).
  assert (e4 : a * (L / k) ≤ c / 2 * L).
  { assert (ck : c / 2 * k = a + c / 2)
      by (unfold k; field_paths;
          split; [exact (Rlt_Req_neq' _ Rlt_0_2) | exact (Rlt_Req_neq' _ hc)]).
    assert (cl : c / 2 * L = c / 2 * k * (L / k))
      by (field_paths; split; [exact (Rlt_Req_neq' _ k0) | exact (Rlt_Req_neq' _ Rlt_0_2)]).
    rewrite cl. apply Rmult_le_compat_r.
    - exact (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ L0 (Rinv_pos _ k0))).
    - rewrite ck. pose proof (Rmult_lt_0_compat _ _ hc (Rinv_pos _ Rlt_0_2)). linarith. }
  assert (l0 : 0 ≤ ln L)
    by (rewrite <- ln_1; apply ln_le; [exact Rlt_0_1 | pose proof Rlt_0_1; linarith]).
  pose proof (Rmult_le_compat_r _ _ _ l0 (Rle_abs A)) as e1. fold a in e1.
  pose proof (ln_le_sub1 (L / k) (Rmult_lt_0_compat _ _ L0 (Rinv_pos _ k0))) as e2.
  rewrite (ln_div _ _ L0 k0) in e2.
  pose proof (Rmult_le_compat_l _ _ _ a0 e2) as e3.
  assert (e5 : c / 2 * (2 * Rabs D / c + 1) = Rabs D + c / 2)
    by (field_paths; split; [exact (Rlt_Req_neq' _ Rlt_0_2) | exact (Rlt_Req_neq' _ hc)]).
  pose proof (Rmult_le_compat_l _ _ _
                (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ hc (Rinv_pos _ Rlt_0_2))) hL) as e6.
  rewrite e5 in e6. pose proof (Rle_abs D) as e7.
  assert (e8 : a * (ln L - ln k) = a * ln L - a * ln k) by ring_paths.
  assert (e9 : a * (L / k - 1) = a * (L / k) - a) by ring_paths.
  assert (e10 : c / 2 * L + c / 2 * L = c * L) by (field_paths; exact (Rlt_Req_neq' _ Rlt_0_2)).
  assert (e11 : D = a * ln k - a + C) by (unfold D; ring_paths).
  rewrite e8, e9 in e3. pose proof (Rmult_lt_0_compat _ _ hc (Rinv_pos _ Rlt_0_2)). linarith.
Qed.

(** * 2. Directions of vectors *)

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

  (** If [‖w(t) - ŵ ln t‖ ≤ A ln ln t + C] for [t > T] and [ŵ ≠ 0],
      then [w(t)/‖w(t)‖ → ŵ/‖ŵ‖]. *)
  Theorem direction_of_loglog_residual (w : nat -> fvec (R := R) d) (wh : fvec (R := R) d)
    (hwh : 0 < nrm wh) (A C : R) (T : nat)
    (hC : forall t : nat, (T < t)%nat ->
          nrm (w t - scalar (ln (INR t)) wh) ≤ A * ln (ln (INR t)) + C)
    (eps : R) (he : 0 < eps)
    : merely {T' : nat & forall t, (T' <= t)%nat ->
        nrm (scalar (/ nrm (w t)) (w t) - scalar (/ nrm wh) wh) < eps}.
  Proof.
    set (n := nrm wh) in *. set (c := eps * n / (2 * (2 + eps))).
    assert (e20 : 0 < 2 + eps) by (pose proof Rlt_0_2; linarith).
    assert (c0 : 0 < c)
      by (apply Rmult_lt_0_compat; [exact (Rmult_lt_0_compat _ _ he hwh)
          | exact (Rinv_pos _ (Rmult_lt_0_compat _ _ Rlt_0_2 e20))]).
    destruct (ln_le_lin A C c c0) as [L0 [L01 hL0]].
    pose proof (archimedes (exp L0)) as hm. strip_truncations. destruct hm as [m hm].
    apply tr. exists (m + S T)%nat. intros t ht.
    pose proof (Rlt_le_trans _ _ _ hm (INR_le _ _ (leq_trans (leq_add_r m (S T)) ht))) as hT.
    pose proof (ln_increasing _ _ (exp_pos L0) hT) as hl. rewrite ln_exp in hl.
    assert (tT : (T < t)%nat) by exact (leq_trans (leq_add_l (S T) m) ht).
    set (L := ln (INR t)) in *. set (x := w t). set (y := scalar L wh).
    pose proof (hC t tT) as hr. change (nrm (x - y) ≤ A * ln L + C) in hr.
    pose proof (hL0 L (Rlt_le_incl _ _ hl)) as hr2.
    assert (L1 : 0 < L) by (pose proof Rlt_0_1; linarith).
    assert (ny : nrm y = L * n)
      by (unfold y; rewrite (inner_norm_scalar dot L wh), (Rabs_pos_eq L (Rlt_le_incl _ _ L1));
          reflexivity).
    pose proof (fst (Rabs_le_bounds _ _ (norm_sub_abs_le x y))) as lo. rewrite ny in lo.
    set (r := nrm (x - y)) in *.
    pose proof (inner_norm_nonneg dot (x - y)) as r0. change (0 ≤ r) in r0.
    set (P := L * n) in *. set (nx := nrm x).
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ e20) (Rle_trans _ _ _ hr hr2)) as rc.
    assert (e3 : 2 * ((2 + eps) * (c * L)) = eps * P)
      by (unfold c, P; field_paths;
          split; [exact (Rlt_Req_neq' _ e20) | exact (Rlt_Req_neq' _ Rlt_0_2)]).
    assert (e4 : (2 + eps) * r = 2 * r + eps * r) by ring_paths.
    change (- r ≤ nx - P) in lo.
    assert (lo' : P - r ≤ nx) by linarith.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ he) lo') as ex.
    assert (e5 : eps * (P - r) = eps * P - eps * r) by ring_paths.
    pose proof (Rmult_lt_0_compat _ _ he (Rmult_lt_0_compat _ _ L1 hwh)) as eP. fold P in eP.
    pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ he) r0) as er.
    assert (k : 2 * r < eps * nx) by linarith.
    assert (x0 : 0 < nx).
    { apply (Rmult_lt_reg_l eps); [exact he|].
      assert (z : eps * 0 = 0) by ring_paths. linarith. }
    assert (y0 : 0 < nrm y) by (rewrite ny; exact (Rmult_lt_0_compat _ _ L1 hwh)).
    pose proof (unit_sub_le x y x0 y0) as u. unfold y in u at 2 3.
    rewrite (unit_scalar L L1 wh hwh) in u. fold n in u.
    change (nx * nrm (scalar (/ nx) x - scalar (/ n) wh) ≤ 2 * r) in u.
    apply (Rmult_lt_reg_l nx); [exact x0|].
    assert (sym : nx * eps = eps * nx) by ring_paths. linarith.
  Qed.

  (** If [‖w(t) - ŵ ln t‖ ≤ C] for [t ≥ 1] and [ŵ ≠ 0], then
      [w(t)/‖w(t)‖ → ŵ/‖ŵ‖]. *)
  Theorem direction_of_bounded_residual (w : nat -> fvec (R := R) d) (wh : fvec (R := R) d)
    (hwh : 0 < nrm wh) (C : R)
    (hC : forall t : nat, (1 <= t)%nat -> nrm (w t - scalar (ln (INR t)) wh) ≤ C)
    (eps : R) (he : 0 < eps)
    : merely {T : nat & forall t, (T <= t)%nat ->
        nrm (scalar (/ nrm (w t)) (w t) - scalar (/ nrm wh) wh) < eps}.
  Proof.
    refine (direction_of_loglog_residual w wh hwh 0 C 0 _ eps he).
    intros t ht.
    assert (e : 0 * ln (ln (INR t)) + C = C) by ring_paths.
    rewrite e. exact (hC t ht).
  Qed.

End Unit.
