(** Theorem 3 of Soudry et al., its direction, for every linearly
    separable dataset: the gradient-descent iterates satisfy
    [w(t)/‖w(t)‖ → ŵ/‖ŵ‖], with [ŵ] the max-margin vector of the whole
    dataset ([theorem3_direction]).

    The input is DeepLearning/StageLogLog's [theorem3_loglog_stop],
    [‖w(t) - ŵ ln t‖ ≤ A ln ln t + C] for [t > T]. Since
    [ln y ≤ y/k + ln k - 1] for every [k > 0] ([ln_le_sub1] at [y/k]),
    [A ln L + C ≤ c L] for every [c > 0] once [L] is large
    ([ln_le_lin]), so the residual is at most [c ln t]. The proof of
    DeepLearning/ImplicitBias's [direction_of_bounded_residual] then
    goes through with [c ln t] in place of a constant
    ([direction_of_loglog_residual]): [‖w(t)‖ ≥ ‖ŵ‖ ln t - c ln t] and
    the unit vectors differ by at most [2 c ln t / ‖w(t)‖]
    ([unit_sub_le]), less than [ε] for [c = ε‖ŵ‖ / (2(2 + ε))]. The
    first stage's [ŵ₀] is the max-margin vector of the data itself, so
    it is not [0] once there is a point ([MaxMargin.max_margin_pos]).

    The paper states the limit for step [η < 2β⁻¹σ_max⁻²(X)] and a
    [β]-smooth loss with an exponential tail; here, as in StageLogLog,
    the step is [1/L] for a nonnegative [L]-smooth risk and the tail is
    DeepLearning/StageResInner's hypotheses on [ℓ'].

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7, Theorem 3 (p. 4): the limit of
    [w(t)/‖w(t)‖], there read off eq. 3.

    Contents:
    1. A log is eventually below every line
    2. Directions from a log-log residual
    3. Theorem 3's direction

    Layer: DeepLearning.
    Dependencies: DeepLearning StageLogLog, ImplicitBias,
    MaxMarginStages, MaxMargin, LossRisk, LogisticSeparable;
    Optimization Smooth, GradientDescent; Analysis Sqrt, Exp, Ln;
    Topology InnerNorm; LinearAlgebra DotProduct, EuclideanNorm,
    InnerProduct; Algebra Module, FreeModule; Numbers Linarith; Reals
    Axioms, Derived, Ring, Order, Inequalities, Abs, AbsTriangle,
    Archimedean; Hierarchy FinSets, Operations, Notations, Orders,
    Projective; HoTT
    Basics, Types, Truncations.Core, Spaces.Nat.Core, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Orders Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle
  Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm InnerProduct.
From Quince.Analysis Require Import Sqrt Exp Ln.
From Quince.Topology Require Import InnerNorm.
From Quince.Optimization Require Import Smooth GradientDescent.
From Quince.DeepLearning Require Import LogisticSeparable LossRisk MaxMargin MaxMarginStages
  ImplicitBias StageLogLog.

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

(** * 2. Directions from a log-log residual *)

Section Direction.

  Context `{Funext} {d : nat}.

  Local Notation nrm := (inner_norm (dot (n := d))).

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

End Direction.

(** * 3. Theorem 3's direction *)

Section Theorem3Direction.

  Context `{Funext} `{ExcludedMiddle} `{HasTrChoice 0 nat} {d N : nat}
    (X : Fin (S N) -> fvec (R := R) d) (sep : IsSeparable X) (eta : R) (heta : 0 < eta)
    (M mup mum delta : R) (hmup : 0 < mup) (hmum : 0 < mum) (hM0 : 0 ≤ M) (hdelta0 : 0 < delta)
    (dl : R -> R) (up um : R) (hneg : forall u, dl u < 0)
    (htp : forall u, up < u -> - dl u ≤ (1 + exp (- (mup * u))) * exp (- u))
    (htm : forall u, um < u -> (1 - exp (- (mum * u))) * exp (- u) ≤ - dl u)
    (hupM : up ≤ M) (humM : um ≤ M) (hMm : exp (- (mum * M)) ≤ / 2)
    (hdelta : forall u, u ≤ M -> delta ≤ - dl u)
    (L : R) (w0 : fvec (R := R) d) (hL : / L = eta) (hL0 : 0 < L)
    (f : fvec (R := R) d -> R) (hf : IsSmoothVec L f (loss_grad X dl)) (f0 : forall v, 0 ≤ f v).

  Local Notation nrm := (inner_norm (dot (n := d))).
  Local Notation wh := (st_wh X (mm_stage X sep 0)).
  Local Notation w := (gd_iter L (loss_grad X dl) w0).

  (** The first stage's max-margin vector is not [0]. *)
  Lemma wh0_pos : 0 < nrm wh.
  Proof.
    rewrite inner_norm_at.
    exact (sqrt_lt_pos _ (max_margin_pos (N := S N) _ (inr tt) _
                            (st_wh_max_margin X (mm_stage X sep 0)))).
  Qed.

  (** Theorem 3's direction for every nonempty separable dataset:
      [w(t)/‖w(t)‖ → ŵ/‖ŵ‖]. *)
  Theorem theorem3_direction (eps : R) (he : 0 < eps)
    : merely {T : nat & forall t, (T <= t)%nat ->
        nrm (scalar (/ nrm (w t)) (w t) - scalar (/ nrm wh) wh) < eps}.
  Proof.
    destruct (theorem3_loglog_stop X sep eta heta M mup mum delta hmup hmum hM0 hdelta0 dl up um
                hneg htp htm hupM humM hMm hdelta L w0 hL hL0 f hf f0) as [A [C [T hT]]].
    exact (direction_of_loglog_residual w wh wh0_pos A C T hT eps he).
  Qed.

End Theorem3Direction.
