(** The logistic loss as an instance of the general-loss theorems.
    The loss [ℓ(u) = ln (1 + e⁻ᵘ)] (DeepLearning LogisticSeparable) has
    [ℓ' = -σ(-u)], [1/4]-Lipschitz (DeepLearning LogisticSmooth), and
    with [x = e⁻ᵘ], [σ(-u) = x / (1 + x)] ([logistic_neg_exp]), so
    [(1 - x) x ≤ σ(-u) ≤ (1 + x) x]: a tight exponential tail with
    [μ₊ = μ₋ = 1] at every [u] ([dlog_upper], [dlog_lower]). Since [σ]
    increases ([logistic_mono]), [-ℓ'] is at least [σ(-M)] below [M].

    So Lemma 1 holds at the logistic loss ([gd_grad_small],
    [gd_loss_to_zero], [gd_margins_diverge], [gd_norm_diverges]), from
    DeepLearning LossDescent; Theorem 9 ([logistic_residual_bounded],
    [logistic_direction]), from DeepLearning TailResidual; and Theorem 3
    for every separable dataset ([logistic_theorem3_residual],
    [logistic_theorem3_direction]), from DeepLearning StageLogLog and
    StageDirection, whose hypotheses on the loss this file discharges.

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7: Lemma 1, Theorem 3 (p. 4), Theorem 9
    (p. 15), Assumption 3, at the logistic loss.

    Contents:
    1. The logistic loss meets the hypotheses
    2. Lemma 1
    3. Theorem 9
    4. Theorem 3

    Layer: DeepLearning.
    Dependencies: DeepLearning Sigmoidal, LogisticSeparable,
    LogisticSmooth, LossRisk, LossDescent, MaxMargin, MaxMarginStages,
    TailResidual, StageLogLog, StageDirection; Optimization Smooth,
    GradientDescent; Topology InnerNorm; Analysis Derivatives, Sqrt, Exp,
    Ln; LinearAlgebra DotProduct, EuclideanNorm, InnerProduct; Algebra
    Module, FreeModule, FreeModuleRec; Reals Axioms, Derived, Ring,
    Order, Inequalities, Abs, Archimedean; Numbers Linarith; Hierarchy
    FinSets, Operations, Notations, Orders, Projective; HoTT Basics,
    Types, ExcludedMiddle, Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Orders Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule FreeModuleRec.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm InnerProduct.
From Quince.Analysis Require Import Derivatives Sqrt Exp Ln.
From Quince.Topology Require Import InnerNorm.
From Quince.Optimization Require Import Smooth GradientDescent.
From Quince.DeepLearning Require Import Sigmoidal LogisticSeparable LogisticSmooth LossRisk
  LossDescent MaxMargin MaxMarginStages TailResidual StageLogLog StageDirection.

Local Open Scope hierarchy_scope.

#[local] Existing Instance isinnerproduct_dot.

Local Notation dlog := (fun u : R => - logistic (- u)).

(** * 1. The logistic loss meets the hypotheses *)

(** [σ(-u) = e^(-u) / (1 + e^(-u))]. *)
Lemma logistic_neg_exp (u : R) : logistic (- u) = exp (- u) * / (1 + exp (- u)).
Proof.
  unfold logistic. rewrite Ropp_involutive.
  pose proof (exp_pos u) as p.
  rewrite exp_Ropp. field_paths. split; apply Rlt_Req_neq'; [exact p|].
  change (0 < exp u + 1). pose proof Rlt_0_1. linarith.
Qed.

(** [σ] increases. *)
Lemma logistic_mono (a b : R) (h : a ≤ b) : logistic a ≤ logistic b.
Proof.
  unfold logistic.
  pose proof (exp_pos (- b)) as p. pose proof Rlt_0_1.
  apply Rinv_le_contravar; [linarith|].
  assert (k : - b ≤ - a) by linarith.
  pose proof (exp_le _ _ k). linarith.
Qed.

(** For [x > 0]: [(1 - x) x ≤ x / (1 + x) ≤ (1 + x) x]. *)
Lemma frac_bounds (x : R) (hx : 0 < x)
  : (x * / (1 + x) ≤ (1 + x) * x) * ((1 - x) * x ≤ x * / (1 + x)).
Proof.
  pose proof Rlt_0_1 as o1.
  assert (p1 : 0 < 1 + x) by linarith.
  pose proof (Rinv_pos _ p1) as y0.
  set (y := / (1 + x)) in *.
  assert (e : y + y * x = 1).
  { assert (e' : y * (1 + x) = 1) by (unfold y; field_paths; exact (Rlt_Req_neq' _ p1)).
    assert (e2 : y * (1 + x) = y + y * x) by ring_paths.
    rewrite <- e2. exact e'. }
  pose proof (Rmult_lt_0_compat _ _ y0 hx) as yx.
  assert (hy1 : y ≤ 1) by linarith.
  assert (hxy : x * y ≤ x * 1) by exact (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hx) hy1).
  pose proof (Rmult_lt_0_compat _ _ hx hx) as xx.
  split.
  - assert (e1 : (1 + x) * x = x * 1 + x * x) by ring_paths.
    rewrite e1. linarith.
  - assert (hl : 1 - x ≤ y).
    { assert (q : 0 ≤ (1 - y) * x).
      { apply Rmult_le_pos; [linarith | exact (Rlt_le_incl _ _ hx)]. }
      assert (e3 : (1 - y) * x = x - y * x) by ring_paths.
      rewrite e3 in q. linarith. }
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hx) hl) as m.
    assert (e4 : (1 - x) * x = x * (1 - x)) by ring_paths.
    rewrite e4. exact m.
Qed.

Lemma dlog_neg (u : R) : dlog u < 0.
Proof. pose proof (logistic_pos (- u)). cbn beta. linarith. Qed.

(** The upper tail, with [μ₊ = 1]. *)
Lemma dlog_upper (u : R) : - dlog u ≤ (1 + exp (- (1 * u))) * exp (- u).
Proof.
  cbn beta. rewrite Ropp_involutive, logistic_neg_exp.
  assert (e : 1 * u = u) by ring_paths. rewrite e.
  exact (fst (frac_bounds _ (exp_pos (- u)))).
Qed.

(** The lower tail, with [μ₋ = 1]. *)
Lemma dlog_lower (u : R) : (1 - exp (- (1 * u))) * exp (- u) ≤ - dlog u.
Proof.
  cbn beta. rewrite Ropp_involutive, logistic_neg_exp.
  assert (e : 1 * u = u) by ring_paths. rewrite e.
  exact (snd (frac_bounds _ (exp_pos (- u)))).
Qed.

(** [-ℓ'(u) ≥ σ(-M)] for [u ≤ M]. *)
Lemma dlog_below (M u : R) (h : u ≤ M) : logistic (- M) ≤ - dlog u.
Proof.
  cbn beta. rewrite Ropp_involutive. apply logistic_mono. linarith.
Qed.

Lemma dlog_sup : merely {u0 : R & {d0 : R & ((0 < d0) * (forall u, u ≤ u0 -> d0 ≤ - dlog u))%type}}.
Proof.
  apply tr. exact (0; (logistic (- 0); (logistic_pos _, fun u hu => dlog_below 0 u hu))).
Qed.

(** [ℓ] takes values below every [ε > 0]. *)
Lemma logistic_loss_small (eps : R) (he : 0 < eps) : merely {M : R & logistic_loss M < eps}.
Proof.
  apply tr. pose proof Rlt_0_2 as t2.
  assert (h2 : 0 < eps / 2) by exact (Rdiv_pos _ _ he t2).
  exists (- ln (eps / 2)).
  pose proof (logistic_loss_tail (- ln (eps / 2))) as k.
  rewrite Ropp_involutive, (exp_ln _ h2) in k.
  assert (e : eps / 2 + eps / 2 = eps) by (field_paths; exact (Rlt_Req_neq' _ t2)).
  linarith.
Qed.

Lemma dlog_lip `{ExcludedMiddle} (u v : R) : Rabs (dlog u - dlog v) ≤ / 4 * Rabs (u - v).
Proof.
  pose proof (logistic_lipschitz (- u) (- v)) as k. cbn beta.
  assert (e : - logistic (- u) - - logistic (- v) = - (logistic (- u) - logistic (- v)))
    by ring_paths.
  assert (e2 : - u - - v = - (u - v)) by ring_paths.
  rewrite e, Rabs_Ropp. rewrite e2, Rabs_Ropp in k. exact k.
Qed.

Lemma quarter_nonneg : 0 ≤ / (4 : R).
Proof. apply Rlt_le_incl, Rinv_pos. pose proof Rlt_0_1. linarith. Qed.

(** * 2. Lemma 1 *)

Section Lemma1.

  Context `{Funext} `{ExcludedMiddle} {d N : nat} (X : Fin N -> fvec (R := R) d)
    (L : R) (hL : data_sq X / 4 ≤ L) (h0 : 0 < L) (w0 : fvec (R := R) d).

  Local Notation wt t := (gd_iter L (emp_grad X) w0 t).

  Let hL' : / 4 * data_sq X ≤ L := Rle_rewrite_l (Rmult_comm _ _) hL.

  (** Lemma 1: some iterate has a gradient as small as wanted. *)
  Theorem gd_grad_small (eta : R) (he : 0 < eta)
    : merely {t : nat & dot (emp_grad X (wt t)) (emp_grad X (wt t)) < eta}.
  Proof.
    exact (loss_gd_grad_small X logistic_loss dlog (/ 4) quarter_nonneg logistic_loss_deriv
             logistic_loss_pos dlog_lip dlog_sup L hL' h0 w0 eta he).
  Qed.

  (** Lemma 1: the risk tends to [0]. *)
  Theorem gd_loss_to_zero (sep : IsSeparable X) (eps : R) (he : 0 < eps)
    : merely {T : nat & forall t, (T <= t)%nat -> emp_loss X (wt t) < eps}.
  Proof.
    exact (loss_gd_risk_to_zero X logistic_loss dlog (/ 4) quarter_nonneg logistic_loss_deriv
             logistic_loss_pos dlog_neg logistic_loss_small dlog_lip dlog_sup L hL' h0 w0
             sep eps he).
  Qed.

  (** Lemma 1 (3): every margin tends to [∞]. *)
  Theorem gd_margins_diverge (sep : IsSeparable X) (M : R)
    : merely {T : nat & forall t i, (T <= t)%nat -> M ≤ dot (X i) (wt t)}.
  Proof.
    exact (loss_gd_margins_diverge X logistic_loss dlog (/ 4) quarter_nonneg logistic_loss_deriv
             logistic_loss_pos dlog_neg logistic_loss_small dlog_lip dlog_sup L hL' h0 w0 sep M).
  Qed.

  (** Lemma 1 (2): [‖w(t)‖²] tends to [∞], given one point. *)
  Theorem gd_norm_diverges (sep : IsSeparable X) (i0 : Fin N) (M : R)
    : merely {T : nat & forall t, (T <= t)%nat -> M ≤ dot (wt t) (wt t)}.
  Proof.
    exact (loss_gd_norm_diverges X logistic_loss dlog (/ 4) quarter_nonneg logistic_loss_deriv
             logistic_loss_pos dlog_neg logistic_loss_small dlog_lip dlog_sup L hL' h0 w0
             sep i0 M).
  Qed.

End Lemma1.

(** * 3. Theorem 9 *)

Section Theorem9.

  Context `{Funext} `{ExcludedMiddle} {d N : nat} (X : Fin N -> fvec (R := R) d) (L : R)
    (w0 wh wt : fvec (R := R) d) (supp : Fin N -> Bool) (alpha : Fin N -> R)
    (hS : forall i, (supp i = true -> dot (X i) wh = 1)
                   * (supp i = false -> 1 < dot (X i) wh))
    (hKKT : wh = fvec_rec N X (kkt_mult supp alpha))
    (hwt : forall i, supp i = true -> / L * kkt_weight X wt i = alpha i)
    (hL : data_sq X / 4 ≤ L) (h0 : 0 < L) (hwh : IsMaxMargin X wh).

  Local Notation w := (gd_iter L (emp_grad X) w0).

  Let hL' : / 4 * data_sq X ≤ L := Rle_rewrite_l (Rmult_comm _ _) hL.

  (** Theorem 9 for the logistic loss: the residual
      [w(t) - ŵ ln t - w̃] is bounded. *)
  Theorem logistic_residual_bounded
    : merely {C : R & forall t : nat, (1 <= t)%nat ->
        norm sqrt (w t - (scalar (ln (INR t)) wh + wt)) ≤ C}.
  Proof.
    exact (tail_residual_bounded X logistic_loss dlog (/ 4) L w0 wh wt supp alpha 1 1 0 0
             dlog_neg Rlt_0_1 Rlt_0_1 (fun u _ => dlog_upper u) (fun u _ => dlog_lower u)
             hS hKKT hwt logistic_loss_deriv (fun u => Rlt_le_incl _ _ (logistic_loss_pos u))
             quarter_nonneg dlog_lip dlog_sup hL' h0 hwh).
  Qed.

  (** With one point, the direction [w(t)/‖w(t)‖ → ŵ/‖ŵ‖]. *)
  Theorem logistic_direction (i0 : Fin N) (eps : R) (he : 0 < eps)
    : merely {T : nat & forall t, (T <= t)%nat ->
        norm sqrt (scalar (/ norm sqrt (w t)) (w t) - scalar (/ norm sqrt wh) wh) < eps}.
  Proof.
    exact (tail_direction X logistic_loss dlog (/ 4) L w0 wh wt supp alpha 1 1 0 0
             dlog_neg Rlt_0_1 Rlt_0_1 (fun u _ => dlog_upper u) (fun u _ => dlog_lower u)
             hS hKKT hwt logistic_loss_deriv (fun u => Rlt_le_incl _ _ (logistic_loss_pos u))
             quarter_nonneg dlog_lip dlog_sup i0 hL' h0 hwh eps he).
  Qed.

End Theorem9.

(** * 4. Theorem 3 *)

(** The level [M = ln 2] of StageLogLog's hypotheses. *)
Lemma ln_two_nonneg : 0 ≤ ln 2.
Proof.
  pose proof Rlt_0_1 as o1. pose proof (ln_le 1 2 o1 ltac:(linarith)) as k.
  rewrite ln_1 in k. exact k.
Qed.

Lemma exp_neg_ln_two : exp (- (1 * ln 2)) ≤ / 2.
Proof.
  assert (e : 1 * ln 2 = ln 2) by ring_paths.
  rewrite e, exp_Ropp, (exp_ln _ Rlt_0_2). exact (Rle_refl _).
Qed.

Section Theorem3.

  Context `{Funext} `{ExcludedMiddle} `{HasTrChoice 0 nat} {d N : nat}
    (X : Fin (S N) -> fvec (R := R) d) (sep : IsSeparable X)
    (L : R) (hL : data_sq X / 4 ≤ L) (hL0 : 0 < L) (w0 : fvec (R := R) d).

  Local Notation w t := (gd_iter L (emp_grad X) w0 t).
  Local Notation wh := (st_wh X (mm_stage X sep 0)).
  Local Notation nrm := (inner_norm (dot (n := d))).

  Let hL' : / 4 * data_sq X ≤ L := Rle_rewrite_l (Rmult_comm _ _) hL.

  Let hsm : IsSmoothVec L (emp_loss X) (loss_grad X dlog)
    := loss_risk_smooth X logistic_loss dlog (/ 4) quarter_nonneg logistic_loss_deriv dlog_lip
         L hL'.

  (** Theorem 3 at the logistic loss, for every separable dataset:
      [‖w(t) - ŵ ln t‖ ≤ A ln ln t + C] past a time [T]. *)
  Theorem logistic_theorem3_residual
    : {A : R & {C : R & {T : nat & forall t, (T < t)%nat ->
        nrm (w t - scalar (ln (INR t)) wh) ≤ A * ln (ln (INR t)) + C}}}.
  Proof.
    exact (theorem3_loglog_stop X sep (/ L) (Rinv_pos _ hL0) (ln 2) 1 1 (logistic (- ln 2))
             Rlt_0_1 Rlt_0_1 ln_two_nonneg (logistic_pos _) dlog 0 0 dlog_neg
             (fun u _ => dlog_upper u) (fun u _ => dlog_lower u) ln_two_nonneg ln_two_nonneg
             exp_neg_ln_two (dlog_below (ln 2)) L w0 idpath hL0 (emp_loss X) hsm
             (emp_loss_nonneg X)).
  Qed.

  (** Theorem 3's direction at the logistic loss, for every separable
      dataset: [w(t)/‖w(t)‖ → ŵ/‖ŵ‖]. *)
  Theorem logistic_theorem3_direction (eps : R) (he : 0 < eps)
    : merely {T : nat & forall t, (T <= t)%nat ->
        nrm (scalar (/ nrm (w t)) (w t) - scalar (/ nrm wh) wh) < eps}.
  Proof.
    exact (theorem3_direction X sep (/ L) (Rinv_pos _ hL0) (ln 2) 1 1 (logistic (- ln 2))
             Rlt_0_1 Rlt_0_1 ln_two_nonneg (logistic_pos _) dlog 0 0 dlog_neg
             (fun u _ => dlog_upper u) (fun u _ => dlog_lower u) ln_two_nonneg ln_two_nonneg
             exp_neg_ln_two (dlog_below (ln 2)) L w0 idpath hL0 (emp_loss X) hsm
             (emp_loss_nonneg X) eps he).
  Qed.

End Theorem3.
