(** One increment of the residual [r(t) = w(t) - q(t)] of Soudry et
    al. (eq. 79, DeepLearning/StageResidual's [stage_res]), the step
    toward eq. 73.

    By eq. 86 ([stage_res_step]),
    [r(t+1) - r(t) = -∇L(w(t))/L - q_lin(t) - h_inc(t) - E(t)], with
    [E] eq. 82's error. The norm of [q_lin(t) = Σ_m ŵ_m / ∏_{r≤m} ln∘ʳ t]
    is at most [Σ_m ‖ŵ_m‖ / t] ([q_lin_le]), as each product is at
    least [t] once the levels [ln∘ʳ t, r ≤ M], are at least [1];
    [‖h_inc(t)‖ + ‖E(t)‖ ≤ κ₁(t)]. So
    [‖r(t+1) - r(t)‖ ≤ ‖∇L(w(t))‖/L + Σ_m ‖ŵ_m‖/t + κ₁(t)]
    ([inc_norm_le]), and with [(a + b + c)² ≤ 3(a² + b² + c²)]
    ([sq_sum3_le]),
    [κ₀(t) = ‖r(t+1) - r(t)‖² ≤ 3(‖∇L(w(t))‖²/L² + (Σ_m ‖ŵ_m‖)²/t² + κ₁(t)²)]
    ([inc_sq_le]). The paper (eqs. 70-71, for its eq. 68 form of [r])
    expands the square and drops the cross term with [∇L(w(t))] by its
    sign for large [t]; the bound by three squares needs no sign.

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7, Appendix C.2, eqs. 70-71 (p. 28) and
    eq. 73 (p. 29), and Appendix C.3, eqs. 82 and 86 (pp. 30-31).

    Contents:
    1. A square of a sum
    2. One increment
    3. Examples

    Layer: DeepLearning.
    Dependencies: DeepLearning StageResidual, StageH, StageChecks,
    MaxMarginStages, LossRisk, LogisticSeparable; Optimization
    GradientDescent; Analysis IteratedLog, IteratedLogStep; Topology
    InnerNorm; LinearAlgebra DotProduct, InnerProduct, EuclideanNorm;
    Algebra Module, FreeModule; Numbers Linarith; Reals Axioms, Derived,
    Ring, Order, Inequalities, Abs, Archimedean; Hierarchy FinSets,
    Operations, Notations, OrderedSquares, RangeSum, Projective; HoTT
    Basics, Types, Spaces.Nat.Core, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations OrderedSquares RangeSum Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct InnerProduct EuclideanNorm.
From Quince.Topology Require Import InnerNorm.
From Quince.Optimization Require Import GradientDescent.
From Quince.Analysis Require Import IteratedLog IteratedLogStep.
From Quince.DeepLearning Require Import LogisticSeparable LossRisk MaxMarginStages StageChecks StageH
  StageResidual.

Local Open Scope hierarchy_scope.

(** * 1. A square of a sum *)

(** [(a + b + c)² ≤ 3 (a² + b² + c²)]. *)
Lemma sq_sum3_le (a b c : R) : (a + b + c) * (a + b + c) ≤ 3 * (a * a + b * b + c * c).
Proof.
  pose proof (Rle_0_sqr (a - b)). pose proof (Rle_0_sqr (b - c)). pose proof (Rle_0_sqr (a - c)).
  assert (e : 3 * (a * a + b * b + c * c) - (a + b + c) * (a + b + c)
              = (a - b) * (a - b) + (b - c) * (b - c) + (a - c) * (a - c)) by ring_paths.
  linarith.
Qed.

(** * 2. One increment *)

Section Increment.

  Context `{Funext} `{ExcludedMiddle} `{HasTrChoice 0 nat} {d N : nat}
    (X : Fin N -> fvec (R := R) d) (sep : IsSeparable X) (eta : R) (heta : 0 < eta)
    (dl : R -> R) (L : R) (w0 : fvec (R := R) d) (Ms : nat) (h0 : 0 < L).

  #[local] Existing Instance isinnerproduct_dot.

  Local Notation vec := (fvec (R := R) d).
  Local Notation nrm := (inner_norm (V := vec) dot).
  Local Notation wh m := (st_wh X (mm_stage X sep m)).
  Local Notation hs := (h_stage X sep eta heta).
  Local Notation w := (gd_iter L (loss_grad X dl) w0).
  Local Notation r := (stage_res X sep eta heta dl L w0 Ms).
  Local Notation k1 := (kappa1 X sep eta heta Ms).

  (** [Σ_m ‖ŵ_m‖], which bounds [t ‖q_lin(t)‖]. *)
  Definition wh_norms : R := sum_range (fun m => nrm (wh m)) Ms.

  (** [‖q_lin(t)‖ ≤ Σ_m ‖ŵ_m‖ / t] once the levels [r ≤ Ms] at [t]
      are at least [1]. *)
  Lemma q_lin_le (t : R) (hx : forall r0, (r0 <= Ms)%nat -> 1 ≤ iter_ln r0 t)
    : nrm (q_lin X sep Ms t) ≤ wh_norms * / t.
  Proof.
    unfold q_lin. refine (Rle_trans _ _ _ (nrm_sum_range _ Ms) _).
    unfold wh_norms. rewrite (sum_range_mult_r (/ t)).
    apply sum_range_le. intros m hm.
    rewrite (inner_norm_scalar dot).
    pose proof (hx 0%nat (leq_zero_l _)) as t1. change (1 ≤ t) in t1.
    pose proof (iter_ln_prod_ge_x m t (fun r0 hr => hx r0 (leq_trans hr (leq_succ_l hm)))) as p.
    assert (pp : 0 < iter_ln_prod (S m) t) by linarith.
    pose proof (Rinv_le_contravar t _ ltac:(linarith) p) as q.
    rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ (Rinv_pos _ pp))).
    pose proof (inner_norm_nonneg dot (wh m)) as n0.
    pose proof (Rmult_le_compat_r _ _ _ n0 q) as q2.
    assert (e : / t * nrm (wh m) = nrm (wh m) * / t) by ring_paths.
    rewrite <- e. exact q2.
  Qed.

  (** [‖a - b - c - e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖e‖]. *)
  Lemma nrm_sub3_le (a b c e : vec) : nrm (a - b - c - e) ≤ nrm a + nrm b + nrm c + nrm e.
  Proof.
    pose proof (inner_norm_triangle dot (a - b - c) (- e)) as t1.
    pose proof (inner_norm_triangle dot (a - b) (- c)) as t2.
    pose proof (inner_norm_triangle dot a (- b)) as t3.
    rewrite !(inner_norm_neg dot) in t1, t2, t3. linarith.
  Qed.

  (** Eq. 86 with eq. 82:
      [‖r(t+1) - r(t)‖ ≤ ‖∇L(w(t))‖/L + Σ_m ‖ŵ_m‖/t + κ₁(t)]. *)
  Lemma inc_norm_le (t : nat) (hx : forall r0, (r0 <= Ms)%nat -> 1 ≤ iter_ln r0 (INR t))
    : nrm (r (S t) - r t)
      ≤ / L * nrm (loss_grad X dl (w t)) + wh_norms * / INR t + k1 (INR t).
  Proof.
    rewrite stage_res_step.
    refine (Rle_trans _ _ _ (nrm_sub3_le _ _ _ _) _).
    rewrite (inner_norm_scalar dot), Rabs_Ropp,
      (Rabs_pos_eq _ (Rlt_le_incl _ _ (Rinv_pos _ h0))).
    pose proof (q_lin_le (INR t) hx) as a1.
    pose proof (q_step_err X sep eta heta Ms (INR t) hx) as a2.
    pose proof (nrm_sum_range (fun m => hs m (INR t + 1) - hs m (INR t)) Ms) as a3.
    change (nrm (h_inc X sep eta heta Ms (INR t))
            ≤ sum_range (fun m => nrm (hs m (INR t + 1) - hs m (INR t))) Ms) in a3.
    unfold kappa1. linarith.
  Qed.

  (** Its square:
      [κ₀(t) ≤ 3 (‖∇L(w(t))‖²/L² + (Σ_m ‖ŵ_m‖/t)² + κ₁(t)²)]. *)
  Lemma inc_sq_le (t : nat) (hx : forall r0, (r0 <= Ms)%nat -> 1 ≤ iter_ln r0 (INR t))
    : dot (r (S t) - r t) (r (S t) - r t)
      ≤ 3 * (/ L * / L * dot (loss_grad X dl (w t)) (loss_grad X dl (w t))
             + wh_norms * wh_norms * (/ INR t * / INR t) + k1 (INR t) * k1 (INR t)).
  Proof.
    rewrite <- !(inner_norm_square dot).
    pose proof (inc_norm_le t hx) as b.
    pose proof (square_le _ _ (inner_norm_nonneg dot _) b) as b2.
    pose proof (sq_sum3_le (/ L * nrm (loss_grad X dl (w t))) (wh_norms * / INR t)
                  (k1 (INR t))) as b3.
    assert (e : 3 * (/ L * nrm (loss_grad X dl (w t)) * (/ L * nrm (loss_grad X dl (w t)))
                     + wh_norms * / INR t * (wh_norms * / INR t) + k1 (INR t) * k1 (INR t))
                = 3 * (/ L * / L * (nrm (loss_grad X dl (w t)) * nrm (loss_grad X dl (w t)))
                       + wh_norms * wh_norms * (/ INR t * / INR t)
                       + k1 (INR t) * k1 (INR t))) by ring_paths.
    rewrite e in b3. linarith.
  Qed.

End Increment.

(** * 3. Examples *)

Section Examples.

  Context `{Funext} `{ExcludedMiddle} `{HasTrChoice 0 nat} {d N : nat}
    (X : Fin N -> fvec (R := R) d) (sep : IsSeparable X).

  (** With no stages, [Σ_m ‖ŵ_m‖] is the empty sum. *)
  Example wh_norms_no_stages : wh_norms X sep 0 = 0 := idpath.

End Examples.
