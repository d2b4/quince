(** Lemma 14 of Soudry et al.: past a threshold, the residual
    [r(t) = w(t) - q(t)] of gradient descent against the stages'
    iterated-logarithm path satisfies
    [⟨r(t+1) - r(t), r(t)⟩ ≤ κ₁(t) ‖r(t)‖ + κ₂(t)] (eq. 74), with
    [κ₁] and [κ₂] summable.

    - [κ₂]'s partial sums along [a + 1, a + 2, …] are at most the sum
      over the stages and points of DeepLearning/StageSuppSeries's
      [supp_series_bound] on [S_m] and DeepLearning/StagePlusSeries's
      [plus_series_bound] on [S_m⁺] ([kappa2_series]);
    - at every integer [t ≥ t₀], for any integer [t₀] above
      DeepLearning/StageGradLarge's tower [exp∘^{Ms+1}(a)], eq. 74
      holds ([res_inner_le]), from DeepLearning/StageResidual's
      [stage_res_inner_le] and [grad_part_le_large];
    - [κ₁(τ) ≥ 0] for [τ > 0] and [κ₂(τ) ≥ 0] where the levels are
      at least [1] ([kappa1_nonneg], [kappa2_nonneg]), as
      DeepLearning/ResidualSequence's [residual_sq_le_kappa] asks;
    - the partial sums of [κ₁] and [κ₂] from [t₀] are bounded
      ([kappa1_from], [kappa2_from]), by
      DeepLearning/StageResidual's [kappa1_series] and by
      [kappa2_series].

    The paper states Lemma 14 with [κ₁, κ₂ ∈ L¹]; here [κ₁, κ₂] are
    explicit, and summability is bounded partial sums over the
    integers past [t₀].

    The stages are built by [mm_stage], which assumes excluded middle
    and countable choice.

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7, Lemma 14 (eq. 74, p. 29) and its proof
    (Appendix C.3, pp. 30-38).

    Contents:
    1. [κ₂] summable
    2. Lemma 14
    3. Examples

    Layer: DeepLearning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Notations RangeSum Projective.
From Quince.Reals Require Import Axioms Derived Order Inequalities Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule.
From Quince.Combinatorics Require Import ListSum FiniteSumRing.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Topology Require Import InnerNorm.
From Quince.Analysis Require Import Exp IteratedLog IteratedLogStep.
From Quince.DeepLearning Require Import LogisticSeparable MaxMarginStages StageBlocks StageMargins
  StageChecks StageH StageQPoint StageResidual StageGradSplit StageGradBound StageGradLarge StageSuppSeries
  StagePlusSeries.

Local Open Scope hierarchy_scope.

(** * 1. [κ₂] summable *)

Section Kappa2.

  Context `{Funext} `{HasTrChoice 0 nat} {d N : nat}
    (X : Fin N -> fvec (R := R) d) (sep : IsSeparable X) (eta : R) (heta : 0 < eta)
    (Ms : nat) (mup mum : R) (hmup : 0 < mup) (hmum : 0 < mum).

  Local Notation S_ m := (stage_supp X sep m).
  Local Notation P_ m := (stage_plus X sep m).

  (** [η Σ_m [Σ_{S_m} supp_series_bound + Σ_{S_m⁺} plus_series_bound]]. *)
  Definition kappa2_series_bound `{lem : ExcludedMiddle} `{ua : Univalence} (a : R) : R
    := eta * (sum_range (fun m => sum_fin N (fun i =>
                 if S_ m i then supp_series_bound X sep eta heta Ms mup mum m i a else 0)) Ms
              + sum_range (fun m => sum_fin N (fun i =>
                  if P_ m i then plus_series_bound X sep eta heta Ms m i a else 0)) Ms).

  #[local] Existing Instance isinnerproduct_dot.

  Local Notation nrm := (inner_norm (V := fvec (R := R) d) dot).

  (** [κ₁(τ) ≥ 0] for [τ > 0]. *)
  Lemma kappa1_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : R) (ht : 0 < t) : 0 ≤ kappa1 X sep eta heta Ms t.
  Proof.
    unfold kappa1.
    assert (q0 : 0 ≤ q_const X sep Ms).
    { apply sum_range_nonneg. intros m _.
      exact (Rmult_le_pos _ _ (step_const_nonneg _) (inner_norm_nonneg dot _)). }
    assert (t2 : 0 ≤ / (t * t)) by exact (Rlt_le_incl _ _ (Rinv_pos _ (Rmult_lt_0_compat _ _ ht ht))).
    assert (h0 : 0 ≤ sum_range (fun m => nrm (h_stage X sep eta heta m (t + 1)
                                                - h_stage X sep eta heta m t)) Ms).
    { apply sum_range_nonneg. intros m _. exact (inner_norm_nonneg dot _). }
    pose proof (Rmult_le_pos _ _ q0 t2). linarith.
  Qed.

  (** [κ₂(τ) ≥ 0] where the levels [r ≤ Ms] are at least [1]. *)
  Lemma kappa2_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : R) (hx : forall r, (r <= Ms)%nat -> 1 ≤ iter_ln r t)
    : 0 ≤ kappa2 X sep eta heta Ms mup mum t.
  Proof.
    unfold kappa2.
    apply Rmult_le_pos; [exact (Rlt_le_incl _ _ heta) |].
    assert (a1 : 0 ≤ sum_range (fun m => sum_fin N (fun i =>
                   if S_ m i then supp_bound X sep eta heta Ms mup mum m i t else 0)) Ms).
    { apply sum_range_nonneg. intros m hm. apply sum_fin_nonneg. intro i.
      destruct (S_ m i); [| exact (Rle_refl 0)].
      unfold supp_bound.
      apply Rmult_le_pos.
      - exact (snd (k_point_nonneg X sep eta heta mup mum hmup hmum m i t
                      (fun r hr => hx r (leq_trans hr (leq_succ_l hm))))).
      - pose proof (Rle_0_sqr (s_point X sep eta heta Ms m i t)) as p1.
        pose proof (Rle_0_sqr (3 * (d_point X sep eta heta Ms mup mum i t
                                    + c_point X sep eta heta Ms m i t))) as p2.
        linarith. }
    assert (a2 : 0 ≤ sum_range (fun m => sum_fin N (fun i =>
                   if P_ m i then 2 * exp (- dot (X i) (q_stage X sep eta heta Ms t)) else 0)) Ms).
    { apply sum_range_nonneg. intros m _. apply sum_fin_nonneg. intro i.
      destruct (P_ m i); [| exact (Rle_refl 0)].
      exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ Rlt_0_2) (Rlt_le_incl _ _ (exp_pos _))). }
    linarith.
  Qed.

  (** Along [a + 1, a + 2, …] from [a] with its levels [r ≤ Ms + 1] at
      least [1], the partial sums of [κ₂] are at most
      [kappa2_series_bound]. *)
  Theorem kappa2_series `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : R) (ha : forall r, (r <= S Ms)%nat -> 1 ≤ iter_ln r a) (T : nat)
    : sum_range (fun t => kappa2 X sep eta heta Ms mup mum (a + INR (S t))) T
      ≤ kappa2_series_bound a.
  Proof.
    unfold kappa2, kappa2_series_bound.
    rewrite <- sum_range_mult_l.
    apply Rmult_le_compat_l; [exact (Rlt_le_incl _ _ heta) |].
    rewrite sum_range_plus. apply Rplus_le_compat.
    - rewrite (sum_range_swap (fun m t => sum_fin N (fun i =>
                 if S_ m i then supp_bound X sep eta heta Ms mup mum m i (a + INR (S t)) else 0))
                 Ms T).
      apply sum_range_le. intros m hm. rewrite sum_range_fin_swap.
      apply sum_fin_le. intro i.
      recall (S_ m i) as b eqn:e. rewrite e. destruct b.
      + exact (supp_series X sep eta heta Ms mup mum hmup hmum m hm i e a
                 (fun r hr => ha r (leq_succ_r hr)) T).
      + rewrite sum_range_zeros; [exact (Rle_refl 0) | intros; reflexivity].
    - rewrite (sum_range_swap (fun m t => sum_fin N (fun i =>
                 if P_ m i then 2 * exp (- dot (X i) (q_stage X sep eta heta Ms (a + INR (S t))))
                 else 0))
                 Ms T).
      apply sum_range_le. intros m hm. rewrite sum_range_fin_swap.
      apply sum_fin_le. intro i.
      recall (P_ m i) as b eqn:e. rewrite e. destruct b.
      + exact (plus_series X sep eta heta Ms m hm i e a ha T).
      + rewrite sum_range_zeros; [exact (Rle_refl 0) | intros; reflexivity].
  Qed.

End Kappa2.

(** * 2. Lemma 14 *)

Section Lemma14.

  Context `{Funext} `{HasTrChoice 0 nat} {d N : nat} (X : Fin N -> fvec (R := R) d) (sep : IsSeparable X)
    (eta : R) (heta : 0 < eta) (Ms : nat) (M mup mum delta : R) (hmup : 0 < mup) (hmum : 0 < mum)
    (hM0 : 0 ≤ M) (hdelta0 : 0 < delta) (dl : R -> R) (up um : R) (hneg : forall u, dl u < 0)
    (hupM : up ≤ M) (humM : um ≤ M) (hdelta : forall u, u ≤ M -> delta ≤ - dl u) (L : R)
    (w0 : fvec (R := R) d) (t0 : nat).

  Local Notation nrm := (inner_norm (V := fvec (R := R) d) dot).
  Local Notation r := (stage_res X sep eta heta dl L w0 Ms).
  Local Notation k1 := (kappa1 X sep eta heta Ms).
  Local Notation k2 := (kappa2 X sep eta heta Ms mup mum).

  Lemma levels_t0 `{lem : ExcludedMiddle} `{ua : Univalence}
      (h0 : nat_iter (S Ms) exp (grad_level X sep eta heta Ms M mup mum delta) ≤ INR t0)
      (r0 : nat) (hr : (r0 <= S Ms)%nat) : 1 ≤ iter_ln r0 (INR t0).
  Proof. exact (levels_ge_1 X sep eta heta Ms M mup mum delta hmup hmum hM0 hdelta0 _ h0 r0 hr). Qed.

  (** Eq. 74 at every integer [t ≥ t₀]. *)
  Theorem res_inner_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (htp : forall u, up < u -> - dl u ≤ (1 + exp (- (mup * u))) * exp (- u))
      (htm : forall u, um < u -> (1 - exp (- (mum * u))) * exp (- u) ≤ - dl u)
      (hMm : exp (- (mum * M)) ≤ / 2) (hM : st_K X (mm_stage X sep Ms) = 0%nat) (hL : / L = eta)
      (h0 : nat_iter (S Ms) exp (grad_level X sep eta heta Ms M mup mum delta) ≤ INR t0)
      (t : nat) (ht : (t0 <= t)%nat)
    : dot (r (S t) - r t) (r t) ≤ k1 (INR t) * nrm (r t) + k2 (INR t).
  Proof.
    assert (ht' : nat_iter (S Ms) exp (grad_level X sep eta heta Ms M mup mum delta) ≤ INR t)
      by exact (Rle_trans _ _ _ h0 (INR_le _ _ ht)).
    pose proof (stage_res_inner_le X sep eta heta dl L w0 Ms t
                  (fun r0 hr => levels_ge_1 X sep eta heta Ms M mup mum delta hmup hmum hM0 hdelta0
                                  _ ht' r0 (leq_succ_r hr))) as a1.
    pose proof (grad_part_le_large X sep eta heta Ms M mup mum delta hmup hmum hM0 hdelta0
                  dl up um hneg hupM humM hdelta htp htm hMm L w0 t hM hL ht') as a2.
    linarith.
  Qed.

  (** The partial sums of [κ₁] over [t₀ + 1, t₀ + 2, …]. *)
  Theorem kappa1_from `{lem : ExcludedMiddle} `{ua : Univalence}
      (h0 : nat_iter (S Ms) exp (grad_level X sep eta heta Ms M mup mum delta) ≤ INR t0) (T : nat)
    : sum_range (fun t => k1 (INR (t0 + S t))) T
      ≤ q_const X sep Ms * / INR t0
        + sum_range (fun m => sum_range (fun j => INR (m - j) * nrm (w_check X sep eta heta m j)) m
                              * / iter_ln m (INR t0)) Ms.
  Proof.
    refine (Rle_trans _ _ _ (sum_range_le _ (fun t => k1 (INR t0 + INR (S t))) T
                               (fun t _ => Rle_of_eq _ _ (ap k1 (INR_add t0 (S t))))) _).
    exact (kappa1_series X sep eta heta Ms (INR t0) (fun r0 hr => (levels_t0 h0) r0 (leq_succ_r hr)) T).
  Qed.

  (** The partial sums of [κ₂] over [t₀ + 1, t₀ + 2, …]. *)
  Theorem kappa2_from `{lem : ExcludedMiddle} `{ua : Univalence}
      (h0 : nat_iter (S Ms) exp (grad_level X sep eta heta Ms M mup mum delta) ≤ INR t0) (T : nat)
    : sum_range (fun t => k2 (INR (t0 + S t))) T
      ≤ kappa2_series_bound X sep eta heta Ms mup mum (INR t0).
  Proof.
    refine (Rle_trans _ _ _ (sum_range_le _ (fun t => k2 (INR t0 + INR (S t))) T
                               (fun t _ => Rle_of_eq _ _ (ap k2 (INR_add t0 (S t))))) _).
    exact (kappa2_series X sep eta heta Ms mup mum hmup hmum (INR t0) (levels_t0 h0) T).
  Qed.

End Lemma14.

(** * 3. Examples *)

Section Examples.

  Context `{Funext} `{HasTrChoice 0 nat} {d N : nat}
    (X : Fin N -> fvec (R := R) d) (sep : IsSeparable X) (eta : R) (heta : 0 < eta).

  (** With no stages, [κ₂]'s bound is [η (0 + 0)]. *)
  Example kappa2_series_bound_no_stages `{lem : ExcludedMiddle} `{ua : Univalence} (mup mum a : R)
    : kappa2_series_bound X sep eta heta 0 mup mum a = eta * (0 + 0) := idpath.

End Examples.
