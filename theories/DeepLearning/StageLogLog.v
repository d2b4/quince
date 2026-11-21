(** Theorem 3 of Soudry et al., its residual, for every linearly
    separable dataset: the gradient-descent iterates are
    [w(t) = ŵ ln t + ρ(t)] (eq. 3) with [‖ρ(t)‖ ≤ A ln ln t + C] past a
    threshold, [ŵ] the max-margin vector of the whole dataset, the
    first stage's [ŵ₀] (DeepLearning/MaxMarginStages'
    [st_wh_max_margin] at stage [0], whose points are [X] by
    [stage_pts_init]).

    With [M = Ms' + 1] stages, Theorem 13 (DeepLearning
    StageDecomposition's [theorem13]) gives
    [w(t) - ŵ₀ ln t = ρ₁₃(t) + Σ_{m<Ms'} ŵ_{m+1} ln∘ᵐ⁺² t]
    ([rho3_eq]), and where the levels [ln∘ʳ t, r ≤ M], are at least
    [1], [0 ≤ ln∘ᵐ⁺² t ≤ ln ln t] (Analysis/IteratedLog's
    [iter_ln_level_le]; [iter_ln_le_lnln]), so the sum is at most
    [(Σ_m ‖ŵ_{m+1}‖) ln ln t] ([later_le]). This holds past
    StageDecomposition's [t_thr] ([theorem3_loglog]), and at the least
    stopping stage of any nonempty dataset ([theorem3_loglog_stop]).

    The paper states [‖ρ(t)‖ = O(log log t)] for step
    [η < 2β⁻¹σ_max⁻²(X)] and a [β]-smooth loss with an exponential tail;
    here, as in StageDecomposition, the step is [1/L] for a nonnegative
    [L]-smooth risk and the tail is DeepLearning/StageResInner's
    hypotheses on [ℓ']. The paper's limit of [w(t)/‖w(t)‖] is a
    separate map row.

    The stages are built by [mm_stage], which assumes excluded middle
    and countable choice.

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7, Theorem 3 (eq. 3, p. 4), proved for every
    dataset through Theorem 13 in Appendix C (pp. 26-27).

    Contents:
    1. The later stages
    2. Theorem 3's residual
    3. Examples

    Layer: DeepLearning.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Spaces.Nat.Core ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import FinSets Notations RangeSum Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.LinearAlgebra Require Import EuclideanNorm.
From Quince.LinearAlgebra Require Import VectorRangeSum.
From Quince.Topology Require Import InnerNorm.
From Quince.Analysis Require Import Exp Ln IteratedLog.
From Quince.Optimization Require Import Smooth GradientDescent.
From Quince.DeepLearning Require Import LogisticSeparable LossRisk MaxMarginStages
  StageResidual StageDecomposition.

Local Open Scope hierarchy_scope.

(** * 1. The later stages *)

(** [0 ≤ ln∘ᵐ⁺² t ≤ ln ln t] where the levels [r ≤ m + 2] are at
    least [1]. *)
Lemma iter_ln_le_lnln `{lem : ExcludedMiddle} `{ua : Univalence} (m : nat) (t : R)
  (hx : forall r, (r <= S (S m))%nat -> 1 ≤ iter_ln r t)
  : (0 ≤ iter_ln (S (S m)) t) * (iter_ln (S (S m)) t ≤ ln (ln t)).
Proof.
  split.
  - pose proof (hx _ (leq_refl _)) as a. pose proof Rlt_0_1. linarith.
  - refine (iter_ln_level_le t 2 m _). intros j hj.
    pose proof (hx j (leq_succ_l hj)) as a. pose proof Rlt_0_1. linarith.
Qed.

(** * 2. Theorem 3's residual *)

Section Theorem3.

  Context `{HasTrChoice 0 nat} {d N : nat} (X : Fin N -> fvec (R := R) d) (sep : IsSeparable X)
    (eta : R) (heta : 0 < eta) (Ms : nat) (M mup mum delta : R) (hmup : 0 < mup) (hmum : 0 < mum)
    (hM0 : 0 ≤ M) (hdelta0 : 0 < delta) (dl : R -> R) (up um : R) (hneg : forall u, dl u < 0)
    (hupM : up ≤ M) (humM : um ≤ M) (hdelta : forall u, u ≤ M -> delta ≤ - dl u) (L : R)
    (w0 : fvec (R := R) d) (hL0 : 0 < L) (f : fvec (R := R) d -> R)
    (hf : IsSmoothVec L f (loss_grad X dl)) (f0 : forall v, 0 ≤ f v).

  #[local] Existing Instance isinnerproduct_dot.

  Local Notation vec := (fvec (R := R) d).
  Local Notation nrm := (inner_norm (V := vec) dot).
  Local Notation wh m := (st_wh X (mm_stage X sep m)).
  Local Notation w := (gd_iter L (loss_grad X dl) w0).

  (** Eq. 3's residual. *)
  Definition rho3 `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : nat) : vec := w t - scalar (ln (INR t)) (wh 0%nat).

  (** The later stages' terms, [Σ_{m<Ms} ŵ_{m+1} ln∘ᵐ⁺² t]. *)
  Definition later `{lem : ExcludedMiddle} `{ua : Univalence} (t : R) : vec
    := sum_range (fun m => scalar (iter_ln (S (S m)) t) (wh (S m))) Ms.

  (** Their coefficient, [Σ_{m<Ms} ‖ŵ_{m+1}‖]. *)
  Definition later_coef `{lem : ExcludedMiddle} `{ua : Univalence}
      : R := sum_range (fun m => nrm (wh (S m))) Ms.

  (** [w(t) - ŵ₀ ln t = ρ₁₃(t) + Σ_{m<Ms} ŵ_{m+1} ln∘ᵐ⁺² t]. *)
  Lemma rho3_eq `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : nat) : rho3 t = rho X sep (S Ms) dl L w0 t + later (INR t).
  Proof.
    apply path_forall; intro j.
    change (w t j + - (ln (INR t) * wh 0%nat j)
            = (w t j + - sum_range (fun m => scalar (iter_ln (S m) (INR t)) (wh m)) (S Ms) j)
              + later (INR t) j).
    unfold later. rewrite !vec_sum_range_at. rewrite sum_range_shift.
    change (w t j + - (ln (INR t) * wh 0%nat j)
            = (w t j + - (ln (INR t) * wh 0%nat j
                          + sum_range (fun i => iter_ln (S (S i)) (INR t) * wh (S i) j) Ms))
              + sum_range (fun i => iter_ln (S (S i)) (INR t) * wh (S i) j) Ms).
    cring_paths.
  Qed.

  (** [‖Σ_{m<Ms} ŵ_{m+1} ln∘ᵐ⁺² t‖ ≤ (Σ_m ‖ŵ_{m+1}‖) ln ln t] where
      the levels are at least [1]. *)
  Lemma later_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : R) (hx : forall r, (r <= S Ms)%nat -> 1 ≤ iter_ln r t)
    : nrm (later t) ≤ later_coef * ln (ln t).
  Proof.
    refine (Rle_trans _ _ _ (nrm_sum_range _ _) _).
    refine (Rle_trans _ (sum_range (fun m => ln (ln t) * nrm (wh (S m))) Ms) _ _ _).
    - apply sum_range_le. intros m hm.
      destruct (iter_ln_le_lnln m t (fun r hr => hx r (leq_trans hr (leq_succ hm)))) as [a b].
      rewrite inner_norm_scalar, (Rabs_pos_eq _ a); [|exact isinnerproduct_dot].
      exact (Rmult_le_compat_r _ _ _ (inner_norm_nonneg dot _) b).
    - rewrite <- sum_range_mult_l. unfold later_coef.
      rewrite (Rmult_comm (ln (ln t))). apply Rle_refl.
  Qed.

  (** Theorem 3's residual (eq. 3): past StageDecomposition's
      threshold, [‖w(t) - ŵ₀ ln t‖ ≤ (Σ_m ‖ŵ_{m+1}‖) ln ln t + C]. *)
  Theorem theorem3_loglog `{lem : ExcludedMiddle} `{ua : Univalence}
      (htp : forall u, up < u -> - dl u ≤ (1 + exp (- (mup * u))) * exp (- u))
      (htm : forall u, um < u -> (1 - exp (- (mum * u))) * exp (- u) ≤ - dl u)
      (hMm : exp (- (mum * M)) ≤ / 2) (hM : st_K X (mm_stage X sep (S Ms)) = 0%nat) (hL : / L = eta)
    : {C : R & forall t, (t_thr X sep eta heta (S Ms) M mup mum delta < t)%nat ->
                         nrm (rho3 t) ≤ later_coef * ln (ln (INR t)) + C}.
  Proof.
    destruct (theorem13 X sep eta heta (S Ms) M mup mum delta hmup hmum hM0 hdelta0 dl up um hneg
                hupM humM hdelta L w0 hL0 f hf f0 htp htm hMm hM hL) as [C hC].
    exists C. intros t ht.
    assert (lv : forall r, (r <= S Ms)%nat -> 1 ≤ iter_ln r (INR t)).
    { intros r hr.
      pose proof (levels_thr X sep eta heta (S Ms) M mup mum delta hmup hmum hM0 hdelta0) as l0.
      refine (Rle_trans _ _ _ (l0 r hr) _).
      exact (iter_ln_mono (S Ms) _ _ l0 (INR_le _ _ (leq_succ_l ht)) r hr). }
    rewrite rho3_eq. refine (Rle_trans _ _ _ (inner_norm_triangle dot _ _) _).
    pose proof (hC t) as a. pose proof (later_le _ lv) as b. linarith.
  Qed.

End Theorem3.

Section Theorem3Stop.

  Context `{HasTrChoice 0 nat} {d N : nat} (X : Fin (S N) -> fvec (R := R) d)
    (sep : IsSeparable X) (eta : R) (heta : 0 < eta) (M mup mum delta : R) (hmup : 0 < mup)
    (hmum : 0 < mum) (hM0 : 0 ≤ M) (hdelta0 : 0 < delta) (dl : R -> R) (up um : R)
    (hneg : forall u, dl u < 0) (hupM : up ≤ M) (humM : um ≤ M)
    (hdelta : forall u, u ≤ M -> delta ≤ - dl u) (L : R) (w0 : fvec (R := R) d) (hL0 : 0 < L)
    (f : fvec (R := R) d -> R) (hf : IsSmoothVec L f (loss_grad X dl)) (f0 : forall v, 0 ≤ f v).

  (** Theorem 3's residual for every nonempty separable dataset:
      [‖w(t) - ŵ ln t‖ ≤ A ln ln t + C] for [t > T]. The least stopping
      stage (MaxMarginStages' [stop_stage]) is not [0], as stage [0]
      has [N + 1] points. *)
  Theorem theorem3_loglog_stop `{lem : ExcludedMiddle} `{ua : Univalence}
      (htp : forall u, up < u -> - dl u ≤ (1 + exp (- (mup * u))) * exp (- u))
      (htm : forall u, um < u -> (1 - exp (- (mum * u))) * exp (- u) ≤ - dl u)
      (hMm : exp (- (mum * M)) ≤ / 2) (hL : / L = eta)
    : {A : R & {C : R & {T : nat & forall t, (T < t)%nat ->
        inner_norm dot (rho3 X sep dl L w0 t) ≤ A * ln (ln (INR t)) + C}}}.
  Proof.
    destruct (stop_stage X sep) as [Ms [[_ hst] _]].
    destruct Ms as [|Ms].
    - destruct (neq_nat_zero_succ N hst^).
    - destruct (theorem3_loglog X sep eta heta Ms M mup mum delta hmup hmum hM0 hdelta0 dl up um
                  hneg hupM humM hdelta L w0 hL0 f hf f0 htp htm hMm hst hL) as [C hC].
      exact (later_coef X sep Ms; (C; (_; hC))).
  Qed.

End Theorem3Stop.

(** * 3. Examples *)

Section Examples.

  Context `{HasTrChoice 0 nat} {d N : nat}
    (X : Fin N -> fvec (R := R) d) (sep : IsSeparable X).

  (** With one stage there are no later terms. *)
  Example later_one_stage `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : R) : later X sep 0 t = 0 := idpath.

  Example later_coef_one_stage `{lem : ExcludedMiddle} `{ua : Univalence}
      : later_coef X sep 0 = 0 := idpath.

End Examples.
