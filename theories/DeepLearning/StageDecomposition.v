(** Theorem 13 of Soudry et al.: for every linearly separable dataset,
    the gradient-descent iterates are
    [w(t) = Σ_{m<M} ŵ_m ln∘ᵐ⁺¹ t + ρ(t)] (eq. 62) with [ρ] bounded,
    [ŵ_m] the max-margin vectors of the stages (DeepLearning
    MaxMarginStages) up to a stopping stage [M].

    The residual [r(t) = w(t) - q(t)] (eq. 79, DeepLearning
    StageResidual's [stage_res]) is bounded past an integer [t₀] above
    DeepLearning/StageGradLarge's tower ([ceil_nat], so no truncation):
    DeepLearning/ResidualSequence's [residual_bounded_kappa] (Appendix C.2,
    eqs. 69 and 73-76) takes [κ₀] summable from DeepLearning
    StageKappa0's [kappa0_from] (eq. 73), Lemma 14 (eq. 74) from
    DeepLearning/StageResInner's [res_inner_le], and [κ₁, κ₂] summable
    from its [kappa1_from] and [kappa2_from] ([res_bounded_from]).
    Then [ρ(t) = r(t) + Σ_m h_m(t)] ([rho_eq]), and each [h_m] is
    bounded where the levels are at least [1] (eq. 84,
    DeepLearning/StageH's [h_stage_bounded]); before [t₀] there are
    finitely many [t] ([bounded_of_from]). So [ρ] is bounded
    ([theorem13]), at any stopping stage, so at the least one, the
    paper's [M] ([theorem13_stop], from MaxMarginStages'
    [stop_stage]).

    The paper's step is any [η < 2β⁻¹σ_max⁻²(X)] and its loss is
    [β]-smooth with an exponential tail (Assumptions 2-3); here the step
    is [1/L] for an [L]-smooth nonnegative risk, the tail is
    StageResInner's hypotheses on [ℓ'], and the stages are indexed from
    [0], so the paper's [log∘ᵐ] for [m = 1, …, M] is [ln∘ᵐ⁺¹] for
    [m < M].

    The stages are built by [mm_stage], which assumes excluded middle
    and countable choice.

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7, Theorem 13 (eq. 62, p. 27) and its proof
    in Appendix C.2 (pp. 28-29).

    Contents:
    1. Bounded from an index
    2. Theorem 13
    3. Examples

    Layer: DeepLearning.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Spaces.Nat.Core ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import FinSets Notations RangeSum Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.LinearAlgebra Require Import EuclideanNorm.
From Quince.LinearAlgebra Require Import VectorRangeSum.
From Quince.Topology Require Import InnerNorm.
From Quince.Analysis Require Import Exp InverseSquares IteratedLog NatRound.
From Quince.Optimization Require Import Smooth GradientDescent.
From Quince.DeepLearning Require Import LogisticSeparable LossRisk MaxMarginStages StageChecks
  StageTildes StageH StageResidual StageGradBound StageGradLarge StageResInner StageIncrement StageKappa0
  ResidualSequence.

Local Open Scope hierarchy_scope.

(** * 1. Bounded from an index *)

(** A sequence [g ≥ 0] bounded by [C] past [t₀] is bounded by
    [C + Σ_{s ≤ t₀} g(s)]. *)
Lemma bounded_of_from `{lem : ExcludedMiddle} `{ua : Univalence}
    (g : nat -> R) (hg : forall n, 0 ≤ g n) (t0 : nat) (C : R)
  (hC : forall k, g (t0 + S k)%nat ≤ C) (t : nat)
  : g t ≤ C + sum_range g (S t0).
Proof.
  destruct (leq_dichotomy t t0) as [l|l].
  - pose proof (sum_range_term_le g hg t (S t0) (leq_succ l)) as a.
    pose proof (hC 0%nat) as b. pose proof (hg (t0 + 1)%nat) as c. linarith.
  - rewrite <- (nat_add_sub_r_cancel l).
    change (g (S (t0 + (t - S t0)))%nat ≤ C + sum_range g t0.+1).
    rewrite <- nat_add_succ_r. pose proof (hC (t - S t0)%nat) as b.
    pose proof (sum_range_nonneg g (S t0) (fun i _ => hg i)) as c. linarith.
Qed.

(** * 2. Theorem 13 *)

Section Theorem13.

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
  Local Notation hs := (h_stage X sep eta heta).
  Local Notation w := (gd_iter L (loss_grad X dl) w0).
  Local Notation r := (stage_res X sep eta heta dl L w0 Ms).
  Local Notation k1 := (kappa1 X sep eta heta Ms).
  Local Notation k2 := (kappa2 X sep eta heta Ms mup mum).

  (** Eq. 62's residual. *)
  Definition rho `{lem : ExcludedMiddle} `{ua : Univalence} (t : nat) : vec
    := w t - sum_range (fun m => scalar (iter_ln (S m) (INR t)) (wh m)) Ms.

  (** The integer threshold above StageGradLarge's tower. *)
  Definition t_thr `{lem : ExcludedMiddle} `{ua : Univalence} : nat
    := ceil_nat (nat_iter (S Ms) exp (grad_level X sep eta heta Ms M mup mum delta)).

  (** Eq. 84's bound on [Σ_m ‖h_m‖]. *)
  Definition h_bound `{lem : ExcludedMiddle} `{ua : Univalence} : R
    := sum_range (fun m => nrm (w_tilde X sep eta heta m)
                           + sum_range (fun j => nrm (w_check X sep eta heta m j)) m) Ms.

  (** [ρ(t) = r(t) + Σ_m h_m(t)]. *)
  Lemma rho_eq `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : nat) : rho t = r t + sum_range (fun m => hs m (INR t)) Ms.
  Proof.
    apply path_forall; intro j.
    change (w t j + - sum_range (fun m => scalar (iter_ln (S m) (INR t)) (wh m)) Ms j
            = (w t j + - q_stage X sep eta heta Ms (INR t) j)
              + sum_range (fun m => hs m (INR t)) Ms j).
    unfold q_stage. rewrite !vec_sum_range_at.
    change (fun m => (scalar (iter_ln (S m) (INR t)) (wh m) + hs m (INR t)) j)
      with (fun m => scalar (iter_ln (S m) (INR t)) (wh m) j + hs m (INR t) j).
    unfold sum_range. rewrite fold_range_op. cring_paths.
  Qed.

  (** Eq. 84 summed over the stages, where the levels are at least [1]. *)
  Lemma h_sum_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : R) (hx : forall r0, (r0 <= Ms)%nat -> 1 ≤ iter_ln r0 t)
    : nrm (sum_range (fun m => hs m t) Ms) ≤ h_bound.
  Proof.
    refine (Rle_trans _ _ _ (nrm_sum_range _ _) _).
    apply sum_range_le. intros m hm.
    apply h_stage_bounded. intros r0 hr. apply hx.
    exact (leq_trans hr (leq_trans (leq_succ_r (leq_refl m)) hm)).
  Qed.

  Lemma thr_ge `{lem : ExcludedMiddle} `{ua : Univalence}
      : nat_iter (S Ms) exp (grad_level X sep eta heta Ms M mup mum delta) ≤ INR t_thr.
  Proof. exact (ceil_nat_ge _). Qed.

  Lemma levels_thr `{lem : ExcludedMiddle} `{ua : Univalence}
      (r0 : nat) (hr : (r0 <= Ms)%nat) : 1 ≤ iter_ln r0 (INR t_thr).
  Proof.
    exact (levels_t0 X sep eta heta Ms M mup mum delta hmup hmum hM0 hdelta0 t_thr thr_ge r0
             (leq_succ_r hr)).
  Qed.

  (** Appendix C.2: [‖r(t)‖] is bounded past [t₀], by the discrete
      Grönwall bound with [κ₀] (eq. 73), Lemma 14 (eq. 74) and [κ₁, κ₂]
      summable. *)
  Theorem res_bounded_from `{lem : ExcludedMiddle} `{ua : Univalence}
      (htp : forall u, up < u -> - dl u ≤ (1 + exp (- (mup * u))) * exp (- u))
      (htm : forall u, um < u -> (1 - exp (- (mum * u))) * exp (- u) ≤ - dl u)
      (hMm : exp (- (mum * M)) ≤ / 2) (hM : st_K X (mm_stage X sep Ms) = 0%nat) (hL : / L = eta)
      : {C : R & forall k, nrm (r (t_thr + S k)%nat) ≤ C}.
  Proof.
    destruct inverse_squares_summable as [s hs].
    pose proof (levels_from eta heta L Ms hL0 t_thr levels_thr) as lv.
    assert (pos : forall t, 0 < INR (t_thr + S t)).
    { intro t. pose proof (lv t 0%nat (leq_zero_l _)) as c.
      change (1 ≤ INR (t_thr + S t)) in c. pose proof Rlt_0_1. linarith. }
    assert (hinc : forall T, sum_range (fun t => dot (r (t_thr + S (S t))%nat - r (t_thr + S t)%nat)
                                            (r (t_thr + S (S t))%nat - r (t_thr + S t)%nat)) T
                   ≤ 3 * (2 * / L * f w0 + wh_norms X sep Ms * wh_norms X sep Ms * s
                          + kappa1_bound X sep eta heta Ms (INR t_thr)
                            * kappa1_bound X sep eta heta Ms (INR t_thr))).
    { intro T. refine (Rle_trans _ _ _ _ (kappa0_from X sep eta heta dl L w0 Ms hL0 f hf f0 t_thr
                                            levels_thr s hs T)).
      apply sum_range_le. intros t _. rewrite (nat_add_succ_r t_thr (S t)). apply Rle_refl. }
    assert (hin : forall t, dot (r (t_thr + S (S t))%nat - r (t_thr + S t)%nat) (r (t_thr + S t)%nat)
                  ≤ k1 (INR (t_thr + S t)) * nrm (r (t_thr + S t)%nat) + k2 (INR (t_thr + S t))).
    { intro t. rewrite (nat_add_succ_r t_thr (S t)).
      assert (l : (t_thr <= t_thr + S t)%nat) by exact (leq_add_r _ _).
      exact (res_inner_le X sep eta heta Ms M mup mum delta hmup hmum hM0 hdelta0 dl up um hneg hupM
               humM hdelta L w0 t_thr htp htm hMm hM hL thr_ge (t_thr + S t)%nat l). }
    exact (residual_bounded_kappa (fun t => r (t_thr + S t)%nat)
             (fun t => k1 (INR (t_thr + S t))) (fun t => k2 (INR (t_thr + S t))) _ _ _
             (fun t => kappa1_nonneg X sep eta heta Ms mup mum hmup hmum _ (pos t))
             (fun t => kappa2_nonneg X sep eta heta Ms mup mum hmup hmum _ (lv t))
             hinc
             (kappa1_from X sep eta heta Ms M mup mum delta hmup hmum hM0 hdelta0 t_thr thr_ge)
             (kappa2_from X sep eta heta Ms M mup mum delta hmup hmum hM0 hdelta0 t_thr thr_ge)
             hin).
  Qed.

  (** Theorem 13 (eq. 62): [w(t) = Σ_{m<M} ŵ_m ln∘ᵐ⁺¹ t + ρ(t)] with
      [ρ] bounded. *)
  Theorem theorem13 `{lem : ExcludedMiddle} `{ua : Univalence}
      (htp : forall u, up < u -> - dl u ≤ (1 + exp (- (mup * u))) * exp (- u))
      (htm : forall u, um < u -> (1 - exp (- (mum * u))) * exp (- u) ≤ - dl u)
      (hMm : exp (- (mum * M)) ≤ / 2) (hM : st_K X (mm_stage X sep Ms) = 0%nat) (hL : / L = eta)
      : {C : R & forall t, nrm (rho t) ≤ C}.
  Proof.
    destruct (res_bounded_from htp htm hMm hM hL) as [C hC].
    exists (C + h_bound + sum_range (fun t => nrm (rho t)) (S t_thr)). intro t.
    refine (bounded_of_from (fun t => nrm (rho t)) (fun n => inner_norm_nonneg dot _) t_thr _ _ t).
    intro k. rewrite rho_eq.
    refine (Rle_trans _ _ _ (inner_norm_triangle dot _ _) _).
    pose proof (hC k) as a.
    pose proof (h_sum_le _ (levels_from eta heta L Ms hL0 t_thr levels_thr k)) as b.
    linarith.
  Qed.

End Theorem13.

Section Theorem13Stop.

  Context `{HasTrChoice 0 nat} {d N : nat} (X : Fin N -> fvec (R := R) d) (sep : IsSeparable X)
    (eta : R) (heta : 0 < eta) (M mup mum delta : R) (hmup : 0 < mup) (hmum : 0 < mum) (hM0 : 0 ≤ M)
    (hdelta0 : 0 < delta) (dl : R -> R) (up um : R) (hneg : forall u, dl u < 0) (hupM : up ≤ M)
    (humM : um ≤ M) (hdelta : forall u, u ≤ M -> delta ≤ - dl u) (L : R) (w0 : fvec (R := R) d)
    (hL0 : 0 < L) (f : fvec (R := R) d -> R) (hf : IsSmoothVec L f (loss_grad X dl))
    (f0 : forall v, 0 ≤ f v).

  (** Theorem 13 at the paper's stopping stage, the least [m] with
      [S̄_m = ∅] (MaxMarginStages' [stop_stage]), for every separable
      dataset. *)
  Theorem theorem13_stop `{lem : ExcludedMiddle} `{ua : Univalence}
      (htp : forall u, up < u -> - dl u ≤ (1 + exp (- (mup * u))) * exp (- u))
      (htm : forall u, um < u -> (1 - exp (- (mum * u))) * exp (- u) ≤ - dl u)
      (hMm : exp (- (mum * M)) ≤ / 2) (hL : / L = eta)
    : {C : R & forall t, inner_norm dot (rho X sep (stop_stage X sep).1 dl L w0 t) ≤ C}.
  Proof.
    exact (theorem13 X sep eta heta _ M mup mum delta hmup hmum hM0 hdelta0 dl up um hneg hupM humM
             hdelta L w0 hL0 f hf f0 htp htm hMm (snd (fst (stop_stage X sep).2)) hL).
  Qed.

End Theorem13Stop.

(** * 3. Examples *)

Section Examples.

  Context `{HasTrChoice 0 nat} {d N : nat}
    (X : Fin N -> fvec (R := R) d) (sep : IsSeparable X) (eta : R) (heta : 0 < eta).

  (** With no stages, [ρ] is the iterate itself, less the empty sum. *)
  Example rho_no_stages `{lem : ExcludedMiddle} `{ua : Univalence}
      (dl : R -> R) (L : R) (w0 : fvec (R := R) d) (t : nat)
    : rho X sep 0 dl L w0 t = gd_iter L (loss_grad X dl) w0 t - 0 := idpath.

  (** With no stages, eq. 84's bound is [0]. *)
  Example h_bound_no_stages `{lem : ExcludedMiddle} `{ua : Univalence}
      : h_bound X sep eta heta 0 = 0 := idpath.

End Examples.
