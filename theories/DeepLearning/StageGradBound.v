(** The rest [G(t)] of eq. 87 in Lemma 14 of Soudry et al., bounded by
    [κ₂(t)] at a time where each point's conditions hold.
    DeepLearning/StageGradSplit writes

    [G(t) = η Σ_m [Σ_{n∈S_m} (gₙ - Kₙ(1 - sₙ)) zₙ + Σ_{n∈S_m⁺} gₙ zₙ]],

    [gₙ = -ℓ'(xₙᵀw(t))], [zₙ = xₙᵀr(t)], and DeepLearning/StagePoint
    bounds one point's term: [stage_point_le] on [S_m] and
    [plus_point_le] on [S_m⁺]. Here their hypotheses are met at a time
    [t] from the loss's tail bounds (Assumption 3, as in
    DeepLearning/TailResidual), a threshold [M] above both tail
    thresholds with [e^{-μ₋M} ≤ 1/2], a lower bound [δ] of [-ℓ'] on
    [(-∞, M]], and, at each point, with [vₙ = xₙᵀq(t)]:

    - [M < vₙ];
    - on [S_m], [|sₙ| ≤ 1/2], [(3/2)Kₙ ≤ δ] and [3(δₙ + cₙ) ≤ 1/2],
      where [cₙ = Σ |xₙᵀw̌_{l,j}| / ln∘ᵐ t] bounds [ψ_m]'s exponent
      (eq. 92, [StageH.psi_stage_bounds]) and
      [δₙ = e^{-μ₊(vₙ - 3)} + e^{-μ₋(vₙ - 3)}] bounds the tails' error
      wherever [zₙ ≥ -3] (eq. 89).

    Then [G(t) ≤ κ₂(t)] with
    [κ₂(t) = η Σ_m [Σ_{S_m} Kₙ(4sₙ² + 3(3(δₙ + cₙ))²) + Σ_{S_m⁺} 2e^{-vₙ}]]
    ([grad_part_le]). That the conditions hold past a threshold, and
    that [κ₂] is summable, are later rows.

    The stages are built by [mm_stage], which assumes excluded middle
    and countable choice.

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7, Appendix C.3, eqs. 88-93 (pp. 32-33).

    Contents:
    1. The bounds at a point
    2. [G(t) ≤ κ₂(t)]
    3. Examples

    Layer: DeepLearning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Notations RangeSum Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule.
From Quince.Combinatorics Require Import ListSum FiniteSumRing.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import Exp IteratedLog.
From Quince.Optimization Require Import GradientDescent.
From Quince.DeepLearning Require Import LogisticSeparable LossRisk MaxMarginStages
  StageBlocks StageChecks StageMargins StageResidual StageH StageQPoint
  StagePoint StageGradSplit.

Local Open Scope hierarchy_scope.

Section Bound.

  Context `{Funext} `{HasTrChoice 0 nat} {d N : nat}
    (X : Fin N -> fvec (R := R) d) (sep : IsSeparable X) (eta : R) (heta : 0 < eta)
    (Ms : nat).

  Local Notation wc := (w_check X sep eta heta).
  Local Notation q := (q_stage X sep eta heta Ms).
  Local Notation S_ m := (stage_supp X sep m).
  Local Notation K := (k_point X sep eta heta).
  Local Notation s := (s_point X sep eta heta Ms).

  (** * 1. The bounds at a point *)

  (** [cₙ(t) = Σ_{j<m} Σ_{l>j} |xₙᵀw̌_{l,j}| / ln∘ᵐ t], eq. 92's bound on
      the exponent of [ψ_m]. *)
  Definition c_point `{lem : ExcludedMiddle} `{ua : Univalence} (m : nat) (i : Fin N) (t : R) : R
    := sum_range (fun j => sum_range (fun q => Rabs (dot (X i) (wc (S j + q)%nat j)))
                             (Ms - S j)%nat) m * / iter_ln m t.

  (** [δₙ(t) = e^{-μ₊(xₙᵀq(t) - 3)} + e^{-μ₋(xₙᵀq(t) - 3)}]. *)
  Definition d_point `{lem : ExcludedMiddle} `{ua : Univalence}
      (mup mum : R) (i : Fin N) (t : R) : R
    := exp (- (mup * (dot (X i) (q t) - 3))) + exp (- (mum * (dot (X i) (q t) - 3))).

  (** [εₙ = 3(δₙ + cₙ)] and the bound of one point of [S_m]. *)
  Definition supp_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      (mup mum : R) (m : nat) (i : Fin N) (t : R) : R
    := K m i t * (4 * (s m i t * s m i t)
                  + 3 * ((3 * (d_point mup mum i t + c_point m i t))
                         * (3 * (d_point mup mum i t + c_point m i t)))).

  (** [κ₂(t) = η Σ_m [Σ_{S_m} Kₙ(4sₙ² + 3εₙ²) + Σ_{S_m⁺} 2e^{-xₙᵀq(t)}]]. *)
  Definition kappa2 `{lem : ExcludedMiddle} `{ua : Univalence} (mup mum : R) (t : R) : R
    := eta * (sum_range (fun m => sum_fin N (fun i =>
                 if S_ m i then supp_bound mup mum m i t else 0)) Ms
              + sum_range (fun m => sum_fin N (fun i =>
                  if stage_plus X sep m i then 2 * exp (- dot (X i) (q t)) else 0)) Ms).

  (** A point of [S_m]: [stage_point_le]'s hypotheses, from the
      conditions at [t]. *)
  Theorem supp_term_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (dl : R -> R) (mup mum up um M delta : R) (hmup : 0 < mup) (hmum : 0 < mum)
      (htp : forall u, up < u -> - dl u ≤ (1 + exp (- (mup * u))) * exp (- u))
      (htm : forall u, um < u -> (1 - exp (- (mum * u))) * exp (- u) ≤ - dl u) (hupM : up ≤ M)
      (humM : um ≤ M) (hM0 : 0 ≤ M) (hMm : exp (- (mum * M)) ≤ / 2)
      (hdelta : forall u, u ≤ M -> delta ≤ - dl u)
      (m : nat) (hm : (m < Ms)%nat) (i : Fin N) (e : S_ m i = true) (t : R)
    (ht : forall r, (r <= Ms)%nat -> 1 ≤ iter_ln r t) (u z : R) (hu : u = dot (X i) (q t) + z)
    (hs0 : - / 2 ≤ s m i t) (hs1 : s m i t ≤ / 2)
    (he : 3 * (d_point mup mum i t + c_point m i t) ≤ / 2) (hKd : K m i t * (3 / 2) ≤ delta)
    (hv : M < dot (X i) (q t))
    : (- dl u - K m i t * (1 - s m i t)) * z ≤ supp_bound mup mum m i t.
  Proof.
    set (v := dot (X i) (q t)) in *.
    set (c := c_point m i t) in *. set (dd := d_point mup mum i t) in *.
    pose proof (psi_stage_bounds X sep eta heta Ms Ms m i t ht (leq_succ_l hm)
                  (leq_succ_r (leq_refl Ms))) as [p0 p1].
    change (exp (- c) ≤ psi_stage X sep eta heta Ms m i t) in p0.
    change (psi_stage X sep eta heta Ms m i t ≤ exp c) in p1.
    assert (c0 : 0 ≤ c).
    { unfold c, c_point. apply Rmult_le_pos.
      - apply sum_range_nonneg. intros j _. apply sum_range_nonneg. intros q0 _.
        exact (Rabs_pos _).
      - pose proof (ht m (leq_succ_l hm)).
        assert (p : 0 < iter_ln m t) by linarith. exact (Rlt_le_incl _ _ (Rinv_pos _ p)). }
    assert (d0 : 0 ≤ dd).
    { unfold dd, d_point.
      exact (Rlt_le_incl _ _ (Rplus_lt_0_compat _ _ (exp_pos _) (exp_pos _))). }
    assert (K0 : 0 ≤ K m i t).
    { unfold k_point, tilde_beta. apply Rmult_le_pos; [exact (Rlt_le_incl _ _ (exp_pos _)) |].
      assert (p : 1 ≤ iter_ln_prod (S m) t).
      { apply iter_ln_prod_ge_1. intros r hr. apply ht.
        exact (leq_trans (leq_pred' hr) (leq_succ_l hm)). }
      assert (p' : 0 < iter_ln_prod (S m) t) by linarith.
      exact (Rlt_le_incl _ _ (Rinv_pos _ p')). }
    assert (hq : exp (- v) = K m i t * psi_stage X sep eta heta Ms m i t * exp (- s m i t)).
    { apply (supp_q_exp X sep eta heta Ms m hm i e t). intros r hr.
      pose proof (ht r (leq_trans hr (leq_succ_l hm))). linarith. }
    assert (hexp : exp (- u)
                   = K m i t * psi_stage X sep eta heta Ms m i t * exp (- s m i t) * exp (- z)).
    { rewrite <- hq, <- exp_plus. apply ap. rewrite hu. cring_paths. }
    assert (eu : forall a, v - 3 ≤ a -> (exp (- (mup * a)) ≤ dd) * (exp (- (mum * a)) ≤ dd)).
    { intros a ha. pose proof (exp_pos (- (mup * (v - 3)))).
      pose proof (exp_pos (- (mum * (v - 3)))).
      assert (k1 : mup * (v - 3) ≤ mup * a) by (apply Rmult_le_compat_l; linarith).
      assert (k2 : mum * (v - 3) ≤ mum * a) by (apply Rmult_le_compat_l; linarith).
      assert (k3 : exp (- (mup * a)) ≤ exp (- (mup * (v - 3)))) by (apply exp_le; linarith).
      assert (k4 : exp (- (mum * a)) ≤ exp (- (mum * (v - 3)))) by (apply exp_le; linarith).
      change dd with (exp (- (mup * (v - 3))) + exp (- (mum * (v - 3)))).
      split; linarith. }
    assert (hmM : forall a, M < a -> exp (- (mum * a)) ≤ / 2).
    { intros a ha. assert (k : mum * M ≤ mum * a) by (apply Rmult_le_compat_l; linarith).
      assert (k' : exp (- (mum * a)) ≤ exp (- (mum * M))) by (apply exp_le; linarith).
      linarith. }
    assert (c1 : c ≤ / 2) by linarith.
    assert (a1 : 0 ≤ z -> - dl u ≤ (1 + exp (- (mup * u))) * exp (- u))
      by (intro hz; apply htp; linarith).
    assert (a2 : M < u -> (1 - exp (- (mum * u))) * exp (- u) ≤ - dl u)
      by (intro hz; apply htm; linarith).
    assert (a3 : 0 ≤ z -> M < u) by (intro hz; linarith).
    assert (a4 : 0 ≤ z -> exp (- (mup * u)) ≤ dd) by (intro hz; apply (eu u); linarith).
    assert (a5 : M < u -> - 3 ≤ z -> exp (- (mum * u)) ≤ dd)
      by (intros _ hz; apply (eu u); linarith).
    pose proof (stage_point_le (- dl u) u z (s m i t) (K m i t)
                  (psi_stage X sep eta heta Ms m i t) c dd mup mum M delta K0 c0 c1 p0 p1
                  hs0 hs1 d0 he hexp a1 a2 (hdelta u) hKd a3 a4 (hmM u) a5) as k.
    unfold supp_bound. fold c dd.
    assert (r : (- dl u - K m i t * (1 - s m i t)) * z
                = - dl u * z - K m i t * (1 - s m i t) * z) by cring_paths.
    rewrite r. exact k.
  Qed.

  (** A point of [S_m⁺]: [plus_point_le], with [xₙᵀq(t) > M ≥ 0]. *)
  Theorem plus_term_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (dl : R -> R) (mup mum up um M : R) (hneg : forall u, dl u < 0) (hmup : 0 < mup)
      (hmum : 0 < mum) (htp : forall u, up < u -> - dl u ≤ (1 + exp (- (mup * u))) * exp (- u))
      (hupM : up ≤ M) (humM : um ≤ M) (hM0 : 0 ≤ M) (hMm : exp (- (mum * M)) ≤ / 2)
      (i : Fin N) (t u z : R) (hu : u = dot (X i) (q t) + z)
    (hv : M < dot (X i) (q t))
    : - dl u * z ≤ 2 * exp (- dot (X i) (q t)).
  Proof.
    set (v := dot (X i) (q t)) in *.
    assert (v0 : 0 ≤ v) by linarith.
    assert (g0 : 0 ≤ - dl u) by (pose proof (hneg u); linarith).
    assert (a1 : 0 ≤ z -> - dl u ≤ (1 + exp (- (mup * u))) * exp (- u))
      by (intro hz; apply htp; linarith).
    exact (plus_point_le (- dl u) u v z mup hmup hu v0 g0 a1).
  Qed.

  (** * 2. [G(t) ≤ κ₂(t)] *)

  (** Eqs. 88-93 at a time [t] where each point's conditions hold. *)
  Theorem grad_part_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (dl : R -> R) (mup mum up um M delta : R) (hneg : forall u, dl u < 0) (hmup : 0 < mup)
      (hmum : 0 < mum) (htp : forall u, up < u -> - dl u ≤ (1 + exp (- (mup * u))) * exp (- u))
      (htm : forall u, um < u -> (1 - exp (- (mum * u))) * exp (- u) ≤ - dl u) (hupM : up ≤ M)
      (humM : um ≤ M) (hM0 : 0 ≤ M) (hMm : exp (- (mum * M)) ≤ / 2)
      (hdelta : forall u, u ≤ M -> delta ≤ - dl u) (L : R) (w0 : fvec (R := R) d) (t : nat)
    (hM : st_K X (mm_stage X sep Ms) = 0%nat) (hL : / L = eta)
    (ht : forall r, (r <= Ms)%nat -> 1 ≤ iter_ln r (INR t))
    (hS : forall m i, (m < Ms)%nat -> S_ m i = true ->
            ((- / 2 ≤ s m i (INR t)) * (s m i (INR t) ≤ / 2)
             * (3 * (d_point mup mum i (INR t) + c_point m i (INR t)) ≤ / 2)
             * (K m i (INR t) * (3 / 2) ≤ delta))%type)
    (hv : forall m i, (m < Ms)%nat -> (S_ m i = true) + (stage_plus X sep m i = true) ->
            M < dot (X i) (q (INR t)))
    : grad_part X sep eta heta dl L w0 Ms t ≤ kappa2 mup mum (INR t).
  Proof.
    assert (ht0 : forall r, (r < Ms)%nat -> 0 < iter_ln r (INR t)).
    { intros r hr. pose proof (ht r (leq_succ_l hr)). linarith. }
    rewrite (grad_part_points X sep eta heta Ms dl L w0 t hM hL ht0).
    set (w := gd_iter L (loss_grad X dl) w0 t).
    set (rr := stage_res X sep eta heta dl L w0 Ms t).
    assert (huz : forall i, dot (X i) w = dot (X i) (q (INR t)) + dot (X i) rr).
    { intro i. unfold rr, stage_res. rewrite dot_plus_r, dot_neg_r. unfold w. cring_paths. }
    unfold kappa2. apply Rmult_le_compat_l; [exact (Rlt_le_incl _ _ heta) |].
    apply Rplus_le_compat.
    - apply sum_range_le. intros m hm. apply sum_fin_le. intro i.
      recall (S_ m i) as b eqn:e. rewrite e. destruct b; [| exact (Rle_refl 0)].
      destruct (hS m i hm e) as [[[hs0 hs1] he] hKd].
      exact (supp_term_le dl mup mum up um M delta hmup hmum htp htm hupM humM hM0 hMm hdelta m hm i e (INR t) ht _ _ (huz i) hs0 hs1 he hKd (hv m i hm (inl e))).
    - apply sum_range_le. intros m hm. apply sum_fin_le. intro i.
      recall (stage_plus X sep m i) as b eqn:e. rewrite e. destruct b; [| exact (Rle_refl 0)].
      exact (plus_term_le dl mup mum up um M hneg hmup hmum htp hupM humM hM0 hMm i (INR t) _ _ (huz i) (hv m i hm (inr e))).
  Qed.

End Bound.

(** * 3. Examples *)

Section Examples.

  Context `{Funext} `{HasTrChoice 0 nat} {d N : nat}
    (X : Fin N -> fvec (R := R) d) (sep : IsSeparable X) (eta : R) (heta : 0 < eta).

  (** At stage [0], [ψ_0] has no exponent, and [c_0] is [0 / t]. *)
  Example c_point_zero `{lem : ExcludedMiddle} `{ua : Univalence} (Ms : nat) (i : Fin N) (t : R)
    : c_point X sep eta heta Ms 0 i t = 0 * / t := idpath.

  (** [δₙ] at a point with [xₙᵀq(t) = v]. *)
  Example d_point_unfold `{lem : ExcludedMiddle} `{ua : Univalence}
      (Ms : nat) (mup mum : R) (i : Fin N) (t : R)
    : d_point X sep eta heta Ms mup mum i t
      = exp (- (mup * (dot (X i) (q_stage X sep eta heta Ms t) - 3)))
        + exp (- (mum * (dot (X i) (q_stage X sep eta heta Ms t) - 3))) := idpath.

  (** One point of [S_m]: [Kₙ(4sₙ² + 3εₙ²)], [εₙ = 3(δₙ + cₙ)]. *)
  Example supp_bound_unfold `{lem : ExcludedMiddle} `{ua : Univalence}
      (Ms : nat) (mup mum : R) (m : nat) (i : Fin N) (t : R)
    : supp_bound X sep eta heta Ms mup mum m i t
      = k_point X sep eta heta m i t
        * (4 * (s_point X sep eta heta Ms m i t * s_point X sep eta heta Ms m i t)
           + 3 * ((3 * (d_point X sep eta heta Ms mup mum i t + c_point X sep eta heta Ms m i t))
                  * (3 * (d_point X sep eta heta Ms mup mum i t
                          + c_point X sep eta heta Ms m i t)))) := idpath.

  (** With no stages, [κ₂ = η (0 + 0)]. *)
  Example kappa2_no_stages `{lem : ExcludedMiddle} `{ua : Univalence} (mup mum t : R)
    : kappa2 X sep eta heta 0 mup mum t = eta * (0 + 0) := idpath.

End Examples.
