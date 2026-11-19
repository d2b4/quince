(** Linear TD along a chain converges almost surely to the TD fixed
    point. The shifted function [Uₖ = Wₖ + 2 KH αₖ] of
    [MDP/LinearTDChainShift] is non-negative, adapted and integrable,
    and on every set of [Fₖ] satisfies
    [∫ Uₖ₊₁ ≤ ∫ (Uₖ - αₖ (1 - γ) c Vₖ + βₖ)]. With [Σ αₖ²] bounded,
    [Σ βₖ] is bounded ([MDP/LinearTDChainSets]), and the
    Robbins-Siegmund lemma ([Probability/RobbinsSiegmund]) gives, almost
    surely, [Uₖ] convergent and [Σ αₖ Vₖ] finite. Along such a path
    [Σ αₖ Uₖ ≤ 2 Σ αₖ Vₖ + 4 KH Σ αₖ²] is bounded, so with [Σ αₖ]
    divergent [Uₖ → 0], and [Vₖ ≤ 2 Uₖ → 0].

    Original, following J. N. Tsitsiklis and B. Van Roy, *An analysis of
    temporal-difference learning with function approximation* (IEEE
    Transactions on Automatic Control 42(5), 1997), theorem 1, part 2
    (printed p. 679), at λ = 0: here on a finite state space with
    rewards depending on the state, under Doeblin's condition and a
    stationary [d] in place of irreducibility and aperiodicity, for
    features with [c ‖u‖² ≤ ‖Φu‖²_d], [0 < c], steps at most 1, and a
    TD fixed point [θs] assumed to exist. Parts 1, 3 and 4 of theorem 1,
    and λ > 0, are not proved here. Also following A. Benveniste, M.
    Métivier and P. Priouret, *Adaptive Algorithms and Stochastic
    Approximations*, part II, chapter 2; nothing copied. The step-size
    bounds [4 KH αₖ ≤ 1] and [βₖ ≤ αₖ (1 - γ) c] keep [Uₖ]
    and the drift non-negative, since this Robbins-Siegmund lemma has no
    factor [1 + aₖ].

    Contents:
    1. Convergence

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core
  Truncations.SeparatedTrunc Truncations.Connectedness ExcludedMiddle
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Notations Subsets RangeSum CRingTactic.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Reals Require Import Axioms Derived Inequalities Abs Sum.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitAlgebra LimitOrder
  ProductDivergent RobbinsSiegmundPath.
From Quince.Measure Require Import SigmaAlgebra Borel MeasurableReal
  Integrable AlmostEverywhere.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Filtration Martingale
  RobbinsSiegmund.
From Quince.MDP Require Import Pmf StationaryNorm ChainMixing LinearTDMean
  LinearTDIterates ChainProcess LinearTDChainStep LinearTDChainBound
  LinearTDChainIterates LinearTDChainSets LinearTDChainShift.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
Section ChainConverge.

  Context {X : Type} `{Finite X} (t : X -> Pmf X) {m : nat} {δ : R}
    {ν : Pmf X} (hd : doeblin t m δ ν) (hm : (1 <= m)%nat) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (d : Pmf X)
    (r : X -> R) (γ : R) {n : nat} (φ : X -> Fin n -> R) (θs : Fin n -> R).
  Context {Ω : Type} `{IsSigmaAlgebra Ω} (P : (Ω -> HProp) -> R)
    (F : nat -> (Ω -> HProp) -> Type) `{!IsFiltration F} (s : nat -> Ω -> X)
    (alpha : nat -> R) (θ0 : Fin n -> R) (ha0 : forall k, 0 ≤ alpha k)
    (hmon : forall k, alpha (S k) ≤ alpha k) (ha1 : forall k, alpha k ≤ 1).

  Local Notation HH hst := (td_H t hd hm hδ hδ1 d r γ φ θs hst).
  Local Notation θ := (td_iter r γ φ (chain_pair s) alpha θ0).
  Local Notation V k z := (dot (fun i => θ k z i - θs i) (fun i => θ k z i - θs i)).
  Local Notation W hst := (td_chain_W t hd hm hδ hδ1 d r γ φ θs s alpha θ0 hst).
  Local Notation β hst := (td_chain_beta t hd hm hδ hδ1 d r γ φ θs alpha hst).
  Local Notation KH hst := (td_KH t hd hm hδ hδ1 d r γ φ θs hst).
  Local Notation mu := (pmeasure P).

  Local Notation U hst := (td_chain_U t hd hm hδ hδ1 d r γ φ θs s alpha θ0 hst).

  Context (hγ : 0 ≤ γ) (hγ1 : γ < 1) (c : R) (hc : forall u, c * dot u u ≤ wnorm2 d (feat φ u))
    (hfix : is_td_fixed d t r γ φ θs)
    (hc0 : 0 < c) (S2 : R) (hS2 : forall T, sum_range (fun k => alpha k * alpha k) T ≤ S2)
    (hdiv : cv_infty (sum_range alpha)).

  Local Notation td_chain_U_bounds hst hsmall := (td_chain_U_bounds t hd hm hδ hδ1 d r γ φ θs s alpha θ0 ha0 hst hsmall).
  Local Notation td_chain_U_nonneg hst hsmall := (td_chain_U_nonneg t hd hm hδ hδ1 d r γ φ θs s alpha θ0 ha0 hst hsmall).
  Local Notation td_chain_V_adapted hs := (td_chain_V_adapted r γ φ θs F s alpha θ0 hs).

  #[local] Instance td_chain_V_integrable' `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hs : forall k x, F k (chain_event s k x))
      (k : nat) : IsIntegrable mu (fun z => V k z)
    := td_dist_integrable r γ φ P F (chain_pair s) alpha θ0 (chain_pair_event F s hs) θs ha0 k.

  #[local] Instance td_chain_U_integrable' `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : is_stationary d t) `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hs : forall k x, F k (chain_event s k x))
      (k : nat) : IsIntegrable mu (U hst k)
    := td_chain_U_integrable t hd hm hδ hδ1 d r γ φ θs P F s alpha θ0 ha0 hst hs k.

  (** * 1. Convergence *)

  (** Linear TD along the chain converges almost surely to the TD fixed
      point: [|θₖ - θs|² → 0]. *)
  Theorem td_chain_converges `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : is_stationary d t) `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (hs : forall k x, F k (chain_event s k x))
      (hmk : forall k x y U, F k U
           -> P (U ⊓ chain_event s k x ⊓ chain_event s (S k) y) = P (U ⊓ chain_event s k x) * chain_prob t x y)
      (hsmall : forall k, 4 * KH hst * alpha k ≤ 1)
      (hβ : forall k, β hst k ≤ alpha k * ((1 - γ) * c))
    : ae mu (fun z => Un_cv (fun k => V k z) 0).
  Proof.
    pose proof (fun k => td_chain_V_integrable' hs k). pose proof (fun k => td_chain_U_integrable' hst hs k).
    assert (hκ : 0 < (1 - γ) * c) by (apply Rmult_lt_0_compat; linarith).
    set (κ := (1 - γ) * c) in *.
    pose proof (td_KH_nonneg t hd hm hδ hδ1 d r γ φ θs hst) as kh0.
    assert (pU : IsProcess mu F (U hst))
      by (constructor; [exact (td_chain_U_adapted t hd hm hδ hδ1 d r γ φ θs F s alpha θ0 hst hs)
                       | intros k; exact _]).
    assert (pZ : IsProcess mu F (fun k z => alpha k * κ * V k z)).
    { constructor; [| intros k; exact _]. intros k.
      exact (@measurable_real_scal Ω (F k) (filtration_sigma k) _ _ (alpha k * κ) _ (td_chain_V_adapted hs k)). }
    assert (hZ : forall k z, 0 ≤ alpha k * κ * V k z).
    { intros k z. exact (Rmult_le_pos _ _ (Rmult_le_pos _ _ (ha0 k) (Rlt_le_incl _ _ hκ)) (dot_self_nonneg _)). }
    pose proof (robbins_siegmund P F (U hst) (fun k z => alpha k * κ * V k z) (td_chain_U_nonneg hst hsmall) hZ (β hst)
                  (td_chain_beta_nonneg t hd hm hδ hδ1 d r γ φ θs alpha ha0 hmon hst) _ (td_chain_beta_sum t hd hm hδ hδ1 d r γ φ θs alpha ha0 hmon hγ
                                            (Rlt_le_incl _ _ hγ1) hst S2 hS2)
                  (td_chain_U_sets t hd hm hδ hδ1 d r γ φ θs P F s alpha θ0 ha0 hmon ha1 hγ hγ1 c
                     hc hfix hst hs hmk hβ)) as rs.
    refine (ae_mono mu _ _ (fun z hz => _) rs).
    destruct hz as [[l hl] [sz hsz]].
    pose proof (Un_cv_bounded _ _ hsz) as hb. strip_truncations. destruct hb as [M [_ hM]].
    (** [Σ_{k<T} αₖ κ Uₖ ≤ 2 Σ_{k<T} αₖ κ Vₖ + 4 KH hst κ Σ_{k<T} αₖ²]. *)
    assert (hB : forall T, sum_range (fun k => alpha k * κ * U hst k z) T ≤ 2 * M + 4 * KH hst * κ * S2).
    { intros T. pose proof (hM T) as m0. pose proof (Rle_abs (sum_f_R0 (fun k => alpha k * κ * V k z) T)).
      change (sum_f_R0 (fun k => alpha k * κ * V k z) T)
        with (sum_range (fun k => alpha k * κ * V k z) T + alpha T * κ * V T z) in *.
      pose proof (hZ T z).
      assert (le1 : sum_range (fun k => alpha k * κ * U hst k z) T
                    ≤ sum_range (fun k => 2 * (alpha k * κ * V k z) + 4 * KH hst * κ * (alpha k * alpha k)) T).
      { apply sum_range_le. intros k _.
        pose proof (snd (td_chain_U_bounds hst hsmall k z)) as ub.
        assert (ak : 0 ≤ alpha k * κ) by exact (Rmult_le_pos _ _ (ha0 k) (Rlt_le_incl _ _ hκ)).
        pose proof (Rmult_le_compat_l _ _ _ ak ub) as q.
        assert (e : alpha k * κ * (2 * V k z + 4 * KH hst * alpha k)
                    = 2 * (alpha k * κ * V k z) + 4 * KH hst * κ * (alpha k * alpha k)) by cring_paths.
        rewrite e in q. exact q. }
      assert (fs : sum_range (fun k => 2 * (alpha k * κ * V k z) + 4 * KH hst * κ * (alpha k * alpha k)) T
                   = 2 * sum_range (fun k => alpha k * κ * V k z) T
                     + 4 * KH hst * κ * sum_range (fun k => alpha k * alpha k) T).
      { refine (fold_range_op _ _ _ @ _).
        rewrite (sum_range_mult_l 2 (fun k => alpha k * κ * V k z) T),
          (sum_range_mult_l (4 * KH hst * κ) (fun k => alpha k * alpha k) T).
        reflexivity. }
      rewrite fs in le1.
      pose proof (hS2 T) as s2.
      assert (c4 : 0 ≤ 4 * KH hst * κ) by (apply Rmult_le_pos; [| exact (Rlt_le_incl _ _ hκ)]; linarith).
      pose proof (Rmult_le_compat_l _ _ _ c4 s2). linarith. }
    assert (hl0 : l = 0).
    { exact (rs_path_zero (fun k => U hst k z) (fun k => alpha k * κ) (fun k => td_chain_U_nonneg hst hsmall k z)
               (fun k => Rmult_le_pos _ _ (ha0 k) (Rlt_le_incl _ _ hκ)) l _ hl hB
               (cv_infty_sum_scal alpha κ hκ hdiv)). }
    rewrite hl0 in hl.
    refine (Un_cv_squeeze (fun _ => 0) _ (fun k => 2 * U hst k z) 0 (Un_cv_const 0) _
              (fun k => dot_self_nonneg _) (fun k => fst (td_chain_U_bounds hst hsmall k z))).
    pose proof (CV_scal 2 _ _ hl) as h2. assert (e0 : 2 * 0 = 0) by cring_paths. rewrite e0 in h2.
    exact h2.
  Qed.

End ChainConverge.
