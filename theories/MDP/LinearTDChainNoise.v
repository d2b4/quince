(** The noise of linear TD along a chain has integral zero over every
    set of the past. The iterates are those of [MDP/LinearTDChainIterates],
    driven by the transitions [(sₖ, sₖ₊₁)] of a chain. The noise
    [M₁ + M₂] of [MDP/LinearTDChainStep] at [(θ, x, y)] is
    [q(θ, x, y) - (P q(θ, x, ·))(x)] with
    [q(θ, x, y) = (θ - θs)ᵀ d(θ, (x, y)) + H(θ, y)], so at the sampled
    transition it is the finite sum
    [Σ_{x,y} 1{sₖ = x} (1{sₖ₊₁ = y} - t(x)(y)) q(θₖ, x, y)]
    ([MDP/ChainStepNoise]). Each centred step indicator has integral
    zero over the sets of [Fₖ] by the Markov property, so by
    [Measure/CondExpRealFactor] it has integral zero against the factor
    [q(θₖ, x, y)], known at time [k]. The iterates are bounded at each
    step, so every term is integrable.

    Original, following J. N. Tsitsiklis and B. Van Roy, *An analysis of
    temporal-difference learning with function approximation* (IEEE
    Transactions on Automatic Control, 1997), section VI, and Williams,
    *Probability with Martingales*, section 9.7, for taking out what is
    known; nothing copied.

    Contents:
    1. The noise as a sum over transitions
    2. Integrability, and the noise has integral zero over the sets of
       the past
    3. Examples

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Notations Subsets CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs
  AbsTriangle.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import FiniteTypes FiniteSum FiniteSumRing.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel
  MeasurableReal Integrable IndicatorReal CondExpRealFactor.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation FiniteLebesgue Filtration
  Martingale.
From Quince.MDP Require Import Pmf PmfExpectation StationaryNorm ChainMixing
  FiniteSelect LinearTDSample LinearTDIterates ChainProcess ChainStepNoise
  LinearTDPoisson LinearTDChainStep LinearTDChainBound LinearTDChainIterates.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
Section ChainNoise.

  Context {X : Type} `{Finite X} (t : X -> Pmf X) {m : nat} {δ : R} {ν : Pmf X} (hd : doeblin t m δ ν)
    (hm : (1 <= m)%nat) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (d : Pmf X) (r : X -> R) (γ : R) {n : nat}
    (φ : X -> Fin n -> R) (θs : Fin n -> R).
  Context {Ω : Type} `{IsSigmaAlgebra Ω} (P : (Ω -> HProp) -> R) (F : nat -> (Ω -> HProp) -> Type)
    `{!IsFiltration F} (s : nat -> Ω -> X) (alpha : nat -> R) (θ0 : Fin n -> R)
    (ha0 : forall k, 0 ≤ alpha k).

  Local Notation ev := (chain_event s).
  Local Notation HH hst := (td_H t hd hm hδ hδ1 d r γ φ θs hst).
  Local Notation θ := (td_iter r γ φ (chain_pair s) alpha θ0).
  Local Notation mu := (pmeasure P).
  Local Notation chain_iter_measurable hs := (LinearTDChainIterates.chain_iter_measurable r γ φ F s alpha θ0 hs).
  Local Notation chain_step_ind := (ChainStepNoise.chain_step_ind t s).
  Local Notation chain_center_select := (ChainStepNoise.chain_center_select t).
  Local Notation chain_step_ind_measurable hs := (ChainStepNoise.chain_step_ind_measurable t F s hs).
  Local Notation chain_step_ind_abs := (ChainStepNoise.chain_step_ind_abs t s).
  Local Notation integrable_step_factor hs := (ChainStepNoise.integrable_step_factor t P F s hs).
  Local Notation chain_step_ind_sets hs hmk := (ChainStepNoise.chain_step_ind_sets t P F s hs hmk).

  (** * 1. The noise as a sum over transitions *)

  (** [q(θ, x, y) = (θ - θs)ᵀ d(θ, (x, y)) + H(θ, y)]. *)
  Definition td_chain_q `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : is_stationary d t)
      (th : Fin n -> R) (x y : X) : R := td_inner r γ φ θs th (x, y) + (HH hst) th y.

  (** The noise of [LinearTDChainStep] is [q] less its mean given the state. *)
  Lemma td_noise_q `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : is_stationary d t) (th : Fin n -> R) (x y : X)
    : td_M1 t r γ φ θs th x y + td_M2 t hd hm hδ hδ1 d r γ φ θs hst th x y
      = (td_chain_q hst) th x y - chain_expect t (td_chain_q hst th x) x.
  Proof.
    set (c1 := dot (fun i => th i - θs i) (td_cond t r γ φ th x)).
    set (c2 := chain_expect t ((HH hst) th) x).
    set (M1 := td_M1 t r γ φ θs th x). set (M2 := td_M2 t hd hm hδ hδ1 d r γ φ θs hst th x).
    assert (e : td_chain_q hst th x = fun y' => M1 y' + M2 y' + (c1 + c2)).
    { apply path_forall. intro y'. unfold M1, M2, td_chain_q, td_M2, td_M1, td_inner.
      rewrite dot_minus_r. unfold c1, c2. cring_paths. }
    pose proof (td_M1_mean t r γ φ θs th x) as h1.
    pose proof (td_M2_mean t hd hm hδ hδ1 d r γ φ θs hst th x) as h2.
    fold M1 in h1. fold M2 in h2.
    rewrite e. unfold chain_expect in *.
    rewrite (pmf_expect_plus (t x) (fun y' => M1 y' + M2 y') (fun _ => c1 + c2)),
      (pmf_expect_plus (t x) M1 M2), pmf_expect_const, h1, h2.
    cring_paths.
  Qed.

  (** The noise at step [k]. *)
  Definition td_chain_noise `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : is_stationary d t) (k : nat) (z : Ω) : R
    := td_M1 t r γ φ θs (θ k z) (s k z) (s (S k) z)
       + td_M2 t hd hm hδ hδ1 d r γ φ θs hst (θ k z) (s k z) (s (S k) z).

  Lemma td_chain_noise_select `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : is_stationary d t) (k : nat) (z : Ω)
    : td_chain_noise hst k z = fsum (fun x => fsum (fun y => chain_step_ind k x y z * (td_chain_q hst) (θ k z) x y)).
  Proof.
    unfold td_chain_noise. rewrite (td_noise_q hst). exact (chain_center_select _ _ _).
  Qed.

  (** * 2. Integrability, and the noise has integral zero over the sets of the past *)

  (** A deterministic bound on [q(θₖ, x, y)]. *)
  Definition td_chain_q_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : is_stationary d t) (k : nat) : R
    := td_K0 r γ φ θs + (1 + td_K1 γ φ) * td_bound r γ φ alpha θ0 θs k
       + td_KH t hd hm hδ hδ1 d r γ φ θs hst * (1 + td_bound r γ φ alpha θ0 θs k).

  Lemma td_chain_q_abs `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : is_stationary d t)
      (k : nat) (x y : X) (z : Ω) : Rabs (td_chain_q hst (θ k z) x y) ≤ (td_chain_q_bound hst) k.
  Proof.
    unfold td_chain_q, td_chain_q_bound.
    pose proof (td_inner_abs_le r γ φ θs (θ k z) (x, y)) as h1.
    pose proof (td_H_bound t hd hm hδ hδ1 d r γ φ θs hst (θ k z) y) as h2.
    pose proof (td_bound_ge r γ φ (chain_pair s) alpha θ0 θs ha0 k z) as hb.
    pose proof (td_K1_nonneg γ φ) as k1.
    pose proof (td_KH_nonneg t hd hm hδ hδ1 d r γ φ θs hst) as kh.
    set (KH := td_KH t hd hm hδ hδ1 d r γ φ θs hst) in *.
    set (HV := (HH hst) (θ k z) y) in *.
    set (V := dot (fun i => θ k z i - θs i) (fun i => θ k z i - θs i)) in *.
    set (B := td_bound r γ φ alpha θ0 θs k) in *.
    set (K1 := td_K1 γ φ) in *.
    assert (p1 : 0 ≤ 1 + K1) by linarith.
    pose proof (Rmult_le_compat_l _ _ _ p1 hb) as q1.
    assert (hb' : 1 + V ≤ 1 + B) by linarith.
    pose proof (Rmult_le_compat_l _ _ _ kh hb') as q2.
    refine (Rle_trans _ _ _ (Rabs_triang _ _) _). linarith.
  Qed.

  Lemma td_chain_q_measurable `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : is_stationary d t) (hs : forall k x, F k (chain_event s k x)) (k : nat) (x y : X)
    : @IsMeasurableMap Ω R (F k) _ (fun z => (td_chain_q hst) (θ k z) x y).
  Proof.
    pose proof (@measurable_td_inner _ _ Ω (F k) (filtration_sigma k) X r γ n φ (fun z => θ k z)
                  ((chain_iter_measurable hs) k) θs (x, y)) as h1.
    pose proof (@measurable_td_H Ω (F k) (filtration_sigma k) X _ t m δ ν hd hm hδ hδ1 d r γ n φ θs (fun z => θ k z) _
                  _ hst ((chain_iter_measurable hs) k) y) as h2.
    exact (@measurable_real_plus Ω (F k) (filtration_sigma k) _ _ _ _ h1 h2).
  Qed.

  Lemma td_chain_noise_integrable `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : is_stationary d t) `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (hs : forall k x, F k (chain_event s k x)) (k : nat) : IsIntegrable mu (td_chain_noise hst k).
  Proof.
    rewrite (path_forall _ _ (td_chain_noise_select hst k)).
    refine (integrable_fsum mu _ (fun x => integrable_fsum mu _ (fun y => _))).
    exact ((integrable_step_factor hs) k x y _ (td_chain_q_measurable hst hs k x y) _ (td_chain_q_abs hst k x y)).
  Qed.

  (** The noise of linear TD along the chain has integral zero over every set of [F k]. *)
  Theorem td_chain_noise_sets `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : is_stationary d t) `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (hs : forall k x, F k (chain_event s k x))
      (hmk : forall k x y U, F k U
           -> P (U ⊓ chain_event s k x ⊓ chain_event s (S k) y) = P (U ⊓ chain_event s k x) * chain_prob t x y)
      (k : nat) (U : Ω -> HProp) (u : F k U)
    : sint mu U (td_chain_noise hst k) = 0.
  Proof.
    pose proof (@measurable_rind Ω (F k) (filtration_sigma k) _ _ U u) as mU.
    set (W := fun x y z => (td_chain_q hst) (θ k z) x y * rind U z).
    assert (mW : forall x y, @IsMeasurableMap Ω R (F k) _ (W x y)).
    { intros x y.
      exact (@measurable_real_mult Ω (F k) (filtration_sigma k) _ _ _ _ (td_chain_q_measurable hst hs k x y) mU). }
    assert (hW : forall x y z, Rabs (W x y z) ≤ (td_chain_q_bound hst) k).
    { intros x y z. unfold W. rewrite Rabs_mult.
      pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos (td_chain_q hst (θ k z) x y)) (rind_abs U z)) as h.
      rewrite Rmult_1_r in h. exact (Rle_trans _ _ _ h (td_chain_q_abs hst k x y z)). }
    pose proof (fun x y => (integrable_step_factor hs) k x y _ (mW x y) _ (hW x y)) as iW.
    assert (e : (fun z => (td_chain_noise hst) k z * rind U z)
                = fun z => fsum (fun x => fsum (fun y => chain_step_ind k x y z * W x y z))).
    { apply path_forall. intro z. rewrite (td_chain_noise_select hst), fsum_mult_r. apply fsum_ext. intro x.
      rewrite fsum_mult_r. apply fsum_ext. intro y. unfold W. cring_paths. }
    unfold sint. rewrite e.
    rewrite (integral_fsum mu _ (fun x => integrable_fsum mu _ (fun y => iW x y))).
    rewrite <- (fsum_zero (X := X)). apply fsum_ext. intro x.
    rewrite (integral_fsum mu _ (fun y => iW x y)).
    rewrite <- (fsum_zero (X := X)). apply fsum_ext. intro y.
    pose proof ((chain_step_ind_measurable hs) k x y).
    pose proof (integrable_bounded P (chain_step_ind k x y) 1 (chain_step_ind_abs k x y)).
    exact (integral_factor_of_sets mu (F k) (filtration_sigma k) (filtration_sub k) _
             ((chain_step_ind_sets hs hmk) k x y) _ (mW x y)).
  Qed.

End ChainNoise.

(** * 3. Examples *)

Section Examples.

  Context {X : Type} `{Finite X} (t : X -> Pmf X) {m : nat} {δ : R} {ν : Pmf X} (hd : doeblin t m δ ν)
    (hm : (1 <= m)%nat) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (d : Pmf X) (r : X -> R) (γ : R)
    (φ : X -> Fin 0 -> R) (θs : Fin 0 -> R).

  (** With no features both parts of [q] are empty sums. *)
  Example td_chain_q_no_features `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : is_stationary d t) (th : Fin 0 -> R) (x y : X)
    : td_chain_q t hd hm hδ hδ1 d r γ φ θs hst th x y = 0 + 0
    := idpath.

End Examples.
