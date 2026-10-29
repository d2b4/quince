(** The iterates of linear TD along a chain. The iterates of
    [MDP/LinearTDIterates] are driven by the transition [(sₖ, sₖ₊₁)] of a
    chain [sₖ] of [MDP/ChainProcess]; its events lie in [Fₖ₊₁], so
    [θₖ] is known at time [k]. The perturbation [H(θ, x)] of
    [MDP/LinearTDChainStep] is a polynomial in the coordinates of [θ],
    so [H(θₖ, sₖ)] is measurable; it is bounded by
    [KH (1 + |θₖ - θs|²)] ([MDP/LinearTDChainBound]) and the iterates are
    bounded at each step, so it is integrable. The constants [KH] and
    [KR] of [LinearTDChainBound] are non-negative.

    Original, following J. N. Tsitsiklis and B. Van Roy, *An analysis of
    temporal-difference learning with function approximation* (IEEE
    Transactions on Automatic Control, 1997), section VI; nothing
    copied.

    Contents:
    1. Measurability of the perturbation
    2. The iterates along the chain
    3. The perturbation along the chain is integrable
    4. Examples

    Layer: MDP.
    Dependencies: LinearTDChainBound, LinearTDChainStep,
    LinearTDPoisson, ChainPoissonFinite, ChainProcess, LinearTDIterates,
    LinearTDSample, LinearTDMean, StationaryNorm, ChainMixing, Pmf;
    LinearAlgebra DotProduct; Probability Filtration, FiniteLebesgue,
    LebesgueExpectation, ProbabilityMeasure; Measure MeasurableSelect,
    Integrable, MeasurableConst, MeasurableReal, Measure, Borel, MeasurableMap,
    SigmaAlgebra; Numbers Linarith; Reals Axioms, Derived, Ring, Order,
    Inequalities; Hierarchy Operations, Notations, Orders, HPropLattice,
    Subsets, FinInduction, FinNat, FinSeq, FinSets; Combinatorics
    FiniteTypes; HoTT Basics, Types, ExcludedMiddle, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinNat FinInduction FinSeq
  Operations Notations Orders HPropLattice Subsets.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel Measure MeasurableReal MeasurableConst Integrable
  MeasurableSelect.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation FiniteLebesgue Filtration.
From Quince.MDP Require Import Pmf StationaryNorm ChainMixing LinearTDMean LinearTDSample LinearTDIterates
  ChainProcess ChainPoissonFinite LinearTDPoisson LinearTDChainStep LinearTDChainBound.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. Measurability of the perturbation *)

Section Measurability.

  Context `{Univalence} `{ExcludedMiddle} {Ω : Type} `{Measurable Ω} `{!IsSigmaAlgebra Ω}
    {X : Type} `{Finite X} (t : X -> Pmf X) {m : nat} {δ : R} {ν : Pmf X}
    (hd : doeblin t m δ ν) (hm : (1 <= m)%nat) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (d : Pmf X)
    (hst : is_stationary d t) (r : X -> R) (γ : R) {n : nat} (φ : X -> Fin n -> R)
    (θs : Fin n -> R) (Θ : Ω -> Fin n -> R) (mΘ : forall j, IsMeasurableMap (fun z => Θ z j)).

  Lemma measurable_td_H (y : X) : IsMeasurableMap (fun z => td_H t hd hm hδ hδ1 d hst r γ φ θs (Θ z) y).
  Proof.
    pose proof (fun j => measurable_sum_fin_real n
                  (fun i z => poisson_centred t hd hm hδ hδ1 d hst (td_coef_A t γ φ j i) y * Θ z i)
                  (fun i => _)) as h.
    unfold td_H, td_poisson, dot.
    exact (measurable_sum_fin_real n _ (fun j => _)).
  Qed.

End Measurability.

(** The transition at step [k] of a chain: [(sₖ, sₖ₊₁)]. *)
Definition chain_pair {Ω X : Type} (s : nat -> Ω -> X) (k : nat) (z : Ω) : X * X := (s k z, s (S k) z).

Section ChainIterates.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{Finite X} (t : X -> Pmf X) {m : nat} {δ : R}
    {ν : Pmf X} (hd : doeblin t m δ ν) (hm : (1 <= m)%nat) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (d : Pmf X)
    (hst : is_stationary d t) (r : X -> R) (γ : R) {n : nat} (φ : X -> Fin n -> R)
    (θs : Fin n -> R).
  Context {Ω : Type} `{IsSigmaAlgebra Ω} (P : (Ω -> HProp) -> R) `{!IsProbabilityMeasure P}
    (F : nat -> (Ω -> HProp) -> Type) `{!IsFiltration F} (s : nat -> Ω -> X)
    (hs : forall k x, F k (chain_event s k x)) (alpha : nat -> R) (θ0 : Fin n -> R)
    (ha0 : forall k, 0 ≤ alpha k).

  Local Notation ev := (chain_event s).
  Local Notation HH := (td_H t hd hm hδ hδ1 d hst r γ φ θs).
  Local Notation θ := (td_iter r γ φ (chain_pair s) alpha θ0).
  Local Notation KH := (td_KH t hd hm hδ hδ1 d hst r γ φ θs).
  Local Notation mu := (pmeasure P).

  (** * 2. The iterates along the chain *)

  (** The event [(sₖ, sₖ₊₁) = (x, y)] is known at time [k + 1]. *)
  Lemma chain_pair_event (k : nat) (xy : X * X) : F (S k) (td_event (chain_pair s) k xy).
  Proof.
    destruct xy as [x y].
    assert (e : td_event (chain_pair s) k (x, y) = ev k x ⊓ ev (S k) y).
    { apply path_subset; intro z.
      - intro p. exact (ap fst p, ap snd p).
      - intros [p q]. exact (path_prod' p q). }
    rewrite e.
    exact (@measurable_meet Ω (F (S k)) (filtration_sigma (S k)) _ _ _ _
             (filtration_le F k (S k) (leq_succ_r (leq_refl k)) _ (hs k x)) (hs (S k) y)).
  Qed.

  Lemma chain_iter_measurable (k : nat) (j : Fin n) : @IsMeasurableMap Ω R (F k) _ (fun z => θ k z j).
  Proof. exact (td_iter_measurable r γ φ F (chain_pair s) alpha θ0 chain_pair_event k j). Qed.

  (** * 3. The perturbation along the chain is integrable *)

  Lemma td_KH_nonneg : 0 ≤ KH.
  Proof.
    pose proof (td_KA_nonneg t hd hm hδ hδ1 d hst γ φ). pose proof (td_KG_nonneg t hd hm hδ hδ1 d hst r γ φ θs).
    unfold td_KH.
    set (a := td_KA t hd hm hδ hδ1 d hst γ φ) in *. set (g := td_KG t hd hm hδ hδ1 d hst r γ φ θs) in *.
    linarith.
  Qed.

  Lemma td_KR_nonneg : 0 ≤ td_KR t hd hm hδ hδ1 d hst r γ φ θs.
  Proof.
    pose proof (td_KA_nonneg t hd hm hδ hδ1 d hst γ φ). pose proof (td_KG_nonneg t hd hm hδ hδ1 d hst r γ φ θs).
    pose proof (td_K0_nonneg r γ φ θs). pose proof (td_K1_nonneg γ φ).
    unfold td_KR.
    set (a := td_KA t hd hm hδ hδ1 d hst γ φ) in *. set (g := td_KG t hd hm hδ hδ1 d hst r γ φ θs) in *.
    set (k0 := td_K0 r γ φ θs) in *. set (k1 := td_K1 γ φ) in *.
    assert (p : 0 ≤ (3 + a) * (k0 + k1)) by (apply Rmult_le_pos; linarith).
    linarith.
  Qed.

  (** [H(θₖ, sₖ)] is bounded and measurable, so integrable. *)
  Lemma td_chain_H_integrable (k : nat) : IsIntegrable mu (fun z => HH (θ k z) (s k z)).
  Proof.
    pose proof (td_iter_measurable_all r γ φ F (chain_pair s) alpha θ0 chain_pair_event k) as mθ.
    pose proof (measurable_select (s k) (chain_event_measurable F s hs k) (fun x z => HH (θ k z) x)
                  (fun x => measurable_td_H t hd hm hδ hδ1 d hst r γ φ θs (fun z => θ k z) mθ x)) as mH.
    refine (integrable_bounded P _ (KH * (1 + td_bound r γ φ alpha θ0 θs k))
              (fun z => _)).
    refine (Rle_trans _ _ _ (td_H_bound t hd hm hδ hδ1 d hst r γ φ θs (θ k z) (s k z)) _).
    apply Rmult_le_compat_l; [exact td_KH_nonneg |].
    pose proof (td_bound_ge r γ φ (chain_pair s) alpha θ0 θs ha0 k z). linarith.
  Qed.

End ChainIterates.

(** * 4. Examples *)

Example chain_pair_at {Ω X : Type} (s : nat -> Ω -> X) (z : Ω) : chain_pair s 2%nat z = (s 2%nat z, s 3%nat z)
  := idpath.

