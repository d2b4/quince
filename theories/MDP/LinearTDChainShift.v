(** The shifted Lyapunov function of linear TD along a chain. With
    [Vₖ = |θₖ - θs|²] and the perturbed function
    [Wₖ = Vₖ + 2αₖ H(θₖ, sₖ)] of [MDP/LinearTDChainSets], the bound
    [|H(θ, x)| ≤ KH (1 + |θ - θs|²)] of [MDP/LinearTDChainBound] makes
    [Uₖ = Wₖ + 2 KH αₖ] lie between [Vₖ / 2] and [2 Vₖ + 4 KH αₖ] when
    [4 KH αₖ ≤ 1]; it is integrable and adapted. For non-increasing
    steps [Uₖ₊₁ - Wₖ₊₁ ≤ Uₖ - Wₖ], so on every set of [Fₖ]
    [∫ Uₖ₊₁ ≤ ∫ (Uₖ - αₖ (1 - γ) c Vₖ + βₖ)] when
    [βₖ ≤ αₖ (1 - γ) c], the term [βₖ Vₖ] of [LinearTDChainSets] being
    absorbed by half the drift. [MDP/LinearTDChainConverge] applies the
    Robbins-Siegmund lemma to [Uₖ].

    Original, following J. N. Tsitsiklis and B. Van Roy, *An analysis of
    temporal-difference learning with function approximation* (IEEE
    Transactions on Automatic Control, 1997), section VI, and A.
    Benveniste, M. Métivier and P. Priouret, *Adaptive Algorithms and
    Stochastic Approximations*, part II, chapter 2; nothing copied.

    Contents:
    1. The shifted function
    2. One step, on the sets of the past
    3. Examples

    Layer: MDP.
    Dependencies: LinearTDChainSets, LinearTDChainIterates,
    LinearTDChainBound, LinearTDChainStep, ChainProcess,
    LinearTDIterates, LinearTDSample, LinearTDMean, FiniteSelect,
    StationaryNorm, ChainMixing, Pmf; LinearAlgebra DotProduct,
    EuclideanNorm; Probability RobbinsSiegmund, Martingale, Filtration,
    LebesgueExpectation, ProbabilityMeasure; Measure MeasurableSelect,
    IntegrableSets, IntegralLinear, IndicatorReal, Integrable,
    MeasurableReal, Measure, Borel, MeasurableMap, SigmaAlgebra; Numbers
    Linarith; Reals Axioms, Derived, Ring, Order, Inequalities, Abs;
    Hierarchy Operations, Notations, Orders, HPropLattice, Subsets,
    RangeSum, FinInduction, FinNat, FinSeq, FinSets; Combinatorics
    FiniteTypes; HoTT Basics, Types, ExcludedMiddle, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinNat FinInduction FinSeq
  Operations Notations Orders HPropLattice Subsets RangeSum.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel Measure MeasurableReal Integrable
  IndicatorReal IntegralLinear IntegrableSets MeasurableSelect.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Filtration Martingale
  RobbinsSiegmund.
From Quince.MDP Require Import Pmf StationaryNorm ChainMixing LinearTDMean FiniteSelect LinearTDSample
  LinearTDIterates ChainProcess LinearTDChainStep LinearTDChainBound LinearTDChainIterates
  LinearTDChainSets.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
Section ChainShift.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{Finite X} (t : X -> Pmf X) {m : nat} {δ : R}
    {ν : Pmf X} (hd : doeblin t m δ ν) (hm : (1 <= m)%nat) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (d : Pmf X)
    (hst : is_stationary d t) (r : X -> R) (γ : R) {n : nat} (φ : X -> Fin n -> R)
    (θs : Fin n -> R).
  Context {Ω : Type} `{IsSigmaAlgebra Ω} (P : (Ω -> HProp) -> R) `{!IsProbabilityMeasure P}
    (F : nat -> (Ω -> HProp) -> Type) `{!IsFiltration F} (s : nat -> Ω -> X)
    (hs : forall k x, F k (chain_event s k x))
    (hmk : forall k x y U, F k U
           -> P (U ⊓ chain_event s k x ⊓ chain_event s (S k) y) = P (U ⊓ chain_event s k x) * chain_prob t x y)
    (alpha : nat -> R) (θ0 : Fin n -> R) (ha0 : forall k, 0 ≤ alpha k)
    (hmon : forall k, alpha (S k) ≤ alpha k) (ha1 : forall k, alpha k ≤ 1).

  Local Notation HH := (td_H t hd hm hδ hδ1 d hst r γ φ θs).
  Local Notation θ := (td_iter r γ φ (chain_pair s) alpha θ0).
  Local Notation V k z := (dot (fun i => θ k z i - θs i) (fun i => θ k z i - θs i)).
  Local Notation W := (td_chain_W t hd hm hδ hδ1 d hst r γ φ θs s alpha θ0).
  Local Notation β := (td_chain_beta t hd hm hδ hδ1 d hst r γ φ θs alpha).
  Local Notation KH := (td_KH t hd hm hδ hδ1 d hst r γ φ θs).
  Local Notation mu := (pmeasure P).

  (** * 1. The shifted function *)

  (** [Uₖ = Wₖ + 2 KH αₖ]. *)
  Definition td_chain_U (k : nat) (z : Ω) : R := W k z + 2 * KH * alpha k.

  Local Notation U := td_chain_U.

  (** The coefficients [βₖ] of [LinearTDChainSets] are non-negative. *)
  Lemma td_chain_beta_nonneg (k : nat) : 0 ≤ β k.
  Proof.
    pose proof (td_K0_nonneg r γ φ θs) as k0. pose proof (td_K1_nonneg γ φ) as k1.
    pose proof (td_KR_nonneg t hd hm hδ hδ1 d hst r γ φ θs) as kr.
    pose proof (td_KH_nonneg t hd hm hδ hδ1 d hst r γ φ θs) as kh.
    pose proof (ha0 k) as a0. pose proof (ha0 (S k)) as a1. pose proof (hmon k) as am.
    unfold td_chain_beta.
    set (q0 := td_K0 r γ φ θs) in *. set (q1 := td_K1 γ φ) in *.
    set (q2 := td_KR t hd hm hδ hδ1 d hst r γ φ θs) in *. set (q3 := KH) in *.
    set (b0 := alpha k) in *. set (b1 := alpha (S k)) in *. clear hmk hs.
    assert (p1 : 0 ≤ b0 * b0 * (q0 + q1)) by (apply Rmult_le_pos; [exact (Rmult_le_pos _ _ a0 a0) | linarith]).
    pose proof (Rmult_le_pos _ _ (Rmult_le_pos _ _ a1 a0) kr) as p2.
    assert (p3 : 0 ≤ (b0 - b1) * q3) by (apply Rmult_le_pos; linarith).
    linarith.
  Qed.

  Context (hsmall : forall k, 4 * KH * alpha k ≤ 1).

  Lemma td_chain_U_bounds (k : nat) (z : Ω) : V k z ≤ 2 * U k z /\ U k z ≤ 2 * V k z + 4 * KH * alpha k.
  Proof.
    pose proof (td_H_bound t hd hm hδ hδ1 d hst r γ φ θs (θ k z) (s k z)) as hb.
    pose proof (dot_self_nonneg (fun i => θ k z i - θs i)) as v0.
    pose proof (td_KH_nonneg t hd hm hδ hδ1 d hst r γ φ θs) as kh0.
    pose proof (ha0 k) as a0. pose proof (hsmall k) as hk.
    unfold td_chain_U, td_chain_W.
    set (h := HH (θ k z) (s k z)) in *. set (v := V k z) in *. set (a := alpha k) in *.
    set (kh := KH) in *.
    pose proof (Rle_abs h) as l1. pose proof (Rle_abs (- h)) as l2. rewrite Rabs_Ropp in l2.
    assert (lo : - (kh * (1 + v)) ≤ h) by linarith.
    assert (hi : h ≤ kh * (1 + v)) by linarith.
    pose proof (Rmult_le_compat_l _ _ _ a0 lo) as q1.
    pose proof (Rmult_le_compat_l _ _ _ a0 hi) as q2.
    pose proof (Rmult_le_compat_r _ _ _ v0 hk) as q3.
    assert (e1 : a * - (kh * (1 + v)) = - (a * kh) - a * kh * v) by ring_paths.
    assert (e2 : a * (kh * (1 + v)) = a * kh + a * kh * v) by ring_paths.
    assert (e3 : 4 * kh * a * v = 4 * (a * kh * v)) by ring_paths.
    assert (e4 : 2 * a * h = 2 * (a * h)) by ring_paths.
    assert (e5 : 2 * kh * a = 2 * (a * kh)) by ring_paths.
    assert (e6 : 4 * kh * a = 4 * (a * kh)) by ring_paths.
    rewrite e1 in q1. rewrite e2 in q2. rewrite e3 in q3. rewrite e4, e5, e6.
    split; linarith.
  Qed.

  Lemma td_chain_U_nonneg (k : nat) (z : Ω) : 0 ≤ U k z.
  Proof.
    pose proof (dot_self_nonneg (fun i => θ k z i - θs i)). pose proof (fst (td_chain_U_bounds k z)).
    linarith.
  Qed.

  #[local] Instance td_chain_V_integrable (k : nat) : IsIntegrable mu (fun z => V k z)
    := td_dist_integrable r γ φ P F (chain_pair s) alpha θ0 (chain_pair_event F s hs) θs ha0 k.

  #[local] Instance td_chain_U_integrable (k : nat) : IsIntegrable mu (U k).
  Proof.
    pose proof (td_chain_H_integrable t hd hm hδ hδ1 d hst r γ φ θs P F s hs alpha θ0 ha0 k).
    unfold td_chain_U, td_chain_W. exact _.
  Qed.

  Lemma td_chain_V_adapted (k : nat) : @IsMeasurableMap Ω R (F k) _ (fun z => V k z).
  Proof.
    exact (@measurable_td_dist _ _ Ω (F k) (filtration_sigma k) n (fun z => θ k z)
             (chain_iter_measurable r γ φ F s hs alpha θ0 k) θs).
  Qed.

  Lemma td_chain_U_adapted (k : nat) : @IsMeasurableMap Ω R (F k) _ (U k).
  Proof.
    pose proof (@measurable_select _ _ Ω (F k) (filtration_sigma k) X _ (s k) (hs k)
                  (fun x z => HH (θ k z) x)
                  (fun x => @measurable_td_H _ _ Ω (F k) (filtration_sigma k) X _ t m δ ν hd hm hδ hδ1 d hst
                              r γ n φ θs (fun z => θ k z) (chain_iter_measurable r γ φ F s hs alpha θ0 k) x))
      as mH.
    exact (@measurable_real_plus _ _ Ω (F k) (filtration_sigma k) (W k) (fun _ => 2 * KH * alpha k)
             (@measurable_real_plus _ _ Ω (F k) (filtration_sigma k) (fun z => V k z)
                (fun z => 2 * alpha k * HH (θ k z) (s k z)) (td_chain_V_adapted k)
                (@measurable_real_scal _ _ Ω (F k) (filtration_sigma k) (2 * alpha k) _ mH))
             (@measurable_real_const _ _ Ω (F k) (filtration_sigma k) _)).
  Qed.

  (** * 2. One step, on the sets of the past *)

  Context (hγ : 0 ≤ γ) (hγ1 : γ < 1) (c : R) (hc : forall u, c * dot u u ≤ wnorm2 d (feat φ u))
    (hfix : is_td_fixed d t r γ φ θs).

  (** On every set of [F k],
      [∫ Uₖ₊₁ ≤ ∫ (Uₖ - αₖ (1 - γ) c Vₖ + βₖ)]. *)
  Theorem td_chain_U_sets (hβ : forall k, β k ≤ alpha k * ((1 - γ) * c)) (k : nat) (A : Ω -> HProp)
    (a : F k A)
    : sint mu A (U (S k)) ≤ sint mu A (fun z => U k z - alpha k * ((1 - γ) * c) * V k z + β k).
  Proof.
    set (b := β k) in *. pose proof (hβ k : b ≤ _) as hb. pose proof (filtration_sub k A a) as mA.
    pose proof (td_chain_sets t hd hm hδ hδ1 d hst r γ φ θs P F s hs hmk alpha θ0 ha0 hmon ha1 hγ
                  (Rlt_le_incl _ _ hγ1) c hc hfix k A a
                : sint mu A (W (S k))
                  ≤ sint mu A (fun z => W k z - 2 * alpha k * ((1 - γ) * c) * V k z + b * (1 + V k z)))
      as h.
    pose proof (td_chain_H_integrable t hd hm hδ hδ1 d hst r γ φ θs P F s hs alpha θ0 ha0).
    set (f := fun z => W k z - 2 * alpha k * ((1 - γ) * c) * V k z + b * (1 + V k z)) in *.
    set (e := 2 * KH * alpha (S k)).
    assert (iW : IsIntegrable mu (W (S k))) by (unfold td_chain_W; exact _).
    assert (if_ : IsIntegrable mu f) by (unfold f, b, td_chain_W; exact _).
    assert (e1 : sint mu A (U (S k)) = sint mu A (W (S k)) + sint mu A (fun _ => e))
      by exact (sint_plus P A mA (W (S k)) (fun _ => e)).
    assert (e2 : sint mu A (fun z => f z + e) = sint mu A f + sint mu A (fun _ => e))
      by exact (sint_plus P A mA f (fun _ => e)).
    assert (m3 : sint mu A (fun z => f z + e)
                 ≤ sint mu A (fun z => U k z - alpha k * ((1 - γ) * c) * V k z + b)).
    { pose proof (integrable_mult_rind mu (fun z => f z + e) A mA).
      pose proof (integrable_mult_rind mu (fun z => U k z - alpha k * ((1 - γ) * c) * V k z + b) A mA).
      refine (integral_mono mu _ _ (fun z => Rmult_le_compat_r _ _ _ (rind_nonneg A z) _)).
      pose proof (dot_self_nonneg (fun i => θ k z i - θs i)) as v0.
      pose proof (Rmult_le_compat_r _ _ _ v0 hb) as q1.
      pose proof (td_KH_nonneg t hd hm hδ hδ1 d hst r γ φ θs) as kh0.
      pose proof (Rmult_le_compat_l _ _ _ kh0 (hmon k)) as q2.
      unfold f, e, td_chain_U.
      set (v := V k z) in *. set (w := W k z). set (κ := (1 - γ) * c) in *.
      set (a0 := alpha k) in *. set (a1 := alpha (S k)) in *. set (kh := KH) in *.
      assert (r1 : 2 * a0 * κ * v = 2 * (a0 * κ * v)) by ring_paths.
      assert (r2 : b * (1 + v) = b + b * v) by ring_paths.
      assert (r3 : 2 * kh * a1 = 2 * (kh * a1)) by ring_paths.
      assert (r4 : 2 * kh * a0 = 2 * (kh * a0)) by ring_paths.
      rewrite r1, r2, r3, r4. linarith. }
    rewrite e1. rewrite e2 in m3. exact (Rle_trans _ _ _ (Rplus_le_compat_r _ _ _ h) m3).
  Qed.

End ChainShift.

(** * 3. Examples *)

Section Examples.

  Context {X : Type} `{Finite X} (t : X -> Pmf X) {m : nat} {δ : R} {ν : Pmf X}
    (hd : doeblin t m δ ν) (hm : (1 <= m)%nat) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (d : Pmf X)
    (hst : is_stationary d t) (r : X -> R) (γ : R) {n : nat} (φ : X -> Fin n -> R) (θs : Fin n -> R).

  (** With step sizes zero the shift is [2 KH · 0]. *)
  Example td_chain_U_zero {Ω : Type} (s : nat -> Ω -> X) (θ0 : Fin n -> R) (k : nat) (z : Ω)
    : td_chain_U t hd hm hδ hδ1 d hst r γ φ θs s (fun _ => 0) θ0 k z
      = td_chain_W t hd hm hδ hδ1 d hst r γ φ θs s (fun _ => 0) θ0 k z
        + 2 * td_KH t hd hm hδ hδ1 d hst r γ φ θs * 0
    := idpath.

End Examples.
