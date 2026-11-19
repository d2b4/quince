(** Linear TD along a chain satisfies an almost-supermartingale
    inequality for the perturbed Lyapunov function
    [Wₖ = |θₖ - θs|² + 2αₖ H(θₖ, sₖ)], with [H] the perturbation of
    [MDP/LinearTDChainStep]. For step sizes with
    [0 ≤ αₖ₊₁ ≤ αₖ ≤ 1], the one-step identity of [LinearTDChainStep],
    the drift of [MDP/LinearTDSample] at a TD fixed point [θs] and the
    bound of [MDP/LinearTDChainBound] on the remainder give, pointwise,
    [Wₖ₊₁ ≤ Wₖ - 2αₖ (1 - γ) c Vₖ + βₖ (1 + Vₖ) + 2αₖ Nₖ] with
    [Vₖ = |θₖ - θs|²], [Nₖ] the noise of [MDP/LinearTDChainNoise] and
    [βₖ = αₖ² (K₀ + K₁) + 2 (αₖ₊₁ αₖ KR + (αₖ - αₖ₊₁) KH)]. The noise has
    integral zero over the sets of [Fₖ], so on every such set
    [∫ Wₖ₊₁ ≤ ∫ (Wₖ - 2αₖ (1 - γ) c Vₖ + βₖ (1 + Vₖ))]. With [Σ αₖ²]
    bounded, [Σ βₖ] is bounded too, since [αₖ₊₁ αₖ ≤ αₖ²] and the sum of
    [αₖ - αₖ₊₁] telescopes.

    Original, following J. N. Tsitsiklis and B. Van Roy, *An analysis of
    temporal-difference learning with function approximation* (IEEE
    Transactions on Automatic Control, 1997), section VI, and A.
    Benveniste, M. Métivier and P. Priouret, *Adaptive Algorithms and
    Stochastic Approximations*, part II, chapter 2; nothing copied.

    Contents:
    1. The perturbed Lyapunov function is integrable
    2. One step, pointwise
    3. One step, on the sets of the past
    4. The coefficients are summable
    5. Examples

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Notations Subsets RangeSum CRingTactic.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Reals Require Import Axioms Derived Inequalities Abs.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import SigmaAlgebra Borel Integrable IndicatorReal
  IntegralLinear IntegrableSets.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation
  Filtration Martingale.
From Quince.MDP Require Import Pmf StationaryNorm ChainMixing LinearTDMean
  LinearTDSample LinearTDIterates ChainProcess LinearTDChainStep
  LinearTDChainBound LinearTDChainIterates LinearTDChainNoise.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
Section ChainSets.

  Context {X : Type} `{Finite X} (t : X -> Pmf X) {m : nat} {δ : R} {ν : Pmf X} (hd : doeblin t m δ ν)
    (hm : (1 <= m)%nat) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (d : Pmf X) (r : X -> R) (γ : R) {n : nat}
    (φ : X -> Fin n -> R) (θs : Fin n -> R).
  Context {Ω : Type} `{IsSigmaAlgebra Ω} (P : (Ω -> HProp) -> R) (F : nat -> (Ω -> HProp) -> Type)
    `{!IsFiltration F} (s : nat -> Ω -> X) (alpha : nat -> R) (θ0 : Fin n -> R)
    (ha0 : forall k, 0 ≤ alpha k) (hmon : forall k, alpha (S k) ≤ alpha k)
    (ha1 : forall k, alpha k ≤ 1).

  Local Notation HH hst := (td_H t hd hm hδ hδ1 d r γ φ θs hst).
  Local Notation θ := (td_iter r γ φ (chain_pair s) alpha θ0).
  Local Notation V k z := (dot (fun i => θ k z i - θs i) (fun i => θ k z i - θs i)).
  Local Notation N hst := (td_chain_noise t hd hm hδ hδ1 d r γ φ θs s alpha θ0 hst).
  Local Notation K0 := (td_K0 r γ φ θs).
  Local Notation K1 := (td_K1 γ φ).
  Local Notation KR hst := (td_KR t hd hm hδ hδ1 d r γ φ θs hst).
  Local Notation KH hst := (td_KH t hd hm hδ hδ1 d r γ φ θs hst).
  Local Notation mu := (pmeasure P).

  (** [Wₖ = |θₖ - θs|² + 2αₖ H(θₖ, sₖ)]. *)
  Definition td_chain_W `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : is_stationary d t)
      (k : nat) (z : Ω) : R := V k z + 2 * alpha k * (HH hst) (θ k z) (s k z).

  (** [βₖ = αₖ² (K₀ + K₁) + 2 (αₖ₊₁ αₖ KR + (αₖ - αₖ₊₁) KH)]. *)
  Definition td_chain_beta `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : is_stationary d t) (k : nat) : R
    := alpha k * alpha k * (K0 + K1) + 2 * (alpha (S k) * alpha k * (KR hst) + (alpha k - alpha (S k)) * (KH hst)).

  Local Notation W hst := (td_chain_W hst).
  Local Notation β hst := (td_chain_beta hst).

  (** * 1. The perturbed Lyapunov function is integrable *)

  #[local] Instance td_chain_dist_integrable `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hs : forall k x, F k (chain_event s k x))
      (k : nat) : IsIntegrable mu (fun z => V k z)
    := td_dist_integrable r γ φ P F (chain_pair s) alpha θ0 θs ha0 (chain_pair_event F s hs) k.

  #[local] Instance td_chain_W_integrable `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : is_stationary d t) `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (hs : forall k x, F k (chain_event s k x)) (k : nat) : IsIntegrable mu ((W hst) k).
  Proof.
    pose proof (td_chain_H_integrable t hd hm hδ hδ1 d r γ φ θs P F s alpha θ0 ha0 hst hs k). pose proof (td_chain_dist_integrable hs k). unfold td_chain_W. exact _. Qed.

  (** * 2. One step, pointwise *)

  Context (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (c : R) (hc : forall u, c * dot u u ≤ wnorm2 d (feat φ u))
    (hfix : is_td_fixed d t r γ φ θs).

  Theorem td_chain_pointwise `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : is_stationary d t) (k : nat) (z : Ω)
    : (W hst) (S k) z ≤ (W hst) k z - 2 * alpha k * ((1 - γ) * c) * V k z + (β hst) k * (1 + V k z) + 2 * alpha k * (N hst) k z.
  Proof.
    pose proof (td_chain_step t hd hm hδ hδ1 d r γ φ θs hst (alpha k) (alpha (S k)) (θ k z) (s k z)
                  (s (S k) z)) as e.
    pose proof (td_drift d t r γ φ hst hγ hγ1 c hc θs hfix (θ k z)) as hdr.
    pose proof (td_dir_bound r γ φ θs (θ k z) (s k z, s (S k) z)) as hb.
    pose proof (td_remainder_bound t hd hm hδ hδ1 d r γ φ θs hst (alpha k) (alpha (S k)) (θ k z) (s k z)
                  (s (S k) z) (ha0 (S k)) (hmon k) (ha1 k)) as hR.
    pose proof (Rle_trans _ _ _ (Rle_abs _) hR) as hR'. clear hR.
    unfold td_chain_W, td_chain_beta, td_chain_noise.
    change (θ (S k) z) with (td_next r γ φ (alpha k) (θ k z) (s k z) (s (S k) z)).
    rewrite e.
    pose proof (td_K0_nonneg r γ φ θs) as k0. pose proof (td_K1_nonneg γ φ) as k1.
    pose proof (ha0 k) as a0. pose proof (dot_self_nonneg (fun i => θ k z i - θs i)) as v0.
    (** Short names for the atoms, which the equations below use. *)
    set (a := alpha k) in *. set (a' := alpha (S k)) in *.
    set (Vk := V k z) in *.
    set (D := dot (fun i => θ k z i - θs i) (td_mean d t r γ φ (θ k z))) in *.
    set (G2 := dot (td_dir r γ φ (θ k z) (s k z, s (S k) z)) (td_dir r γ φ (θ k z) (s k z, s (S k) z))) in *.
    set (Rm := a' * (HH hst) (td_next r γ φ a (θ k z) (s k z) (s (S k) z)) (s (S k) z)
               - a * (HH hst) (θ k z) (s (S k) z)) in *.
    set (M := td_M1 t r γ φ θs (θ k z) (s k z) (s (S k) z)
              + td_M2 t hd hm hδ hδ1 d r γ φ θs hst (θ k z) (s k z) (s (S k) z)) in *.
    set (Hx := (HH hst) (θ k z) (s k z)) in *.
    set (κ := (1 - γ) * c) in *. set (kr := (KR hst)) in *. set (kh := (KH hst)) in *.
    set (q0 := K0) in *. set (q1 := K1) in *.
    set (T := (a' * a * kr + (a - a') * kh) * (1 + Vk)) in *.
    assert (aa : 0 ≤ 2 * a) by linarith.
    pose proof (Rmult_le_compat_l _ _ _ aa hdr) as c1.
    pose proof (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ a0 a0) hb) as c2.
    pose proof (Rmult_le_pos _ _ (Rmult_le_pos _ _ (Rmult_le_pos _ _ a0 a0) k0) v0) as c3.
    pose proof (Rmult_le_pos _ _ (Rmult_le_pos _ _ a0 a0) k1) as c4.
    assert (e1 : 2 * a * - (κ * Vk) = - (2 * a * κ * Vk)) by cring_paths.
    assert (e2 : a * a * (q0 + q1 * Vk) = a * a * q0 + a * a * q1 * Vk) by cring_paths.
    assert (e3 : (a * a * (q0 + q1) + 2 * (a' * a * kr + (a - a') * kh)) * (1 + Vk)
                 = a * a * q0 + a * a * q1 * Vk + (a * a * q0 * Vk + a * a * q1) + 2 * T)
      by (unfold T; cring_paths).
    rewrite e3. rewrite e1 in c1. rewrite e2 in c2. linarith.
  Qed.

  (** * 3. One step, on the sets of the past *)

  (** On every set of [F k],
      [∫ Wₖ₊₁ ≤ ∫ (Wₖ - 2αₖ (1 - γ) c Vₖ + βₖ (1 + Vₖ))]. *)
  Theorem td_chain_sets `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : is_stationary d t) `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (hs : forall k x, F k (chain_event s k x))
      (hmk : forall k x y U, F k U
           -> P (U ⊓ chain_event s k x ⊓ chain_event s (S k) y) = P (U ⊓ chain_event s k x) * chain_prob t x y)
      (k : nat) (A : Ω -> HProp) (a : F k A)
    : sint mu A ((W hst) (S k)) ≤ sint mu A (fun z => (W hst) k z - 2 * alpha k * ((1 - γ) * c) * V k z + (β hst) k * (1 + V k z)).
  Proof.
    pose proof (filtration_sub k A a) as mA.
    set (f := fun z => (W hst) k z - 2 * alpha k * ((1 - γ) * c) * V k z + (β hst) k * (1 + V k z)).
    pose proof (td_chain_noise_integrable t hd hm hδ hδ1 d r γ φ θs P F s alpha θ0 ha0 hst hs k) as iN.
    pose proof (td_chain_W_integrable hst hs k). pose proof (td_chain_W_integrable hst hs (S k)).
    pose proof (td_chain_dist_integrable hs k).
    assert (if_ : IsIntegrable mu f) by (unfold f; exact _).
    pose proof (td_chain_noise_sets t hd hm hδ hδ1 d r γ φ θs P F s alpha θ0 ha0 hst hs hmk k A a) as z0.
    assert (e : sint mu A (fun z => f z + 2 * alpha k * (N hst) k z) = sint mu A f + 2 * alpha k * sint mu A ((N hst) k)).
    { pose proof (integrable_mult_rind mu f A mA). pose proof (integrable_mult_rind mu ((N hst) k) A mA).
      unfold sint.
      assert (ef : (fun z => (f z + 2 * alpha k * (N hst) k z) * rind A z)
                   = fun z => f z * rind A z + 2 * alpha k * ((N hst) k z * rind A z)).
      { apply path_forall. intro z. cring_paths. }
      rewrite ef.
      change (expectation P (fun z => f z * rind A z + 2 * alpha k * ((N hst) k z * rind A z))
              = expectation P (fun z => f z * rind A z) + 2 * alpha k * expectation P (fun z => (N hst) k z * rind A z)).
      rewrite expectation_plus, expectation_scal; try exact _. reflexivity. }
    assert (iR : IsIntegrable mu (fun z => f z + 2 * alpha k * (N hst) k z)) by exact _.
    pose proof (integrable_mult_rind mu ((W hst) (S k)) A mA).
    pose proof (integrable_mult_rind mu (fun z => f z + 2 * alpha k * (N hst) k z) A mA).
    refine (Rle_trans _ _ _ (integral_mono mu _ _ (fun z => _)) _).
    - exact (Rmult_le_compat_r _ _ _ (rind_nonneg A z) (td_chain_pointwise hst k z)).
    - change (sint mu A (fun z => f z + 2 * alpha k * (N hst) k z) ≤ sint mu A f).
      rewrite e, z0. assert (q : sint mu A f + 2 * alpha k * 0 = sint mu A f) by cring_paths.
      rewrite q. exact (Rle_refl _).
  Qed.

  (** * 4. The coefficients are summable *)

  Theorem td_chain_beta_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : is_stationary d t)
      (S2 : R) (hS2 : forall T, sum_range (fun k => alpha k * alpha k) T ≤ S2) (T : nat)
    : sum_range (β hst) T ≤ (K0 + K1 + 2 * (KR hst)) * S2 + 2 * (KH hst) * alpha 0%nat.
  Proof.
    pose proof (td_K0_nonneg r γ φ θs) as k0. pose proof (td_K1_nonneg γ φ) as k1.
    pose proof (td_KR_nonneg t hd hm hδ hδ1 d r γ φ θs hst) as kr0.
    pose proof (td_KH_nonneg t hd hm hδ hδ1 d r γ φ θs hst) as kh0.
    set (q0 := K0) in *. set (q1 := K1) in *. set (kr := (KR hst)) in *. set (kh := (KH hst)) in *.
    set (Q := fun k => alpha k * alpha k).
    (** [Σ_{k<T} βₖ ≤ (K₀ + K₁ + 2 KR) Σ_{k<T} αₖ² + 2 KH (α₀ - α_T)]. *)
    assert (ind : forall T', sum_range (β hst) T'
                             ≤ (q0 + q1 + 2 * kr) * sum_range Q T' + 2 * kh * (alpha 0%nat - alpha T')).
    { intro T'. induction T' as [| T' IH].
      - change (0 ≤ (q0 + q1 + 2 * kr) * 0 + 2 * kh * (alpha 0%nat - alpha 0%nat)).
        assert (e : (q0 + q1 + 2 * kr) * 0 + 2 * kh * (alpha 0%nat - alpha 0%nat) = 0) by cring_paths.
        rewrite e. exact (Rle_refl _).
      - change (sum_range (β hst) T' + (β hst) T' ≤ (q0 + q1 + 2 * kr) * (sum_range Q T' + Q T')
                                         + 2 * kh * (alpha 0%nat - alpha T'.+1)).
        assert (eb : (β hst) T' = alpha T' * alpha T' * (q0 + q1)
                            + 2 * (alpha T'.+1 * alpha T' * kr + (alpha T' - alpha T'.+1) * kh))
          by reflexivity.
        rewrite eb. unfold Q.
        pose proof (ha0 T') as a0. pose proof (hmon T') as hm'.
        set (a := alpha T') in *. set (a' := alpha T'.+1) in *. set (a00 := alpha 0%nat) in *.
        set (SB := sum_range (β hst) T') in *. set (SQ := sum_range Q T') in *.
        pose proof (Rmult_le_compat_r _ _ _ (Rmult_le_pos _ _ a0 kr0) hm') as h1.
        assert (e1 : (q0 + q1 + 2 * kr) * (SQ + a * a)
                     = (q0 + q1 + 2 * kr) * SQ + a * a * (q0 + q1) + 2 * (a * (a * kr))) by cring_paths.
        assert (e2 : 2 * kh * (a00 - a') = 2 * kh * (a00 - a) + 2 * ((a - a') * kh)) by cring_paths.
        assert (e3 : a' * a * kr = a' * (a * kr)) by cring_paths.
        rewrite e1, e2, e3. linarith. }
    pose proof (ind T) as h. pose proof (hS2 T) as h2. fold Q in h2. pose proof (ha0 T) as aT.
    assert (c0 : 0 ≤ q0 + q1 + 2 * kr) by linarith.
    pose proof (Rmult_le_compat_l _ _ _ c0 h2) as h3.
    pose proof (Rmult_le_pos _ _ kh0 aT) as h4.
    assert (e : 2 * kh * (alpha 0%nat - alpha T) = 2 * kh * alpha 0%nat - 2 * (kh * alpha T)) by cring_paths.
    rewrite e in h. linarith.
  Qed.

End ChainSets.

(** * 5. Examples *)

Section Examples.

  Context {X : Type} `{Finite X} (t : X -> Pmf X) {m : nat} {δ : R} {ν : Pmf X} (hd : doeblin t m δ ν)
    (hm : (1 <= m)%nat) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (d : Pmf X) (r : X -> R) (γ : R) {n : nat}
    (φ : X -> Fin n -> R) (θs : Fin n -> R).

  (** With step sizes zero every coefficient [βₖ] is a sum of zeros. *)
  Example td_chain_beta_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : is_stationary d t) (k : nat)
    : td_chain_beta t hd hm hδ hδ1 d r γ φ θs (fun _ => 0) hst k
      = 0 * 0 * (td_K0 r γ φ θs + td_K1 γ φ)
        + 2 * (0 * 0 * td_KR t hd hm hδ hδ1 d r γ φ θs hst + (0 - 0) * td_KH t hd hm hδ hδ1 d r γ φ θs hst)
    := idpath.

  (** At the start the perturbed function is [|θ₀ - θs|² + 2α₀ H(θ₀, s₀)]. *)
  Example td_chain_W_start `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : is_stationary d t)
      {Ω : Type} (s : nat -> Ω -> X) (alpha : nat -> R) (θ0 : Fin n -> R) (z : Ω)
    : td_chain_W t hd hm hδ hδ1 d r γ φ θs s alpha θ0 hst 0 z
      = dot (fun i => θ0 i - θs i) (fun i => θ0 i - θs i)
        + 2 * alpha 0%nat * td_H t hd hm hδ hδ1 d r γ φ θs hst θ0 (s 0%nat z)
    := idpath.

End Examples.
