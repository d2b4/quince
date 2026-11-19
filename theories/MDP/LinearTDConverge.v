(** Linear TD with i.i.d. sampling converges almost surely to the TD
    fixed point. At step [k] a transition [(sₖ, s'ₖ)] is sampled, each
    event [(sₖ, s'ₖ) = (x, y)] known at time [k + 1], independent of the
    past [Fₖ] and of probability [d(x) t(x)(y)], and
    [θₖ₊₁ = θₖ + αₖ δₖ φ(sₖ)] with the step sizes [αₖ ≥ 0]
    deterministic ([MDP/LinearTDIterates]). The squared distance
    [Vₖ = |θₖ - θs|²] to a TD fixed point [θs] satisfies, on every set
    of [Fₖ], [E (Vₖ₊₁ | Fₖ) ≤ Vₖ - αₖ (1 - γ) c Vₖ + αₖ² K₀] when
    [αₖ K₁ ≤ (1 - γ) c]: the update is the noise of [MDP/LinearTDNoise],
    of integral zero over those sets, plus its mean, which has the drift
    of [MDP/LinearTDSample]. With [Σ αₖ²] bounded and [Σ αₖ] divergent,
    the Robbins-Siegmund lemma ([Probability/RobbinsSiegmund]) gives
    [Vₖ → 0] almost surely.

    Original; Tsitsiklis and Van Roy, "An analysis of temporal-difference
    learning with function approximation" (1997), for the statement of
    theorem 1, part 2 (printed p. 679), here at λ = 0, on a finite state
    space with rewards depending on the state, with i.i.d. samples from
    the stationary distribution in place of the Markov chain, and with a
    TD fixed point [θs] assumed to exist; and Robbins and Siegmund (1971)
    for the method. The
    step-size bound [αₖ K₁ ≤ (1 - γ) c] keeps the drift term non-negative,
    since this Robbins-Siegmund lemma has no factor [1 + aₖ].

    Contents:
    1. One step
    2. Convergence

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Notations Subsets RangeSum CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import FiniteTypes FiniteSum FiniteSumRing.
From Quince.Analysis Require Import Sequences ProductDivergent.
From Quince.Measure Require Import SigmaAlgebra Borel MeasurableReal
  Integrable IntegralLinear IndicatorReal IntegrableSets AlmostEverywhere.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation FiniteSpace FiniteLebesgue
  Filtration Martingale RobbinsSiegmund.
From Quince.MDP Require Import Pmf PmfExpectation PmfSelect StationaryNorm LinearTDMean FiniteSelect
  LinearTDSample LinearTDIterates LinearTDNoise.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
Section Converge.

  Context {X : Type} `{Finite X} (r : X -> R) (γ : R) {n : nat}
    (φ : X -> Fin n -> R).
  Context {Ω : Type} `{IsSigmaAlgebra Ω} (P : (Ω -> HProp) -> R)
    (F : nat -> (Ω -> HProp) -> Type) `{!IsFiltration F}
    (smp : nat -> Ω -> X * X) (alpha : nat -> R) (θ0 : Fin n -> R)
    (θs : Fin n -> R) (ha0 : forall k, 0 ≤ alpha k).

  Local Notation td_iter := (td_iter r γ φ smp alpha θ0).
  Local Notation td_event := (td_event smp).
  Local Notation td_noise := (td_noise r γ φ P smp alpha θ0 θs).
  Local Notation td_noise_sets hsm hind := (td_noise_sets r γ φ P F smp alpha θ0 θs hsm hind).
  Local Notation td_dist_step := (td_dist_step r γ φ smp alpha θ0 θs).
  Local Notation td_iter_measurable hsm := (td_iter_measurable r γ φ F smp alpha θ0 hsm).
  Local Notation V k z := (dot (fun i => td_iter k z i - θs i) (fun i => td_iter k z i - θs i)).
  Local Notation K0 := (td_K0 r γ φ θs).
  Local Notation K1 := (td_K1 γ φ).
  Local Notation mu := (pmeasure P).

  #[local] Instance td_dist_integrable' `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hsm : forall k xy, F (S k) (td_event k xy))
      (k : nat) : IsIntegrable mu (fun z => V k z)
    := td_dist_integrable r γ φ P F smp alpha θ0 θs ha0 hsm k.

  #[local] Instance td_noise_integrable' `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hsm : forall k xy, F (S k) (td_event k xy))
      (k : nat) (xy : X * X) : IsIntegrable mu (td_noise k xy)
    := td_noise_integrable r γ φ P F smp alpha θ0 θs ha0 hsm k xy.

  (** * 1. One step *)

  Context (d : Pmf X) (t : X -> Pmf X) (hγ : 0 ≤ γ) (hγ1 : γ < 1)
    (c : R) (hc : forall u, c * dot u u ≤ wnorm2 d (feat φ u))
    (hfix : is_td_fixed d t r γ φ θs).

  (** [(θₖ - θs) · Gₖ] is the noise plus [(θₖ - θs) · td_mean θₖ]. *)
  Lemma td_inner_split `{lem : ExcludedMiddle} `{ua : Univalence}
      (hdist : forall k xy, P (td_event k xy) = pmf_expect (td_pair d t) (fun w => point_ind w xy))
      (k : nat) (z : Ω)
    : td_inner r γ φ θs (td_iter k z) (smp k z)
      = fsum (fun xy => td_noise k xy z)
        + dot (fun i => td_iter k z i - θs i) (td_mean d t r γ φ (td_iter k z)).
  Proof.
    rewrite (dot_td_mean_pair d t r γ φ θs (td_iter k z)), pmf_expect_fselect,
      (fsum_select (td_inner r γ φ θs (td_iter k z)) (smp k z)), <- fsum_plus.
    apply fsum_ext. intro xy. unfold td_noise. rewrite (hdist k xy).
    assert (e : rind (td_event k xy) z = point_ind (smp k z) xy).
    { unfold point_ind. destruct (dec (smp k z = xy)) as [p | np].
      - exact (rind_in _ z p).
      - exact (rind_out _ z np). }
    rewrite e. cring_paths.
  Qed.

  Lemma td_step_pointwise `{lem : ExcludedMiddle} `{ua : Univalence}
      (hdist : forall k xy, P (td_event k xy) = pmf_expect (td_pair d t) (fun w => point_ind w xy))
      (hst : is_stationary d t) (hsmall : forall k, alpha k * K1 ≤ (1 - γ) * c)
      (k : nat) (z : Ω)
    : V (S k) z ≤ V k z - alpha k * ((1 - γ) * c) * V k z + alpha k * alpha k * K0
                  + (alpha k + alpha k) * fsum (fun xy => td_noise k xy z).
  Proof.
    rewrite td_dist_step, (td_inner_split hdist).
    pose proof (td_drift d t r γ φ hst hγ (Rlt_le_incl _ _ hγ1) c hc θs hfix (td_iter k z)) as hd.
    pose proof (td_dir_bound r γ φ θs (td_iter k z) (smp k z)) as hb.
    pose proof (dot_self_nonneg (fun i => td_iter k z i - θs i)) as v0.
    pose proof (ha0 k) as a0. pose proof (hsmall k) as hs.
    set (Vk := V k z) in *. set (N := fsum (fun xy => td_noise k xy z)) in *.
    set (D := dot (fun i => td_iter k z i - θs i) (td_mean d t r γ φ (td_iter k z))) in *.
    set (G2 := dot (td_dir r γ φ (td_iter k z) (smp k z)) (td_dir r γ φ (td_iter k z) (smp k z))) in *.
    set (a := alpha k) in *. set (κ := (1 - γ) * c) in *. set (k0 := K0) in *. set (k1 := K1) in *.
    assert (aa : 0 ≤ a + a) by linarith.
    pose proof (Rmult_le_compat_l _ _ _ aa hd) as q1.
    pose proof (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ a0 a0) hb) as q2.
    pose proof (Rmult_le_compat_r _ _ _ (Rmult_le_pos _ _ a0 v0) hs) as q3.
    assert (e1 : (a + a) * (N + D) = (a + a) * N + (a + a) * D) by cring_paths.
    assert (e2 : (a + a) * - (κ * Vk) = - ((a * κ * Vk) + (a * κ * Vk))) by cring_paths.
    assert (e3 : a * a * (k0 + k1 * Vk) = a * a * k0 + a * k1 * (a * Vk)) by cring_paths.
    assert (e4 : κ * (a * Vk) = a * κ * Vk) by cring_paths.
    rewrite e1. rewrite e2 in q1. rewrite e3 in q2. rewrite e4 in q3. linarith.
  Qed.

  (** On every set of [F k],
      [E (|θₖ₊₁ - θs|² | Fₖ) ≤ (1 - αₖ (1 - γ) c) |θₖ - θs|² + αₖ² K₀]. *)
  Theorem td_step_sets `{lem : ExcludedMiddle} `{ua : Univalence} `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (hsm : forall k xy, F (S k) (td_event k xy))
      (hind : forall k xy U, F k U -> P (U ⊓ td_event k xy) = P U * P (td_event k xy))
      (hdist : forall k xy, P (td_event k xy) = pmf_expect (td_pair d t) (fun w => point_ind w xy))
      (hst : is_stationary d t) (hsmall : forall k, alpha k * K1 ≤ (1 - γ) * c)
      (k : nat) (A : Ω -> HProp) (a : F k A)
    : sint mu A (fun z => V (S k) z)
      ≤ sint mu A (fun z => V k z - alpha k * ((1 - γ) * c) * V k z + alpha k * alpha k * K0).
  Proof.
    pose proof (filtration_sub k A a) as mA.
    pose proof (fun k => td_dist_integrable' hsm k). pose proof (fun k xy => td_noise_integrable' hsm k xy).
    set (f := fun z => V k z - alpha k * ((1 - γ) * c) * V k z + alpha k * alpha k * K0).
    set (N := fun z => fsum (fun xy => td_noise k xy z)).
    assert (iN : IsIntegrable mu N) by exact (integrable_fsum mu _ (fun xy => _)).
    assert (if_ : IsIntegrable mu f) by (unfold f; exact _).
    assert (z0 : sint mu A N = 0).
    { unfold sint, N. rewrite (path_forall _ _ (fun z => fsum_mult_r (fun xy => td_noise k xy z) (rind A z))).
      pose proof (fun xy => integrable_mult_rind mu (td_noise k xy) A mA).
      rewrite (integral_fsum mu _ (fun xy => _)).
      rewrite (fsum_ext _ _ (fun xy => td_noise_sets hsm hind k xy A a)). exact fsum_zero. }
    assert (e : sint mu A (fun z => f z + (alpha k + alpha k) * N z)
                = sint mu A f + (alpha k + alpha k) * sint mu A N).
    { pose proof (integrable_mult_rind mu f A mA). pose proof (integrable_mult_rind mu N A mA).
      unfold sint.
      assert (ef : (fun z => (f z + (alpha k + alpha k) * N z) * rind A z)
                   = fun z => f z * rind A z + (alpha k + alpha k) * (N z * rind A z)).
      { apply path_forall. intro z. cring_paths. }
      rewrite ef.
      change (expectation P (fun z => f z * rind A z + (alpha k + alpha k) * (N z * rind A z))
              = expectation P (fun z => f z * rind A z)
                + (alpha k + alpha k) * expectation P (fun z => N z * rind A z)).
      rewrite expectation_plus, expectation_scal; try exact _. reflexivity. }
    assert (iR : IsIntegrable mu (fun z => f z + (alpha k + alpha k) * N z)) by exact _.
    pose proof (integrable_mult_rind mu (fun z => V (S k) z) A mA).
    pose proof (integrable_mult_rind mu (fun z => f z + (alpha k + alpha k) * N z) A mA).
    refine (Rle_trans _ _ _ (integral_mono mu _ _ (fun z => _)) _).
    - exact (Rmult_le_compat_r _ _ _ (rind_nonneg A z) (td_step_pointwise hdist hst hsmall k z)).
    - change (sint mu A (fun z => f z + (alpha k + alpha k) * N z) ≤ sint mu A f).
      rewrite e, z0. assert (q : sint mu A f + (alpha k + alpha k) * 0 = sint mu A f) by cring_paths.
      rewrite q. exact (Rle_refl _).
  Qed.

  (** * 2. Convergence *)

  Context (hc0 : 0 < c) (S2 : R)
    (hS2 : forall T, sum_range (fun k => alpha k * alpha k) T ≤ S2)
    (hdiv : cv_infty (sum_range alpha)).

  (** Linear TD with i.i.d. samples converges almost surely to the TD
      fixed point: [|θₖ - θs|² → 0]. *)
  Theorem td_converges `{lem : ExcludedMiddle} `{ua : Univalence} `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (hsm : forall k xy, F (S k) (td_event k xy))
      (hind : forall k xy U, F k U -> P (U ⊓ td_event k xy) = P U * P (td_event k xy))
      (hdist : forall k xy, P (td_event k xy) = pmf_expect (td_pair d t) (fun w => point_ind w xy))
      (hst : is_stationary d t) (hsmall : forall k, alpha k * K1 ≤ (1 - γ) * c)
    : ae mu (fun z => Un_cv (fun k => V k z) 0).
  Proof.
    pose proof (td_K0_nonneg r γ φ θs) as k0.
    pose proof (fun k => td_dist_integrable' hsm k).
    assert (hκ : 0 < (1 - γ) * c) by (apply Rmult_lt_0_compat; linarith).
    pose proof (Rlt_le_incl _ _ hκ) as hκ'.
    assert (pV : IsProcess mu F (fun k z => V k z)).
    { constructor; [| intros k; exact _]. intros k.
      exact (@measurable_td_dist Ω (F k) (filtration_sigma k) n (fun z => td_iter k z) _ _
               (td_iter_measurable hsm k) θs). }
    assert (pZ : IsProcess mu F (fun k z => alpha k * ((1 - γ) * c) * V k z)).
    { constructor; [| intros k; exact _]. intros k.
      exact (@measurable_real_scal Ω (F k) (filtration_sigma k) _ _ (alpha k * ((1 - γ) * c)) _
               (@measurable_td_dist Ω (F k) (filtration_sigma k) n (fun z => td_iter k z) _ _
                  (td_iter_measurable hsm k) θs)). }
    assert (ha : forall k, 0 ≤ alpha k * ((1 - γ) * c)) by (intros k; exact (Rmult_le_pos _ _ (ha0 k) hκ')).
    assert (hcs : forall T, sum_range (fun k => alpha k * alpha k * K0) T ≤ S2 * K0).
    { intros T. rewrite <- (sum_range_mult_r K0 (fun k => alpha k * alpha k) T).
      exact (Rmult_le_compat_r _ _ _ k0 (hS2 T)). }
    exact (robbins_siegmund_zero P F (fun k z => V k z) (fun k z => alpha k * ((1 - γ) * c) * V k z)
             (fun k z => dot_self_nonneg _) (fun k z => Rmult_le_pos _ _ (ha k) (dot_self_nonneg _))
             (fun k => alpha k * alpha k * K0)
             (fun k => Rmult_le_pos _ _ (Rmult_le_pos _ _ (ha0 k) (ha0 k)) k0) (S2 * K0) hcs
             (fun k A a => td_step_sets hsm hind hdist hst hsmall k A a)
             (fun k => alpha k * ((1 - γ) * c)) ha (cv_infty_sum_scal alpha _ hκ hdiv)
             (fun k z => Rle_refl _)).
  Qed.

End Converge.
