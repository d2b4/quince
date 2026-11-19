(** The noise of linear TD has integral zero over every set of the
    past. With the iterates of [MDP/LinearTDIterates], the update at the
    sampled transition is [Σ_{(x,y)} 1{(sₖ, s'ₖ) = (x, y)} G(θₖ, (x, y))],
    a sum over the finitely many transitions of indicators with factors
    known at time [k]. When each event [(sₖ, s'ₖ) = (x, y)] is
    independent of [Fₖ], [1{(sₖ, s'ₖ) = (x, y)} - P((sₖ, s'ₖ) = (x, y))]
    has integral zero over every set of [Fₖ], so by
    [Measure/CondExpRealFactor] it has integral zero against every factor
    known at time [k], with no bound on the factor; the iterates are
    bounded, so each term is integrable.

    Original; Williams, *Probability with Martingales*, section 9.7, for
    taking out what is known.

    Contents:
    1. The noise
    2. Examples

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Notations Subsets CRingTactic.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Reals Require Import Axioms Derived Inequalities Abs
  AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel
  MeasurableReal Integrable IndicatorReal CondExpRealFactor.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Filtration Martingale.
From Quince.MDP Require Import LinearTDSample LinearTDIterates.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section Noise.

  Context {X : Type} `{Finite X} (r : X -> R) (γ : R) {n : nat}
    (φ : X -> Fin n -> R).
  Context {Ω : Type} `{IsSigmaAlgebra Ω} (P : (Ω -> HProp) -> R)
    (F : nat -> (Ω -> HProp) -> Type) `{!IsFiltration F}
    (smp : nat -> Ω -> X * X) (alpha : nat -> R) (θ0 : Fin n -> R)
    (θs : Fin n -> R) (ha0 : forall k, 0 ≤ alpha k).

  Local Notation td_iter := (td_iter r γ φ smp alpha θ0).
  Local Notation td_event := (td_event smp).
  Local Notation td_bound := (td_bound r γ φ alpha θ0 θs).
  Local Notation td_bound_ge := (td_bound_ge r γ φ smp alpha θ0 θs ha0).
  Local Notation td_iter_measurable hsm := (td_iter_measurable r γ φ F smp alpha θ0 hsm).
  Local Notation td_iter_measurable_all hsm := (td_iter_measurable_all r γ φ F smp alpha θ0 hsm).
  Local Notation K0 := (td_K0 r γ φ θs).
  Local Notation K1 := (td_K1 γ φ).
  Local Notation mu := (pmeasure P).

  (** * 1. The noise *)

  (** [(1{(sₖ, s'ₖ) = (x, y)} - P((sₖ, s'ₖ) = (x, y))) (θₖ - θs) · G(θₖ, (x, y))]. *)
  Definition td_noise `{lem : ExcludedMiddle} `{ua : Univalence} (k : nat) (xy : X * X) (z : Ω) : R
    := (rind (td_event k xy) z - P (td_event k xy)) * td_inner r γ φ θs (td_iter k z) xy.

  Lemma td_event_measurable `{ua : Univalence} (hsm : forall k xy, F (S k) (td_event k xy))
      (k : nat) (xy : X * X) : is_measurable (td_event k xy).
  Proof. exact (filtration_sub (S k) _ (hsm k xy)). Qed.

  Lemma rind_sub_prob_abs `{lem : ExcludedMiddle} `{ua : Univalence} `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (hsm : forall k xy, F (S k) (td_event k xy)) (k : nat) (xy : X * X) (z : Ω)
    : Rabs (rind (td_event k xy) z - P (td_event k xy)) ≤ 1.
  Proof.
    pose proof (probability_nonneg P _ (td_event_measurable hsm k xy)) as p0.
    pose proof (prob_le_one P _ (td_event_measurable hsm k xy)) as p1.
    apply Rabs_le; destruct (LEM (td_event k xy z) _) as [i | ni].
    - rewrite (rind_in _ z i). linarith.
    - rewrite (rind_out _ z ni). linarith.
    - rewrite (rind_in _ z i). linarith.
    - rewrite (rind_out _ z ni). linarith.
  Qed.

  Lemma td_inner_iter_abs `{lem : ExcludedMiddle} `{ua : Univalence} (k : nat) (xy : X * X) (z : Ω)
    : Rabs (td_inner r γ φ θs (td_iter k z) xy) ≤ K0 + (1 + K1) * td_bound k.
  Proof.
    pose proof (td_inner_abs_le r γ φ θs (td_iter k z) xy). pose proof (td_K1_nonneg γ φ).
    assert (p1 : 0 ≤ 1 + K1) by linarith.
    pose proof (Rmult_le_compat_l _ _ _ p1 (td_bound_ge k z)). linarith.
  Qed.

  Lemma td_noise_measurable `{lem : ExcludedMiddle} `{ua : Univalence} (hsm : forall k xy, F (S k) (td_event k xy))
      (k : nat) (xy : X * X) : IsMeasurableMap (td_noise k xy).
  Proof.
    pose proof (measurable_rind _ (td_event_measurable hsm k xy)).
    pose proof (measurable_td_inner r γ φ (fun z => td_iter k z) (td_iter_measurable_all hsm k) θs xy).
    unfold td_noise. exact _.
  Qed.

  Lemma td_noise_integrable `{lem : ExcludedMiddle} `{ua : Univalence} `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (hsm : forall k xy, F (S k) (td_event k xy)) (k : nat) (xy : X * X) : IsIntegrable mu (td_noise k xy).
  Proof.
    pose proof (td_noise_measurable hsm k xy).
    refine (integrable_bounded P _ (K0 + (1 + K1) * td_bound k) (fun z => _)).
    unfold td_noise. rewrite Rabs_mult.
    pose proof (td_inner_iter_abs k xy z) as h.
    pose proof (Rmult_le_compat_r _ _ _ (Rabs_pos (td_inner r γ φ θs (td_iter k z) xy))
                  (rind_sub_prob_abs hsm k xy z)) as m.
    assert (e : 1 * Rabs (td_inner r γ φ θs (td_iter k z) xy) = Rabs (td_inner r γ φ θs (td_iter k z) xy))
      by cring_paths.
    rewrite e in m. exact (Rle_trans _ _ _ m h).
  Qed.

  (** The noise has integral zero over every set of [F k]. *)
  Lemma td_noise_sets `{lem : ExcludedMiddle} `{ua : Univalence} `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (hsm : forall k xy, F (S k) (td_event k xy))
      (hind : forall k xy U, F k U -> P (U ⊓ td_event k xy) = P U * P (td_event k xy))
      (k : nat) (xy : X * X) (U : Ω -> HProp) (u : F k U)
    : sint mu U (td_noise k xy) = 0.
  Proof.
    set (E := td_event k xy). pose proof (td_event_measurable hsm k xy) as mE.
    assert (mD : IsMeasurableMap (fun z => rind E z - P E)).
    { pose proof (measurable_rind E mE). exact _. }
    assert (iD : IsIntegrable mu (fun z => rind E z - P E)).
    { refine (integrable_bounded P _ 1 (fun z => _)). exact (rind_sub_prob_abs hsm k xy z). }
    pose proof (@measurable_td_inner Ω (F k) (filtration_sigma k) X r γ n φ (fun z => td_iter k z) _ _
                  (td_iter_measurable hsm k) θs xy) as mh.
    pose proof (@measurable_rind Ω (F k) (filtration_sigma k) _ _ U u) as mU.
    pose proof (@measurable_real_mult Ω (F k) (filtration_sigma k) _ _ _ _ mh mU) as mW.
    (** [1_E - P(E)] has integral zero over every set of [F k], by independence. *)
    assert (hD : forall A, F k A -> integral mu (fun z => (rind E z - P E) * rind A z) = 0).
    { intros A a. pose proof (filtration_sub k A a) as mA. pose proof (measurable_meet A E mA mE) as mAE.
      pose proof (integrable_prind P A mA). pose proof (integrable_prind P (A ⊓ E) mAE).
      pose proof (measurable_rind A mA).
      assert (ef : (fun z => (rind E z - P E) * rind A z) = (fun z => rind (A ⊓ E) z + (- P E) * rind A z)).
      { apply path_forall. intro z. rewrite <- (rind_meet A E z). cring_paths. }
      rewrite ef.
      change (expectation P (fun z => rind (A ⊓ E) z + (- P E) * rind A z) = 0).
      rewrite expectation_plus, expectation_scal, (expectation_rind P A mA),
        (expectation_rind P (A ⊓ E) mAE).
      all: try exact _.
      unfold E. rewrite (hind k xy A a). cring_paths. }
    pose proof (integral_factor_of_sets mu (F k) (filtration_sigma k) (filtration_sub k) _ hD _ mW) as z0.
    refine (_ @ z0). unfold sint, td_noise. apply ap. apply path_forall. intro z. unfold E. cring_paths.
  Qed.

End Noise.

(** * 2. Examples *)

Section Examples.

  Context {X : Type} `{Finite X} (r : X -> R) (γ : R) {n : nat}
    (φ : X -> Fin n -> R) {Ω : Type} `{IsSigmaAlgebra Ω} (P : (Ω -> HProp) -> R)
    (smp : nat -> Ω -> X * X) (alpha : nat -> R) (θ0 θs : Fin n -> R).

  Example td_noise_at `{lem : ExcludedMiddle} `{ua : Univalence} (k : nat) (xy : X * X) (z : Ω)
    : td_noise r γ φ P smp alpha θ0 θs k xy z
      = (rind (td_event smp k xy) z - P (td_event smp k xy))
        * td_inner r γ φ θs (td_iter r γ φ smp alpha θ0 k z) xy
    := idpath.

End Examples.
