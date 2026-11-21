(** Integrals over a sub-σ-algebra. Let [G] be a σ-algebra on [X]
    whose measurable sets are measurable for a second σ-algebra [F],
    and [mu] a measure for [F]. Then [mu] is a measure for [G], every
    [G]-measurable map is [F]-measurable, and for a [G]-measurable
    function the integral over [G] is its integral over [F]: the simple
    functions below it measurable for [G] are measurable for [F], and
    conversely its standard approximations are [G]-simple, with the same
    integral for both. So integrability, membership in [Lᵖ] and the
    [Lᵖ] norm of a [G]-measurable function do not depend on which of the
    two σ-algebras is used.

    Re-proved from FormalML ProbTheory/OrthoProject
    ([prob_space_sa_sub], [prob_space_sa_sub_LpRRV_lift]) and the
    lemmas on [prob_space_sa_sub] its expectations rest on; the modules
    name no author; IBM's FormalML project.
    Changes: over any [[0, ∞]]-valued measure, which is a function on
    all subsets, so restricting it to [G] changes nothing but the
    σ-algebra; the integrals compared through section 13's standard
    approximations.

    Contents:
    1. Measures and measurable maps
    2. The integral
    3. Integrability and [Lᵖ]

    Layer: Measure.

    Provenance: FormalML; module ProbTheory/OrthoProject (`prob_space_sa_sub`,
    `prob_space_sa_sub_LpRRV_lift`, lines 1-250 read); commit
    8ee433dc802fca35f6bceb6dacb69d3c1315e886; 669 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.Reals Require Import Axioms Abs.
From Quince.Analysis Require Import RealPower.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal ExtendedSup ExtendedSeries Measure
  MeasurableReal MeasurableExtended SimpleFunction SimpleIntegral SimpleStandard Integral
  IntegralAdditive Integrable LpIntegrable.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance measurable_ennreal.

Section SubSigma.

  (** [F] is given at the type [Measurable X] unfolds to, so that it is not an instance:
      unannotated terms below are over [G], the section's instance. *)

  (** * 1. Measures and measurable maps *)

  Global Instance ismeasure_of_sub_sigma `{ua : Univalence}
      {X : Type} `{H : Measurable X} (F : (X -> HProp) -> Type)
      (sub : forall U, is_measurable U -> F U) (mu : (X -> HProp) -> ennreal)
      (mF : IsMeasure (X := X) (H := F) mu) : IsMeasure mu := ismeasure_sub F _ mu sub mF.

  Definition measurable_sub
      {X : Type} `{H : Measurable X} (F : (X -> HProp) -> Type)
      (sub : forall U, is_measurable U -> F U)
      {Y : Type} `{Measurable Y} (f : X -> Y) `{!IsMeasurableMap f}
    : @IsMeasurableMap X Y F _ f
    := fun V mV => sub _ (measurable_preimage V mV).

  Lemma srep_measurable_sub
      {X : Type} `{H : Measurable X} (F : (X -> HProp) -> Type)
      (sub : forall U, is_measurable U -> F U)
      (l : srep X) (ml : srep_measurable l) : @srep_measurable X F l.
  Proof.
    induction l as [| [c A] l IH]; [exact tt |].
    exact (sub A (fst ml), IH (snd ml)).
  Qed.

  (** * 2. The integral *)

  Theorem lintegral_sub `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (F : (X -> HProp) -> Type) (sF : @IsSigmaAlgebra X F) (sub : forall U, is_measurable U -> F U)
      (mu : (X -> HProp) -> ennreal) (mF : IsMeasure (X := X) (H := F) mu)
      (f : X -> ennreal) `{!IsMeasurableMap f}
    : @lintegral _ _ X F mu f = lintegral mu f.
  Proof.
    pose proof (measurable_sub F sub f) as mf.
    apply (antisymmetry (≤)).
    - rewrite (@lintegral_approx _ _ X F sF mu mF f mf).
      apply sup_seq_le. intros n.
      pose proof (simple_srep (fun x => approx (f x) n)) as r. strip_truncations.
      destruct r as [l [ml el]].
      rewrite <- (lintegral_ext (H := F) mu _ _ el).
      rewrite (lintegral_srep (H := F) (IsSigmaAlgebra0 := sF) mu l (srep_measurable_sub F sub l ml)).
      refine (le_lintegral mu f l ml (fun x => _)).
      rewrite el. exact (approx_le (f x) n).
    - apply lintegral_le. intros l ml hl.
      exact (le_lintegral (H := F) mu f l (srep_measurable_sub F sub l ml) hl).
  Qed.

  Theorem integral_sub `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (F : (X -> HProp) -> Type) (sF : @IsSigmaAlgebra X F) (sub : forall U, is_measurable U -> F U)
      (mu : (X -> HProp) -> ennreal) (mF : IsMeasure (X := X) (H := F) mu)
      (f : X -> R) `{!IsMeasurableMap f}
    : @integral X F mu _ _ f = integral mu f.
  Proof.
    unfold integral.
    rewrite (lintegral_sub F sF sub mu mF (fun x => of_real (f x))), (lintegral_sub F sF sub mu mF (fun x => of_real (- f x))).
    reflexivity.
  Qed.

  (** * 3. Integrability and [Lᵖ] *)

  Lemma integrable_sub `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (F : (X -> HProp) -> Type) (sF : @IsSigmaAlgebra X F) (sub : forall U, is_measurable U -> F U)
      (mu : (X -> HProp) -> ennreal) (mF : IsMeasure (X := X) (H := F) mu)
      (f : X -> R) `{!IsIntegrable mu f} : @IsIntegrable X F mu _ _ f.
  Proof.
    split.
    - exact (measurable_sub F sub f).
    - rewrite (lintegral_sub F sF sub mu mF (fun x => of_real (Rabs (f x)))). apply integrable_finite. exact _.
  Qed.

  Lemma integrable_of_sub `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (F : (X -> HProp) -> Type) (sF : @IsSigmaAlgebra X F) (sub : forall U, is_measurable U -> F U)
      (mu : (X -> HProp) -> ennreal) (mF : IsMeasure (X := X) (H := F) mu)
      (f : X -> R) `{!IsMeasurableMap f} (i : @IsIntegrable X F mu _ _ f)
    : IsIntegrable mu f.
  Proof.
    split; [exact _ |].
    rewrite <- (lintegral_sub F sF sub mu mF (fun x => of_real (Rabs (f x)))). apply (integrable_finite (H := F)). exact i.
  Qed.

  Lemma islp_sub `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (F : (X -> HProp) -> Type) (sF : @IsSigmaAlgebra X F) (sub : forall U, is_measurable U -> F U)
      (mu : (X -> HProp) -> ennreal) (mF : IsMeasure (X := X) (H := F) mu)
      (p : R) (f : X -> R) `{!IsLp mu p f} : @IsLp X F mu _ _ p f.
  Proof. split; [exact (measurable_sub F sub f) | exact (integrable_sub F sF sub mu mF _)]. Qed.

  Lemma islp_of_sub `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (F : (X -> HProp) -> Type) (sF : @IsSigmaAlgebra X F) (sub : forall U, is_measurable U -> F U)
      (mu : (X -> HProp) -> ennreal) (mF : IsMeasure (X := X) (H := F) mu)
      (p : R) (hp : 0 < p) (f : X -> R) `{!IsMeasurableMap f}
    (i : @IsLp X F mu _ _ p f)
    : IsLp mu p f.
  Proof.
    pose proof (measurable_power p hp f).
    split; [exact _ | exact (integrable_of_sub F sF sub mu mF _ (lp_integrable (H := F) mu (IsLp := i)))].
  Qed.

  Theorem lp_norm_sub `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (F : (X -> HProp) -> Type) (sF : @IsSigmaAlgebra X F) (sub : forall U, is_measurable U -> F U)
      (mu : (X -> HProp) -> ennreal) (mF : IsMeasure (X := X) (H := F) mu)
      (p : R) (hp : 0 < p) (f : X -> R) `{!IsMeasurableMap f}
    : @lp_norm X F mu _ _ p f = lp_norm mu p f.
  Proof.
    pose proof (measurable_power p hp f).
    unfold lp_norm, lp_integral. rewrite (integral_sub F sF sub mu mF (fun x => power (Rabs (f x)) p)).
    reflexivity.
  Qed.

End SubSigma.
