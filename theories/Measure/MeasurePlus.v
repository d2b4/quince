(** The sum of two measures. For measures [mu] and [nu] on [X], the set
    function [U ↦ mu U + nu U] is a measure: the partial sums over a
    disjoint sequence are sums of two increasing partial sums, whose
    supremum is the sum of the suprema ([sup_seq_plus]). Integrating a
    simple representation against it is integrating against each, so
    by the simple approximants [∫ f d(mu + nu) = ∫ f dmu + ∫ f dnu] for
    measurable [f : X -> [0, ∞]]; a function integrable against the sum
    is integrable against each, with the sum of the two integrals, and
    a set null for the sum is null for each. Examples: the sum's value
    on [∅], and the sum with the zero measure.

    Original; Axler, *Measure, Integration & Real Analysis* (GTM 282,
    2020, author's PDF dated 2026-06-12), the measure [ν + μ] of the
    proof of 9.36, p. 272, for the statements.

    Contents:
    1. The sum of two measures
    2. Integrals against the sum
    3. Examples

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import List Operations Notations RangeSum HPropLattice Subsets CRingTactic.
From Quince.Reals Require Import Axioms Derived Abs.
From Quince.Measure Require Import ExtendedArith SigmaAlgebra MeasurableMap ExtendedReal ExtendedSup
  ExtendedSeries Measure SimpleFunction SimpleIntegral SimpleStandard Integral
  IntegralAdditive IntegralScaling Integrable AlmostEverywhere MeasurableExtended Borel.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_ennreal.
#[local] Existing Instance measurable_R.

(** * 1. The sum of two measures *)

Definition measure_plus `{ua : Univalence}
    {X : Type} (mu nu : (X -> HProp) -> ennreal) (U : X -> HProp) : ennreal
  := mu U + nu U.

Lemma srep_integral_measure_plus `{lem : ExcludedMiddle} `{ua : Univalence}
    {X : Type} (mu nu : (X -> HProp) -> ennreal) (l : srep X)
  : srep_integral (measure_plus mu nu) l = srep_integral mu l + srep_integral nu l.
Proof.
  induction l as [| [c A] l IH]; [exact (ennreal_plus_zero_l 0)^ |].
  unfold srep_integral in *. cbn [srep_integral_on]. rewrite IH. unfold measure_plus.
  rewrite ennreal_mult_plus_distr_l. apply ennreal_plus_swap.
Qed.

Section MeasurePlus.

  Global Instance ismeasure_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu nu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      `{IsMeasure1 : !IsMeasure nu} : IsMeasure (measure_plus mu nu).
  Proof.
    snapply Build_IsMeasure.
    - unfold measure_plus. rewrite !emeasure_bot. exact (ennreal_plus_zero_l 0).
    - intros U mU dU. unfold measure_plus.
      rewrite <- (sup_seq_of_is_sup _ _ (emeasure_sigma_additive (mu := mu) U mU dU)),
        <- (sup_seq_of_is_sup _ _ (emeasure_sigma_additive (mu := nu) U mU dU)),
        <- (sup_seq_plus _ _ (sum_range_increasing _) (sum_range_increasing _)).
      refine (transport (fun u => is_sup u _)
                (path_forall _ _ (fun k => (sum_range_ennreal_plus _ _ k)^)) _).
      exact (sup_exists _).2.
  Qed.

  Lemma measure_plus_finite `{ua : Univalence}
      {X : Type} (mu nu : (X -> HProp) -> ennreal) (hmu : mu ⊤ <> infty) (hnu : nu ⊤ <> infty)
    : measure_plus mu nu ⊤ <> infty.
  Proof. exact (finite_plus _ _ hmu hnu). Qed.

  (** * 2. Integrals against the sum *)

  Theorem lintegral_measure_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu nu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} `{IsMeasure1 : !IsMeasure nu}
      (f : X -> ennreal) `{!IsMeasurableMap f}
    : lintegral (measure_plus mu nu) f = lintegral mu f + lintegral nu f.
  Proof.
    assert (inc : forall (m : (X -> HProp) -> ennreal) n,
               lintegral m (fun x => of_real (approx (f x) n))
               ≤ lintegral m (fun x => of_real (approx (f x) n.+1))).
    { intros m n. apply lintegral_mono. intros x. exact (of_real_le _ _ (approx_succ (f x) n)). }
    rewrite (lintegral_approx (measure_plus mu nu) f), (lintegral_approx mu f),
      (lintegral_approx nu f), <- (sup_seq_plus _ _ (inc mu) (inc nu)).
    apply ap. apply path_forall. intros n.
    pose proof (simple_srep (fun x => approx (f x) n)) as r. strip_truncations.
    destruct r as [l [ml el]].
    rewrite <- (lintegral_ext (measure_plus mu nu) _ _ el), <- (lintegral_ext mu _ _ el),
      <- (lintegral_ext nu _ _ el), (lintegral_srep (measure_plus mu nu) l ml),
      (lintegral_srep mu l ml), (lintegral_srep nu l ml).
    apply srep_integral_measure_plus.
  Qed.

  Lemma integrable_plus_l `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu nu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} `{IsMeasure1 : !IsMeasure nu}
      (f : X -> R) `{!IsIntegrable (measure_plus mu nu) f}
    : IsIntegrable mu f.
  Proof.
    split; [exact (integrable_measurable (measure_plus mu nu) (f := f)) |].
    pose proof (integrable_finite (measure_plus mu nu) (f := f)) as h.
    rewrite (lintegral_measure_plus mu nu (fun x => of_real (Rabs (f x)))) in h.
    exact (finite_plus_l _ _ h).
  Qed.

  Lemma integrable_plus_r `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu nu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} `{IsMeasure1 : !IsMeasure nu}
      (f : X -> R) `{!IsIntegrable (measure_plus mu nu) f}
    : IsIntegrable nu f.
  Proof.
    split; [exact (integrable_measurable (measure_plus mu nu) (f := f)) |].
    pose proof (integrable_finite (measure_plus mu nu) (f := f)) as h.
    rewrite (lintegral_measure_plus mu nu (fun x => of_real (Rabs (f x)))) in h.
    rewrite ennreal_plus_comm in h.
    exact (finite_plus_l _ _ h).
  Qed.

  Theorem integral_measure_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu nu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} `{IsMeasure1 : !IsMeasure nu}
      (f : X -> R) `{!IsIntegrable (measure_plus mu nu) f}
    : integral (measure_plus mu nu) f = integral mu f + integral nu f.
  Proof.
    pose proof (integrable_plus_l mu nu f). pose proof (integrable_plus_r mu nu f).
    unfold integral.
    rewrite (lintegral_measure_plus mu nu (fun x => of_real (f x))),
      (lintegral_measure_plus mu nu (fun x => of_real (- f x))),
      (to_real_plus _ _ (integrable_pos mu f) (integrable_pos nu f)),
      (to_real_plus _ _ (integrable_neg mu f) (integrable_neg nu f)).
    cring_paths.
  Qed.

  Lemma ae_plus_l `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu nu : (X -> HProp) -> ennreal)
      (P : X -> Type) (a : ae (measure_plus mu nu) P) : ae mu P.
  Proof.
    exact {| ae_null := ae_null a; ae_measurable := ae_measurable a;
             ae_zero := ennreal_plus_eq_zero_l _ _ (ae_zero a); ae_holds := ae_holds a |}.
  Qed.

  Lemma ae_plus_r `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu nu : (X -> HProp) -> ennreal)
      (P : X -> Type) (a : ae (measure_plus mu nu) P) : ae nu P.
  Proof.
    exact {| ae_null := ae_null a; ae_measurable := ae_measurable a;
             ae_zero := ennreal_plus_eq_zero_r _ _ (ae_zero a); ae_holds := ae_holds a |}.
  Qed.

End MeasurePlus.

(** * 3. Examples *)

Example measure_plus_bot `{lem : ExcludedMiddle} `{ua : Univalence} {X : Type} `{Measurable X}
  `{!IsSigmaAlgebra X} (mu nu : (X -> HProp) -> ennreal) `{!IsMeasure mu} `{!IsMeasure nu}
  : measure_plus mu nu ⊥ = 0
  := emeasure_bot (mu := measure_plus mu nu).

Example measure_plus_zero `{ua : Univalence}
    {X : Type} (mu : (X -> HProp) -> ennreal) (U : X -> HProp)
  : measure_plus mu (fun _ => 0) U = mu U + 0
  := idpath.
