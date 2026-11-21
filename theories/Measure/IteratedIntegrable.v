(** Iterated integrals of integrable functions. With [g], [μ], [ν] and
    [ρ] as in Measure/IteratedIntegral, let [f : Z -> R] be integrable
    against [ρ]. Then almost every slice [y ↦ f (g x y)] is integrable
    against [ν], the slice integrals [x ↦ ∫ f (g x y) dν(y)] are
    integrable against [μ], and their integral is [∫ f dρ]. The slice
    integral is [to_real A(x) - to_real B(x)] for the integrals [A] and
    [B] of the slices of [f⁺] and [f⁻], whose integrals against [μ] are
    [∫ f⁺ dρ] and [∫ f⁻ dρ] by the non-negative case, both finite; so
    each of [to_real ∘ A] and [to_real ∘ B] is integrable with integral
    [to_real (∫ f^± dρ)] (Measure/IntegrableFinite), and the difference
    of these is [∫ f dρ]. The slice integral of [|f|] has finite
    integral, so it is finite almost everywhere.

    Original; Folland, *Real Analysis*, section 2.5 (Theorem 2.37 b),
    for the statement and the proof's order.

    Contents:
    1. Integrable slices
    2. The iterated integral

    Layer: Measure.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Abs.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal ExtendedSeries
  Measure MeasurableReal MeasurableExtended Integral IntegralScaling Integrable IntegralLinear
  AlmostEverywhere AELimit IteratedIntegral IntegrableFinite.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance measurable_ennreal.

Section IteratedIntegrable.

  Context {X Y Z : Type} `{IsSigmaAlgebra X} `{IsSigmaAlgebra Y}
    `{IsSigmaAlgebra Z} (g : X -> Y -> Z)
    (hg : forall V, is_measurable V -> forall x, is_measurable (fun y => V (g x y)))
    (mu : (X -> HProp) -> ennreal) (nu : (Y -> HProp) -> ennreal)
    (rho : (Z -> HProp) -> ennreal).

  (** * 1. Integrable slices *)

  (** The integral of a non-negative function of [f] along the slices
      is finite against [μ] when its integral against [ρ] is. *)
  Lemma slice_lintegral_finite `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsMeasure0 : !IsMeasure mu} `{IsMeasure1 : !IsMeasure nu} `{IsMeasure2 : !IsMeasure rho}
    (hsec : forall E : Z -> HProp, is_measurable E
            -> IsMeasurableMap (fun x => nu (fun y => E (g x y))))
    (hrho : forall E : Z -> HProp, is_measurable E
            -> lintegral mu (fun x => nu (fun y => E (g x y))) = rho E)
    (k : Z -> ennreal) `{!IsMeasurableMap k}
    (hk : lintegral rho k <> infty)
    : lintegral mu (fun x => lintegral nu (fun y => k (g x y))) <> infty.
  Proof. rewrite (lintegral_iterated g mu nu rho hg hsec hrho k). exact hk. Qed.

  Theorem ae_integrable_slice `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsMeasure0 : !IsMeasure mu} `{IsMeasure1 : !IsMeasure nu} `{IsMeasure2 : !IsMeasure rho}
    (hsec : forall E : Z -> HProp, is_measurable E
            -> IsMeasurableMap (fun x => nu (fun y => E (g x y))))
    (hrho : forall E : Z -> HProp, is_measurable E
            -> lintegral mu (fun x => nu (fun y => E (g x y))) = rho E)
    (f : Z -> R) `{IsIntegrable0 : !IsIntegrable rho f}
    : ae mu (fun x => IsIntegrable nu (fun y => f (g x y))).
  Proof.
    pose proof (measurable_slice_lintegral g mu nu rho hg hsec hrho
                  (fun z => of_real (Rabs (f z)))).
    refine (ae_mono mu _ _ _ (ae_finite_of_lintegral mu _
              (slice_lintegral_finite hsec hrho (fun z => of_real (Rabs (f z)))
                 (integrable_finite rho (f := f))))).
    intros x hx. constructor; [exact (measurable_slice_map g hg f x) | exact hx].
  Qed.

  (** * 2. The iterated integral *)

  Definition measurable_slice_pos `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsMeasure0 : !IsMeasure mu} `{IsMeasure1 : !IsMeasure nu} `{IsMeasure2 : !IsMeasure rho}
    (hsec : forall E : Z -> HProp, is_measurable E
            -> IsMeasurableMap (fun x => nu (fun y => E (g x y))))
    (hrho : forall E : Z -> HProp, is_measurable E
            -> lintegral mu (fun x => nu (fun y => E (g x y))) = rho E)
    (f : Z -> R) `{IsIntegrable0 : !IsIntegrable rho f}
    : IsMeasurableMap (fun x => lintegral nu (fun y => of_real (f (g x y))))
    := measurable_slice_lintegral g mu nu rho hg hsec hrho (fun z => of_real (f z)).

  Definition measurable_slice_neg `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsMeasure0 : !IsMeasure mu} `{IsMeasure1 : !IsMeasure nu} `{IsMeasure2 : !IsMeasure rho}
    (hsec : forall E : Z -> HProp, is_measurable E
            -> IsMeasurableMap (fun x => nu (fun y => E (g x y))))
    (hrho : forall E : Z -> HProp, is_measurable E
            -> lintegral mu (fun x => nu (fun y => E (g x y))) = rho E)
    (f : Z -> R) `{IsIntegrable0 : !IsIntegrable rho f}
    : IsMeasurableMap (fun x => lintegral nu (fun y => of_real (- f (g x y))))
    := measurable_slice_lintegral g mu nu rho hg hsec hrho (fun z => of_real (- f z)).

  Lemma integrable_slice_pos `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsMeasure0 : !IsMeasure mu} `{IsMeasure1 : !IsMeasure nu} `{IsMeasure2 : !IsMeasure rho}
    (hsec : forall E : Z -> HProp, is_measurable E
            -> IsMeasurableMap (fun x => nu (fun y => E (g x y))))
    (hrho : forall E : Z -> HProp, is_measurable E
            -> lintegral mu (fun x => nu (fun y => E (g x y))) = rho E)
    (f : Z -> R) `{IsIntegrable0 : !IsIntegrable rho f}
    : IsIntegrable mu (fun x => to_real (lintegral nu (fun y => of_real (f (g x y))))).
  Proof.
    pose proof (measurable_slice_pos hsec hrho f).
    exact (integrable_to_real mu _
             (slice_lintegral_finite hsec hrho (fun z => of_real (f z)) (integrable_pos rho f))).
  Qed.

  Lemma integrable_slice_neg `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsMeasure0 : !IsMeasure mu} `{IsMeasure1 : !IsMeasure nu} `{IsMeasure2 : !IsMeasure rho}
    (hsec : forall E : Z -> HProp, is_measurable E
            -> IsMeasurableMap (fun x => nu (fun y => E (g x y))))
    (hrho : forall E : Z -> HProp, is_measurable E
            -> lintegral mu (fun x => nu (fun y => E (g x y))) = rho E)
    (f : Z -> R) `{IsIntegrable0 : !IsIntegrable rho f}
    : IsIntegrable mu (fun x => - to_real (lintegral nu (fun y => of_real (- f (g x y))))).
  Proof.
    pose proof (measurable_slice_neg hsec hrho f).
    pose proof (integrable_to_real mu _
                  (slice_lintegral_finite hsec hrho (fun z => of_real (- f z))
                     (integrable_neg rho f))).
    exact _.
  Qed.

  Theorem integrable_slice_integral `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsMeasure0 : !IsMeasure mu} `{IsMeasure1 : !IsMeasure nu} `{IsMeasure2 : !IsMeasure rho}
    (hsec : forall E : Z -> HProp, is_measurable E
            -> IsMeasurableMap (fun x => nu (fun y => E (g x y))))
    (hrho : forall E : Z -> HProp, is_measurable E
            -> lintegral mu (fun x => nu (fun y => E (g x y))) = rho E)
    (f : Z -> R) `{IsIntegrable0 : !IsIntegrable rho f}
    : IsIntegrable mu (fun x => integral nu (fun y => f (g x y))).
  Proof.
    pose proof (integrable_slice_pos hsec hrho f).
    pose proof (integrable_slice_neg hsec hrho f).
    exact (integrable_plus mu _ _).
  Qed.

  Theorem integral_slice_integral `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsMeasure0 : !IsMeasure mu} `{IsMeasure1 : !IsMeasure nu} `{IsMeasure2 : !IsMeasure rho}
    (hsec : forall E : Z -> HProp, is_measurable E
            -> IsMeasurableMap (fun x => nu (fun y => E (g x y))))
    (hrho : forall E : Z -> HProp, is_measurable E
            -> lintegral mu (fun x => nu (fun y => E (g x y))) = rho E)
    (f : Z -> R) `{IsIntegrable0 : !IsIntegrable rho f}
    : integral mu (fun x => integral nu (fun y => f (g x y))) = integral rho f.
  Proof.
    pose proof (measurable_slice_pos hsec hrho f).
    pose proof (measurable_slice_neg hsec hrho f).
    pose proof (integrable_slice_pos hsec hrho f).
    pose proof (integrable_slice_neg hsec hrho f).
    pose proof (slice_lintegral_finite hsec hrho (fun z => of_real (f z))
                  (integrable_pos rho f)) as hp.
    pose proof (slice_lintegral_finite hsec hrho (fun z => of_real (- f z))
                  (integrable_neg rho f)) as hn.
    change (integral mu (fun x => to_real (lintegral nu (fun y => of_real (f (g x y))))
                                  + - to_real (lintegral nu (fun y => of_real (- f (g x y)))))
            = integral rho f).
    rewrite (integral_plus mu _ _), (integral_opp mu _).
    rewrite (integral_to_real mu _ hp), (integral_to_real mu _ hn).
    rewrite (lintegral_iterated g mu nu rho hg hsec hrho (fun z => of_real (f z))).
    rewrite (lintegral_iterated g mu nu rho hg hsec hrho (fun z => of_real (- f z))).
    reflexivity.
  Qed.

End IteratedIntegrable.

