(** The product measure for a σ-finite second factor. With [ν] σ-finite,
    exhausted by [Y_k], the measure [ν(E_x)] of a section is the
    supremum of [ν(E_x ∩ Y_k)], each measurable in [x] by
    Measure/ProductMeasure since the restriction [ν_k] of [ν] to [Y_k]
    is finite; so [x ↦ ν(E_x)] is measurable and [E ↦ ∫ ν(E_x) dμ] is a
    measure on the product σ-algebra. On a rectangle, monotone
    convergence and [ν_k(B)] finite give [sup_k μ(A) ν_k(B)], which is
    [μ(A) ν(B)].

    Original; Folland, *Real Analysis*, section 2.5 (Theorem 2.36), for
    the statements.

    Contents:
    1. Measures of sections
    2. Rectangles

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap ExtendedReal ExtendedSup Measure
  MeasurableExtended Integral ProductSigma ProductMeasure SigmaFinite.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_ennreal.
#[local] Existing Instance measurable_prod.

Section ProductSigmaFinite.

  Context {X Y : Type} `{IsSigmaAlgebra X} `{IsSigmaAlgebra Y} (mu : (X -> HProp) -> ennreal)
    (nu : (Y -> HProp) -> ennreal) (en : Exhaustion nu).

  (** * 1. Measures of sections *)

  Let nuk (k : nat) := restrict nu (exh_set en k).

  Local Instance ismeasure_nuk `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure1 : !IsMeasure nu} (k : nat) : IsMeasure (nuk k)
    := ismeasure_restrict nu _ (exh_measurable en k).

  Lemma nuk_finite `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure1 : !IsMeasure nu}
      (k : nat) (V : Y -> HProp) (mV : is_measurable V) : nuk k V <> infty.
  Proof. exact (restrict_finite nu _ (exh_measurable en k) (exh_finite en k) V mV). Qed.

  Lemma section_measure_sup `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure1 : !IsMeasure nu} (E : X * Y -> HProp) (mE : measurable_prod E) (x : X)
    : nu (section_l E x) = sup_seq (fun k => nuk k (section_l E x)).
  Proof.
    exact (emeasure_sup_restrict nu _ (exh_measurable en) (exh_increasing en) (exh_cover en)
             _ (measurable_section_l E mE x)).
  Qed.

  Theorem measurable_section_measure_sf `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure1 : !IsMeasure nu} (E : X * Y -> HProp) (mE : measurable_prod E)
    : IsMeasurableMap (fun x => nu (section_l E x)).
  Proof.
    refine (transport IsMeasurableMap (path_forall _ _ (section_measure_sup E mE))^
              (measurable_sup_seq (fun k x => nuk k (section_l E x)) (fun k => _))).
    exact (measurable_section_measure (nuk k) (nuk_finite k) E mE).
  Qed.

  Global Instance ismeasure_prod_measure_sf `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasure1 : !IsMeasure nu} : IsMeasure (prod_measure mu nu)
    := ismeasure_prod_measure mu nu measurable_section_measure_sf.

  (** * 2. Rectangles *)

  Theorem prod_measure_rect_sf `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasure1 : !IsMeasure nu}
      (A : X -> HProp) (B : Y -> HProp) (mA : is_measurable A)
    (mB : is_measurable B)
    : prod_measure mu nu (rect A B) = mu A * nu B.
  Proof.
    pose proof (measurable_rect A B mA mB) as mR.
    unfold prod_measure. rewrite (path_forall _ _ (section_measure_sup _ mR)).
    rewrite (lintegral_sup_seq mu (fun k x => nuk k (section_l (rect A B) x))
               (fun k => measurable_section_measure (nuk k) (nuk_finite k) _ mR)
               (fun k x => restrict_mono nu _ _ (exh_measurable en k) (exh_measurable en (S k))
                             (exh_increasing en k) _ (measurable_section_l _ mR x))).
    change (sup_seq (fun k => prod_measure mu (nuk k) (rect A B)) = mu A * nu B).
    rewrite (path_forall _ _ (fun k => prod_measure_rect mu (nuk k) A B mA (nuk_finite k B mB))).
    rewrite (ennreal_mult_comm (mu A) (nu B)).
    rewrite (emeasure_sup_restrict nu _ (exh_measurable en) (exh_increasing en) (exh_cover en)
               B mB).
    rewrite <- sup_seq_mult_r. apply ap. apply path_forall. intros k. exact (ennreal_mult_comm _ _).
  Qed.

End ProductSigmaFinite.
