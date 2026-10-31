(** Two [[0, ∞]]-valued measures equal on the measurable sets have the
    same integrals. A measure here is a function on all subsets, so two
    measures equal on the measurable sets need not be equal: the image
    of a measure and a product measure, which [prod_measure_unique]
    identifies only on the measurable sets, are such a pair. The simple
    integral of a measurable representation reads the measure only on
    measurable sets ([srep_integral_agree]), so the integrals, as
    suprema of simple integrals, agree ([lintegral_agree]), and so do
    integrability and the integral of a real function
    ([integrable_agree], [integral_agree]). None of these needs [f]
    measurable, nor either set function a measure, so they apply where
    a measure is known only on measurable sets, as in
    Measure/LinearIntegral's change of variables.

    Original.

    Contents:
    1. Simple integrals
    2. Integrals

    Layer: Measure.
    Dependencies: SigmaAlgebra, MeasurableMap, Borel, ExtendedReal,
    SimpleIntegral, Integral, Integrable, MeasurableReal,
    MeasurableExtended; Reals Axioms, Abs; Hierarchy Operations,
    Notations, Orders, HPropLattice, List; HoTT Basics, Types,
    Truncations, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import List Operations Notations Orders HPropLattice.
From Quince.Reals Require Import Axioms Abs.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal MeasurableReal
  MeasurableExtended SimpleIntegral Integral Integrable.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

#[local] Existing Instance measurable_ennreal.
#[local] Existing Instance measurable_R.

Section MeasureAgree.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu nu : (X -> HProp) -> ennreal)
    (agree : forall U, is_measurable U -> mu U = nu U).

  (** * 1. Simple integrals *)

  Lemma srep_integral_on_agree (S : X -> HProp) (mS : is_measurable S) (l : srep X)
    (ml : srep_measurable l)
    : srep_integral_on mu S l = srep_integral_on nu S l.
  Proof.
    induction l as [| [c A] l IH]; [reflexivity |].
    destruct ml as [mA ml]. cbn.
    rewrite (agree _ (measurable_meet _ _ mA mS)), (IH ml). reflexivity.
  Qed.

  Lemma srep_integral_agree (l : srep X) (ml : srep_measurable l)
    : srep_integral mu l = srep_integral nu l.
  Proof. exact (srep_integral_on_agree ⊤ measurable_top l ml). Qed.

  (** * 2. Integrals *)

  Theorem lintegral_agree (f : X -> ennreal) : lintegral mu f = lintegral nu f.
  Proof.
    apply (antisymmetry (≤)).
    - apply lintegral_le. intros l ml hl. rewrite (srep_integral_agree l ml).
      exact (le_lintegral nu f l ml hl).
    - apply lintegral_le. intros l ml hl. rewrite <- (srep_integral_agree l ml).
      exact (le_lintegral mu f l ml hl).
  Qed.

  Lemma integrable_agree (f : X -> R) `{!IsIntegrable mu f} : IsIntegrable nu f.
  Proof.
    split; [exact _ |]. rewrite <- lintegral_agree. exact (@integrable_finite _ _ _ _ mu f _).
  Qed.

  Theorem integral_agree (f : X -> R) : integral mu f = integral nu f.
  Proof. unfold integral. rewrite !lintegral_agree. reflexivity. Qed.

End MeasureAgree.

(** A measure agrees with itself; the integral of the zero function
    under it, read through [integral_agree]. *)
Example integral_agree_refl `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X}
  `{!IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal) (f : X -> R)
  : integral mu f = integral mu f
  := integral_agree mu mu (fun _ _ => idpath) f.
