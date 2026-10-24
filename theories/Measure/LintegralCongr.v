(** The integral reads a measure only on measurable sets: two set
    functions that agree on measurable sets give each simple
    representation with measurable sets the same integral
    ([srep_integral_congr]), and so give every function [f] the same
    integral ([lintegral_measure_congr]), [lintegral] being the
    supremum over such representations below [f]. Neither needs [f]
    measurable, nor either set function a measure. Used where a measure
    is known only on measurable sets, as Measure/LinearElementary's
    change of variables is.

    Original.

    Contents:
    1. Agreement on measurable sets

    Layer: Measure.
    Dependencies: Integral, SimpleIntegral, SigmaAlgebra, ExtendedReal;
    Hierarchy Operations, Notations, Orders, List; HoTT Basics, Types,
    ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders List.
From Quince.Measure Require Import SigmaAlgebra ExtendedReal SimpleIntegral Integral.

Local Open Scope hierarchy_scope.

Section LintegralCongr.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}
    (mu nu : (X -> HProp) -> ennreal) (h : forall A, is_measurable A -> mu A = nu A).

  (** * 1. Agreement on measurable sets *)

  Lemma srep_integral_congr (l : srep X) (ml : srep_measurable l)
    : srep_integral mu l = srep_integral nu l.
  Proof.
    unfold srep_integral. induction l as [| [c A] l IH]; [reflexivity |].
    destruct ml as [mA ml]. cbn.
    rewrite (h _ (measurable_meet A top mA measurable_top)), (IH ml). reflexivity.
  Qed.

  Theorem lintegral_measure_congr (f : X -> ennreal) : lintegral mu f = lintegral nu f.
  Proof.
    apply (antisymmetry (≤)).
    - apply lintegral_le. intros l ml hl. rewrite (srep_integral_congr l ml).
      exact (le_lintegral nu f l ml hl).
    - apply lintegral_le. intros l ml hl. rewrite <- (srep_integral_congr l ml).
      exact (le_lintegral mu f l ml hl).
  Qed.

End LintegralCongr.
