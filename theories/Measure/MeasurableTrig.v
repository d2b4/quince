(** The maps [x ↦ cos (t x)] and [x ↦ sin (t x)] are Borel measurable. They sit here so that
    Probability/ and Statistics/ share them.

    Original.

    Contents:
    1. The two maps
    2. Examples

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Reals Require Import Axioms.
From Quince.Analysis Require Import TrigSeries TrigDerivative TrigBounds.
From Quince.Measure Require Import MeasurableMap Borel MeasurableReal.

Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

#[local] Existing Instance measurable_R.

Section MeasurableTrig.


  (** * 1. The two maps *)

  Lemma measurable_cos_scale (t : R) : IsMeasurableMap (fun x : R => cos (t * x)).
  Proof. exact (measurable_of_continuity_pt _ (continuity_pt_scale cos continuity_pt_cos t)). Qed.

  Lemma measurable_sin_scale (t : R) : IsMeasurableMap (fun x : R => sin (t * x)).
  Proof. exact (measurable_of_continuity_pt _ (continuity_pt_scale sin continuity_pt_sin t)). Qed.

  (** * 2. Examples *)

  Example measurable_cos_one : IsMeasurableMap (fun x : R => cos (1 * x))
    := measurable_cos_scale 1.

End MeasurableTrig.

End Classical.
