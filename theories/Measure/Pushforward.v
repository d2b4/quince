(** The image of a measure. For a measurable map [f : X -> Y] and a
    finite measure [mu] on [X], the image measure [pushforward f mu]
    gives a subset of [Y] the measure of its preimage. It is a finite
    measure on [Y] with the same total mass; the image along the
    identity is [mu], and the image along a composite is the image of
    the image.

    Original; Folland, *Real Analysis*, section 2.1 (the measure
    [mu ∘ f⁻¹]), for the statements.

    Contents:
    1. The image measure
    2. Identities and composites

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Universes.TruncType.
From Quince.Hierarchy Require Import Operations Notations HPropLattice CompleteLattice Subsets.
From Quince.Reals Require Import Axioms.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap FiniteMeasure.

Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. The image measure *)

Definition pushforward {X Y : Type} (f : X -> Y) (mu : (X -> HProp) -> R) : (Y -> HProp) -> R
  := fun V => mu (preimage f V).

Example pushforward_at {X Y : Type} (f : X -> Y) (mu : (X -> HProp) -> R) (V : Y -> HProp)
  : pushforward f mu V = mu (fun x => V (f x)) := idpath.

Section Image.

  Context {X Y : Type} `{Measurable X, Measurable Y} (f : X -> Y) `{!IsMeasurableMap f}
    (mu : (X -> HProp) -> R) `{!IsFiniteMeasure mu}.

  Lemma disjoint_preimage (V : nat -> Y -> HProp) (d : Disjoint V)
    : Disjoint (fun n => preimage f (V n)).
  Proof. intros m n x u v. exact (d m n (f x) u v). Qed.

  Global Instance isfinitemeasure_pushforward : IsFiniteMeasure (pushforward f mu).
  Proof.
    snapply Build_IsFiniteMeasure.
    - intros V mV. exact (measure_nonneg (mu := mu) _ (measurable_preimage (f := f) V mV)).
    - exact (measure_bot (mu := mu)).
    - intros V mV dV.
      exact (measure_sigma_additive (mu := mu) (fun n => preimage f (V n))
               (fun n => measurable_preimage (f := f) (V n) (mV n)) (disjoint_preimage V dV)).
  Qed.

  Lemma pushforward_top : pushforward f mu ⊤ = mu ⊤.
  Proof. reflexivity. Qed.

End Image.

(** * 2. Identities and composites *)

Example pushforward_idmap {X : Type} (mu : (X -> HProp) -> R)
  : pushforward idmap mu = mu := idpath.

Example pushforward_compose {X Y Z : Type} (f : X -> Y) (g : Y -> Z) (mu : (X -> HProp) -> R)
  : pushforward (g o f) mu = pushforward g (pushforward f mu) := idpath.

End Classical.
