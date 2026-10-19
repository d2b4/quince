(** Measurable maps. A map between types with measurable subsets is
    measurable when the preimage of every measurable subset is
    measurable; identities and composites are measurable, as is every
    map out of a discrete σ-algebra. The subsets of [Y] whose preimage
    under [f : X -> Y] is measurable form a σ-algebra, the image of the
    σ-algebra of [X]; so a map into a generated σ-algebra is measurable
    as soon as the preimage of each generator is measurable. Over a
    σ-algebra on [X], being a measurable map is a proposition.

    Original; Folland, *Real Analysis*, section 2.1 (measurable maps and
    proposition 2.1), for the statements.

    Contents:
    1. Measurable maps
    2. The image σ-algebra
    3. Maps into a generated σ-algebra

    Layer: Measure.
    Dependencies: SigmaAlgebra, SigmaGenerated; Hierarchy Operations,
    Notations, HPropLattice, CompleteLattice, Subsets; HoTT Basics,
    Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations HPropLattice CompleteLattice Subsets.
From Quince.Measure Require Import SigmaAlgebra SigmaGenerated.

Local Open Scope hierarchy_scope.

(** * 1. Measurable maps *)

Class IsMeasurableMap {X Y : Type} `{Measurable X, Measurable Y} (f : X -> Y)
  := measurable_preimage : forall V, is_measurable V -> is_measurable (preimage f V).

Section Maps.

  Context {X Y Z : Type} `{Measurable X, Measurable Y, Measurable Z}.

  Global Instance measurable_idmap : IsMeasurableMap (idmap : X -> X) := fun V mV => mV.

  Global Instance measurable_compose (f : X -> Y) (g : Y -> Z) `{!IsMeasurableMap f}
    `{!IsMeasurableMap g}
    : IsMeasurableMap (g o f)
    := fun W mW => measurable_preimage (f := f) _ (measurable_preimage (f := g) W mW).

  (** Over a σ-algebra on [X], being measurable is a proposition. *)
  Global Instance ishprop_ismeasurablemap `{Funext} `{!IsSigmaAlgebra X} (f : X -> Y)
    : IsHProp (IsMeasurableMap f).
  Proof. unfold IsMeasurableMap. exact _. Defined.

End Maps.

Definition measurable_from_discrete (X : Type) {Y : Type} `{Measurable Y} (f : X -> Y)
  : @IsMeasurableMap X Y (measurable_discrete X) _ f
  := fun _ _ => tt.

(** * 2. The image σ-algebra *)

Section Image.

  Context {X Y : Type} (f : X -> Y).

  Definition measurable_image `{Measurable X} : Measurable Y
    := fun V => is_measurable (preimage f V).

  Definition issigmaalgebra_image `{IsSigmaAlgebra X} : @IsSigmaAlgebra Y (measurable_image).
  Proof.
    snapply Build_IsSigmaAlgebra; unfold is_measurable, measurable_image.
    - intro V. exact _.
    - exact measurable_bot.
    - intros U V mU c. exact (measurable_complement_of _ _ mU (fun x => c (f x))).
    - intros U mU. exact (measurable_sup (fun n => preimage f (U n)) mU).
  Defined.

  Definition measurable_to_image `{Measurable X}
    : @IsMeasurableMap X Y _ measurable_image f
    := fun V mV => mV.

  (** * 3. Maps into a generated σ-algebra *)

  Definition measurable_into_generated `{IsSigmaAlgebra X} (F : (Y -> HProp) -> Type)
    (hF : forall V, F V -> is_measurable (preimage f V))
    : @IsMeasurableMap X Y _ (measurable_generated F) f
    := fun V g => g measurable_image issigmaalgebra_image hF.

End Image.

Example measurable_image_at {X Y : Type} `{Measurable X} (f : X -> Y) (V : Y -> HProp)
  : measurable_image f V = is_measurable (fun x => V (f x)) := idpath.

Example measurable_compose_apply {X : Type} `{Measurable X} (V : X -> HProp)
  (mV : is_measurable V)
  : measurable_compose idmap idmap V mV = mV := idpath.
