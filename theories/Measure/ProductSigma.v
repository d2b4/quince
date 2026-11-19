(** Product σ-algebras. For measurable spaces [X] and [Y], a measurable
    rectangle is a subset [A × B] of [X × Y] with [A] and [B] measurable;
    the rectangles are a π-system, and the σ-algebra they generate is the
    product σ-algebra. The projections are measurable for it, and the
    sections [E_x = {y | (x, y) ∈ E}] and [E^y = {x | (x, y) ∈ E}] of a
    member are measurable: the subsets whose sections are all measurable
    are a σ-algebra holding the rectangles, whose sections are [B] or
    [⊥], [A] or [⊥].

    Original; Folland, *Real Analysis*, sections 1.2 and 2.5
    (Proposition 2.34), for the statements; FormalML
    ProbTheory/ProductSpace ([is_measurable_rectangle]) read for the
    shape.

    Contents:
    1. Rectangles
    2. The product σ-algebra and the projections
    3. Sections

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets.
From Quince.Measure Require Import SigmaAlgebra SigmaGenerated MeasurableMap PiLambda.

Local Open Scope hierarchy_scope.

(** * 1. Rectangles *)

Definition rect {X Y : Type} (A : X -> HProp) (B : Y -> HProp) : X * Y -> HProp
  := fun p => A (fst p) ⊓ B (snd p).

Example rect_at {X Y : Type} (A : X -> HProp) (B : Y -> HProp) (x : X) (y : Y)
  : rect A B (x, y) = A x ⊓ B y := idpath.

Definition section_l {X Y : Type} (E : X * Y -> HProp) (x : X) : Y -> HProp := fun y => E (x, y).

Definition section_r {X Y : Type} (E : X * Y -> HProp) (y : Y) : X -> HProp := fun x => E (x, y).

Example section_l_at {X Y : Type} (E : X * Y -> HProp) (x : X) (y : Y)
  : section_l E x y = E (x, y) := idpath.

Example section_r_at {X Y : Type} (E : X * Y -> HProp) (x : X) (y : Y)
  : section_r E y x = E (x, y) := idpath.

Section Rectangles.

  Context {X Y : Type} `{IsSigmaAlgebra X} `{IsSigmaAlgebra Y}.

  Definition is_rectangle (E : X * Y -> HProp) : Type
    := {A : X -> HProp & {B : Y -> HProp
          & {_ : is_measurable A & {_ : is_measurable B & rect A B = E}}}}.

  Definition rectangle_of (A : X -> HProp) (B : Y -> HProp) (mA : is_measurable A)
    (mB : is_measurable B)
    : is_rectangle (rect A B)
    := (A; (B; (mA; (mB; idpath)))).

  Example rectangle_of_fst (A : X -> HProp) (B : Y -> HProp) (mA : is_measurable A)
    (mB : is_measurable B)
    : (rectangle_of A B mA mB).1 = A := idpath.

  Global Instance ispisystem_rectangle `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsPiSystem is_rectangle.
  Proof.
    intros E F [A [B [mA [mB p]]]] [A' [B' [mA' [mB' q]]]]. destruct p, q.
    refine (A ⊓ A'; (B ⊓ B'; (measurable_meet _ _ mA mA'; (measurable_meet _ _ mB mB'; _)))).
    apply path_subset; intros [x y] [[a a'] [b b']]; exact ((a, b), (a', b')).
  Qed.

  (** * 2. The product σ-algebra and the projections *)

  Definition measurable_prod : Measurable (X * Y) := measurable_generated is_rectangle.

  Definition issigmaalgebra_prod `{Funext} : @IsSigmaAlgebra (X * Y) measurable_prod
    := issigmaalgebra_generated is_rectangle.

  Definition measurable_rect (A : X -> HProp) (B : Y -> HProp) (mA : is_measurable A)
    (mB : is_measurable B)
    : measurable_prod (rect A B)
    := generated_base is_rectangle _ (rectangle_of A B mA mB).

  Example measurable_rect_at (A : X -> HProp) (B : Y -> HProp) (mA : is_measurable A)
    (mB : is_measurable B)
    : measurable_rect A B mA mB = generated_base is_rectangle _ (rectangle_of A B mA mB)
    := idpath.

  Example issigmaalgebra_prod_bot `{Funext}
    : @measurable_bot _ _ issigmaalgebra_prod = fun M s _ => @measurable_bot _ M s
    := idpath.

  Example measurable_prod_at (E : X * Y -> HProp)
    : measurable_prod E = measurable_generated is_rectangle E := idpath.


  Lemma measurable_fst `{ua : Univalence} : @IsMeasurableMap (X * Y) X measurable_prod _ fst.
  Proof.
    intros A mA. refine (transport measurable_prod _ (measurable_rect A ⊤ mA measurable_top)).
    apply path_subset; intros [x y]; [exact fst | exact (fun a => (a, tt))].
  Qed.

  Lemma measurable_snd `{ua : Univalence} : @IsMeasurableMap (X * Y) Y measurable_prod _ snd.
  Proof.
    intros B mB. refine (transport measurable_prod _ (measurable_rect ⊤ B measurable_top mB)).
    apply path_subset; intros [x y]; [exact snd | exact (fun b => (tt, b))].
  Qed.

  (** * 3. Sections *)


  Lemma measurable_section_l_rect `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : X -> HProp) (B : Y -> HProp) (mB : is_measurable B) (x : X)
    : is_measurable (section_l (rect A B) x).
  Proof.
    destruct (LEM (A x) _) as [a | na].
    - refine (measurable_ext B _ (fun y b => (a, b)) (fun y => snd) mB).
    - refine (measurable_ext ⊥ _ (fun y e => Empty_rec e) (fun y w => na (fst w)) measurable_bot).
  Qed.

  Lemma measurable_section_r_rect `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : X -> HProp) (B : Y -> HProp) (mA : is_measurable A) (y : Y)
    : is_measurable (section_r (rect A B) y).
  Proof.
    destruct (LEM (B y) _) as [b | nb].
    - refine (measurable_ext A _ (fun x a => (a, b)) (fun x => fst) mA).
    - refine (measurable_ext ⊥ _ (fun x e => Empty_rec e) (fun x w => nb (snd w)) measurable_bot).
  Qed.

  (** The subsets whose sections are all measurable form a σ-algebra. *)
  Definition issigmaalgebra_sections_l `{ua : Univalence}
    : @IsSigmaAlgebra (X * Y) (fun E => forall x, is_measurable (section_l E x)).
  Proof.
    snapply Build_IsSigmaAlgebra.
    - intros E. exact _.
    - intros x. exact measurable_bot.
    - intros U V mU c x. exact (measurable_complement_of _ _ (mU x) (fun y => c (x, y))).
    - intros U mU x. exact (measurable_sup _ (fun n => mU n x)).
  Defined. (* computes: its measurability proofs are compared by conversion, as in the measurable_bot examples *)

  Definition issigmaalgebra_sections_r `{ua : Univalence}
    : @IsSigmaAlgebra (X * Y) (fun E => forall y, is_measurable (section_r E y)).
  Proof.
    snapply Build_IsSigmaAlgebra.
    - intros E. exact _.
    - intros y. exact measurable_bot.
    - intros U V mU c y. exact (measurable_complement_of _ _ (mU y) (fun x => c (x, y))).
    - intros U mU y. exact (measurable_sup _ (fun n => mU n y)).
  Defined. (* computes: its measurability proofs are compared by conversion, as in the measurable_bot examples *)

  Example issigmaalgebra_sections_l_bot `{ua : Univalence}
    : @measurable_bot _ _ issigmaalgebra_sections_l = fun x => measurable_bot := idpath.

  Example issigmaalgebra_sections_r_bot `{ua : Univalence}
    : @measurable_bot _ _ issigmaalgebra_sections_r = fun y => measurable_bot := idpath.

  Theorem measurable_section_l `{lem : ExcludedMiddle} `{ua : Univalence}
      (E : X * Y -> HProp) (mE : measurable_prod E) (x : X)
    : is_measurable (section_l E x).
  Proof.
    refine (@generated_least (X * Y) is_rectangle _ issigmaalgebra_sections_l _ E mE x).
    intros V [A [B [mA [mB p]]]]. destruct p. exact (measurable_section_l_rect A B mB).
  Qed.

  Theorem measurable_section_r `{lem : ExcludedMiddle} `{ua : Univalence}
      (E : X * Y -> HProp) (mE : measurable_prod E) (y : Y)
    : is_measurable (section_r E y).
  Proof.
    refine (@generated_least (X * Y) is_rectangle _ issigmaalgebra_sections_r _ E mE y).
    intros V [A [B [mA [mB p]]]]. destruct p. exact (measurable_section_r_rect A B mA).
  Qed.

End Rectangles.
