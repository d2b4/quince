(** Zero objects. A zero object is both initial and terminal. For a
    zero object [Z], the zero morphism [a -> b] is the composite
    [a -> Z -> b]; every composite through [Z] is it, a zero morphism
    composed with anything on either side is again zero, and the only
    endomorphism of [Z] is its identity. The zero morphisms do not
    depend on the zero object chosen, and any two zero objects are
    isomorphic. A zero object is one of the opposite precategory, with
    the same zero morphisms read backwards. In the one-object
    precategory the object is a zero object.

    Translated from UniMath CategoryTheory.Limits.Zero ([isZero],
    [Zero], [ZeroArrowFrom], [ZeroArrowTo], [ArrowsToZero],
    [ArrowsFromZero], [ZeroArrow], [ZeroArrowEq], [ZeroArrow_comp_left],
    [ZeroArrow_comp_right], [ZeroEndo_is_identity], [z_iso_Zeros],
    [ZerosArrowEq]; the module names no author) into the Coq-HoTT
    foundation, over Terminal's [IsInitial] and [IsTerminal].

    Contents:
    1. Zero objects and zero morphisms
    2. Independence of the zero object
    3. The opposite
    4. Example: the one-object precategory

    Layer: Categories.
    Dependencies: Category, Iso, Terminal; Hierarchy Operations,
    Notations; HoTT Basics, Types.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Iso Terminal.

(** * 1. Zero objects and zero morphisms *)

Definition IsZero {C : PreCategory} (z : C) : Type := IsInitial z * IsTerminal z.

Record ZeroObject (C : PreCategory) := {
  zero_ob :> C ;
  zero_is : IsZero zero_ob }.

Arguments zero_ob {C} _.
Arguments zero_is {C} _.

Section ZeroArrows.

  Context {C : PreCategory} (Z : ZeroObject C).

  Definition zero_from (b : C) : hom (zero_ob Z) b := @center _ (fst (zero_is Z) b).

  Definition zero_to (a : C) : hom a (zero_ob Z) := @center _ (snd (zero_is Z) a).

  Lemma zero_from_unique {b : C} (f g : hom (zero_ob Z) b) : f = g.
  Proof. exact (@path_contr _ (fst (zero_is Z) b) f g). Qed.

  Lemma zero_to_unique {a : C} (f g : hom a (zero_ob Z)) : f = g.
  Proof. exact (@path_contr _ (snd (zero_is Z) a) f g). Qed.

  Definition zero_arrow (a b : C) : hom a b := cat_comp (zero_to a) (zero_from b).

  Example zero_arrow_unfold (a b : C) : zero_arrow a b = cat_comp (zero_to a) (zero_from b)
    := idpath.

  Lemma zero_arrow_eq {a b : C} (f : hom a (zero_ob Z)) (g : hom (zero_ob Z) b) : cat_comp f g = zero_arrow a b.
  Proof. exact (ap011 cat_comp (zero_to_unique _ _) (zero_from_unique _ _)). Qed.

  Lemma zero_arrow_comp_l {a b c : C} (f : hom b c) : cat_comp (zero_arrow a b) f = zero_arrow a c.
  Proof. exact (assoc' _ _ _ @ zero_arrow_eq _ _). Qed.

  Lemma zero_arrow_comp_r {a b c : C} (f : hom a b) : cat_comp f (zero_arrow b c) = zero_arrow a c.
  Proof. exact (assoc _ _ _ @ zero_arrow_eq _ _). Qed.

  Lemma zero_endo_id (f : hom (zero_ob Z) (zero_ob Z)) : f = cat_id (zero_ob Z).
  Proof. exact (zero_to_unique _ _). Qed.

End ZeroArrows.

Arguments zero_from {C} Z b.
Arguments zero_to {C} Z a.
Arguments zero_arrow {C} Z a b.

(** * 2. Independence of the zero object *)

Lemma zero_arrows_agree {C : PreCategory} (Z Z' : ZeroObject C) (a b : C)
  : zero_arrow Z a b = zero_arrow Z' a b.
Proof.
  unfold zero_arrow at 1.
  refine (ap (cat_comp _) (zero_from_unique Z (zero_from Z b) (cat_comp (zero_from Z (zero_ob Z')) (zero_from Z' b))) @ _).
  exact (assoc _ _ _ @ zero_arrow_eq Z' _ _).
Qed.

Definition iso_zero {C : PreCategory} (Z Z' : ZeroObject C) : Iso (zero_ob Z) (zero_ob Z')
  := iso_initial (fst (zero_is Z)) (fst (zero_is Z')).

Example iso_zero_mor {C : PreCategory} (Z Z' : ZeroObject C) : iso_mor (iso_zero Z Z') = zero_from Z (zero_ob Z')
  := idpath.

(** * 3. The opposite *)

Definition opposite_zero {C : PreCategory} (Z : ZeroObject C) : ZeroObject (opposite C)
  := Build_ZeroObject (opposite C) (zero_ob Z) (snd (zero_is Z), fst (zero_is Z)).

Example opposite_zero_ob {C : PreCategory} (Z : ZeroObject C) : zero_ob (opposite_zero Z) = zero_ob Z
  := idpath.

Example opposite_zero_arrow {C : PreCategory} (Z : ZeroObject C) (a b : C)
  : zero_arrow (opposite_zero Z) b a = zero_arrow Z a b := idpath.

(** * 4. Example: the one-object precategory *)

Definition unit_zero : ZeroObject unit_precategory
  := Build_ZeroObject unit_precategory (tt : unit_precategory) (fun _ => contr_unit, fun _ => contr_unit).

Example unit_zero_arrow : zero_arrow unit_zero (tt : unit_precategory) tt = tt := idpath.
