(** Functors between precategories: the record [Functor] of an object
    map [fobj] and a morphism map [fmor] that preserves identities and
    composition, with named projections; the identity functor,
    composition of functors, the opposite of a functor, and the
    monotone maps of preorders as functors.

    Translated from UniMath CategoryTheory.Core.Functors ([functor_data],
    [is_functor], [functor_id], [functor_comp], [functor_identity],
    [functor_composite]; Benedikt Ahrens, Chris Kapulkin, Mike Shulman)
    and CategoryTheory.opp_precat ([functor_opp]) into the Coq-HoTT
    foundation; a record with named projections in place of iterated
    sigma types.

    Contents:
    1. The record [Functor]
    2. Identity and composition
    3. The opposite functor

    Layer: Categories.
    Dependencies: Category; Hierarchy Operations, Notations; HoTT Basics,
    Types.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category.

(** * 1. The record [Functor] *)

Record Functor (C D : PreCategory) := {
  fobj :> C -> D ;
  fmor : forall {a b : C}, hom a b -> hom (fobj a) (fobj b) ;
  fmor_id : forall a : C, fmor (cat_id a) = cat_id (fobj a) ;
  fmor_comp : forall (a b c : C) (f : hom a b) (g : hom b c),
    fmor (cat_comp f g) = cat_comp (fmor f) (fmor g) }.

Arguments fobj {C D} _ _.
Arguments fmor {C D} _ {a b} _.
Arguments fmor_id {C D} _ _.
Arguments fmor_comp {C D} _ {a b c} _ _.

(** * 2. Identity and composition *)

Definition functor_identity (C : PreCategory) : Functor C C.
Proof.
  snapply (Build_Functor C C idmap (fun a b f => f)).
  - intro a. reflexivity.
  - intros a b c f g. reflexivity.
Defined. (* data: its value is computed with *)

Example functor_identity_fmor (C : PreCategory) (a b : C) (f : hom a b)
  : fmor (functor_identity C) f = f := idpath.

Definition functor_compose {C D E : PreCategory} (F : Functor C D) (G : Functor D E)
  : Functor C E.
Proof.
  snapply (Build_Functor C E (fun a => G (F a)) (fun a b f => fmor G (fmor F f))).
  - intro a. exact (ap (fmor G) (fmor_id F a) @ fmor_id G (F a)).
  - intros a b c f g. exact (ap (fmor G) (fmor_comp F f g) @ fmor_comp G _ _).
Defined. (* data: its value is computed with *)

Example functor_compose_fobj {C D E : PreCategory} (F : Functor C D) (G : Functor D E) (a : C)
  : functor_compose F G a = G (F a) := idpath.

Lemma functor_compose_fmor_id_left {C D : PreCategory} (F : Functor C D) (a b : C) (f : hom a b)
  : fmor (functor_compose (functor_identity C) F) f = fmor F f.
Proof. reflexivity. Qed.

(** * 3. The opposite functor *)

Definition functor_opp {C D : PreCategory} (F : Functor C D)
  : Functor (opposite C) (opposite D).
Proof.
  snapply (Build_Functor (opposite C) (opposite D) (fobj F)
             (fun a b (f : @hom C _ b a) => @fmor C D F b a f)).
  - intro a. exact (fmor_id F a).
  - intros a b c f g. exact (@fmor_comp C D F c b a g f).
Defined. (* data: its value is computed with *)

Example functor_opp_fobj {C D : PreCategory} (F : Functor C D) (a : C)
  : functor_opp F a = F a := idpath.
