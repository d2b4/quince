(** Fully faithful and essentially surjective functors. A functor
    carries isomorphisms to isomorphisms. It is fully faithful when its
    action on each hom-set is an equivalence, a proposition under
    Funext; the inverse action preserves identities and composition,
    so a fully faithful functor reflects isomorphisms. It is
    essentially surjective when every object is merely isomorphic to
    an image, and split essentially surjective when a preimage and an
    isomorphism are given for every object.

    Translated from UniMath CategoryTheory.Core.Functors
    ([functor_on_z_iso], [fully_faithful], [isaprop_fully_faithful],
    [identity_functor_is_fully_faithful], [weq_from_fully_faithful],
    [fully_faithful_inv_hom],
    [fully_faithful_inv_identity], [fully_faithful_inv_comp],
    [iso_from_fully_faithful_reflection], [essentially_surjective],
    [split_essentially_surjective]; Benedikt Ahrens, Chris Kapulkin,
    Mike Shulman) into the Coq-HoTT foundation; reproved onto the
    records of Functor and Iso, the hom action an [IsEquiv].

    Contents:
    1. Functors on isomorphisms
    2. Fully faithful functors
    3. Reflecting isomorphisms
    4. Essential surjectivity

    Layer: Categories.

    Provenance: UniMath; module UniMath.CategoryTheory.Core.Functors; commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 1399 upstream lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Categories Require Import Category Functor Iso.

(** * 1. Functors on isomorphisms *)

Definition functor_on_iso {C D : PreCategory} (F : Functor C D) {a b : C} (s : Iso a b)
  : Iso (F a) (F b).
Proof.
  refine (Build_Iso D (F a) (F b) (fmor F s)
            (Build_IsIso D (F a) (F b) _ (fmor F (iso_inv (iso_is_iso s))) _ _)).
  - exact ((fmor_comp F _ _)^ @ ap (fmor F) (iso_sect (iso_is_iso s)) @ fmor_id F a).
  - exact ((fmor_comp F _ _)^ @ ap (fmor F) (iso_retr (iso_is_iso s)) @ fmor_id F b).
Defined. (* data: its value is computed with *)

Example functor_on_iso_mor {C D : PreCategory} (F : Functor C D) {a b : C} (s : Iso a b)
  : iso_mor (functor_on_iso F s) = fmor F s := idpath.

Lemma functor_on_iso_id {C D : PreCategory} (F : Functor C D) (a : C)
  : functor_on_iso F (iso_id a) = iso_id (F a).
Proof. apply path_iso. exact (fmor_id F a). Qed.

(** * 2. Fully faithful functors *)

Definition fully_faithful {C D : PreCategory} (F : Functor C D) : Type
  := forall a b : C, IsEquiv (@fmor C D F a b).

Global Instance ishprop_fully_faithful `{Funext} {C D : PreCategory} (F : Functor C D)
  : IsHProp (fully_faithful F).
Proof. unfold fully_faithful. exact _. Qed.

Lemma identity_fully_faithful (C : PreCategory) : fully_faithful (functor_identity C).
Proof. intros a b. exact (isequiv_idmap _). Defined. (* data: the inverse on morphisms, which catiso_id_adj_equivalence_ob (CategoryIso) reduces *)

(** The action on [hom c a], as an equivalence. *)
Definition fmor_equiv {C D : PreCategory} (F : Functor C D) (FF : fully_faithful F) (c a : C)
  : hom c a <~> hom (F c) (F a)
  := Build_Equiv _ _ (@fmor C D F c a) (FF c a).

(** On the identity functor the equivalence is the identity. *)
Example fmor_equiv_identity {C : PreCategory} (c a : C) (f : hom c a)
  : fmor_equiv (functor_identity C) (identity_fully_faithful C) c a f = f
  := idpath.

Section Inverse.

  Context {C D : PreCategory} {F : Functor C D} (FF : fully_faithful F).

  Definition ff_inv {a b : C} (f : hom (F a) (F b)) : hom a b
    := @equiv_inv _ _ (@fmor C D F a b) (FF a b) f.

  Lemma fmor_ff_inv {a b : C} (f : hom (F a) (F b)) : fmor F (ff_inv f) = f.
  Proof. exact (@eisretr _ _ _ (FF a b) f). Qed.

  Lemma ff_inv_fmor {a b : C} (f : hom a b) : ff_inv (fmor F f) = f.
  Proof. exact (@eissect _ _ _ (FF a b) f). Qed.

  Lemma ff_inv_id (a : C) : ff_inv (cat_id (F a)) = cat_id a.
  Proof. exact (ap ff_inv (fmor_id F a)^ @ ff_inv_fmor _). Qed.

  Lemma ff_inv_comp {a b c : C} (f : hom (F a) (F b)) (g : hom (F b) (F c))
    : ff_inv (cat_comp f g) = cat_comp (ff_inv f) (ff_inv g).
  Proof.
    refine (ap ff_inv _ @ ff_inv_fmor _).
    refine (_ @ (fmor_comp F _ _)^). rewrite !fmor_ff_inv. reflexivity.
  Qed.

  (** * 3. Reflecting isomorphisms *)

  Definition ff_reflect_iso {a b : C} (s : Iso (F a) (F b)) : Iso a b.
  Proof.
    refine (Build_Iso C a b (ff_inv s) (Build_IsIso C a b _ (ff_inv (iso_inv (iso_is_iso s))) _ _)).
    - exact ((ff_inv_comp _ _)^ @ ap ff_inv (iso_sect (iso_is_iso s)) @ ff_inv_id a).
    - exact ((ff_inv_comp _ _)^ @ ap ff_inv (iso_retr (iso_is_iso s)) @ ff_inv_id b).
  Defined. (* data: its value is computed with *)

  Example ff_reflect_iso_mor {a b : C} (s : Iso (F a) (F b))
    : iso_mor (ff_reflect_iso s) = ff_inv s := idpath.

  Lemma functor_on_ff_reflect_iso {a b : C} (s : Iso (F a) (F b))
    : functor_on_iso F (ff_reflect_iso s) = s.
  Proof. apply path_iso. exact (fmor_ff_inv s). Qed.

End Inverse.

(** * 4. Essential surjectivity *)

Definition essentially_surjective {C D : PreCategory} (F : Functor C D) : Type
  := forall b : D, merely {a : C & Iso (F a) b}.

Definition split_essentially_surjective {C D : PreCategory} (F : Functor C D) : Type
  := forall b : D, {a : C & Iso (F a) b}.

Lemma split_essentially_surjective_merely {C D : PreCategory} (F : Functor C D)
  : split_essentially_surjective F -> essentially_surjective F.
Proof. intros h b. exact (tr (h b)). Qed.

Example identity_split_essentially_surjective (C : PreCategory)
  : split_essentially_surjective (functor_identity C)
  := fun b => (b; iso_id b).

Example identity_essentially_surjective (C : PreCategory)
  : essentially_surjective (functor_identity C)
  := split_essentially_surjective_merely _ (identity_split_essentially_surjective C).
