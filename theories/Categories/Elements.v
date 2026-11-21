(** The category of elements of a set-valued functor [X] on [C]. Its
    objects are pairs of an object [c] and an element [x] of [X c]; a
    morphism from [(c, x)] to [(d, y)] is a morphism [f : c -> d] with
    [X f x = y], composed as in [C], so two morphisms are equal when
    their underlying morphisms are. Forgetting the elements is a functor
    to [C], and it reflects isomorphisms. The category of sets, and so
    this file, assumes Funext. A natural transformation
    [α : X -> Y] sends [(c, x)] to [(c, α_c x)], a functor between the
    categories of elements over [C].

    Translated from UniMath CategoryTheory.Elements ([cat_of_elems],
    [cat_of_elems_forgetful], [is_z_iso_cat_of_elems]; Dan Grayson,
    Anders Mörtberg) into the Coq-HoTT foundation; the operation
    instances are on the sigma type of objects, not a displayed
    category's total category. [path_elem_mor] and
    [elements_on_nattrans] follow [cat_of_elems_mor_eq] and
    [cat_of_elems_on_nat_trans] of the module's earlier, sigma-type
    version, which it keeps only inside a comment; the functoriality in
    the functor has no compiled counterpart there.

    Contents:
    1. The precategory of elements
    2. The forgetful functor reflects isomorphisms
    3. Functoriality in the functor

    Layer: Categories.

    Provenance: UniMath; module UniMath.CategoryTheory.Elements; commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 706 upstream lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Iso Functor NaturalTransformation.

Section Elements.

  Context `{Funext} {C : PreCategory} (X : Functor C hset_precategory).

  (** * 1. The precategory of elements *)

  Definition Element : Type := {c : C & X c}.

  #[local] Instance hom_elements : Hom Element
    := fun a b => {f : hom a.1 b.1 & fmor X f a.2 = b.2}.

  Lemma path_elem_mor {a b : Element} (f g : hom a b) : f.1 = g.1 -> f = g.
  Proof. intro e. exact (path_sigma_hprop f g e). Qed.

  #[local] Instance catid_elements : CatId Element
    := fun a => (cat_id a.1; ap10 (fmor_id X a.1) a.2).

  #[local] Instance catcomp_elements : CatComp Element
    := fun a b c f g => (cat_comp f.1 g.1; ap10 (fmor_comp X f.1 g.1) a.2 @ ap (fmor X g.1) f.2 @ g.2).

  #[local] Instance isprecategory_elements : IsPreCategory Element.
  Proof.
    snapply Build_IsPreCategory.
    - intros a b. unfold hom, hom_elements. exact _.
    - intros a b f. apply path_elem_mor. exact (id_left f.1).
    - intros a b f. apply path_elem_mor. exact (id_right f.1).
    - intros a b c d f g h. apply path_elem_mor. exact (assoc f.1 g.1 h.1).
  Qed.

  Definition elements : PreCategory := Build_PreCategory Element _ _ _ _.

  Example elements_comp_mor (a b c : elements) (f : hom a b) (g : hom b c)
    : (cat_comp f g).1 = cat_comp f.1 g.1 := idpath.

  (** * 2. The forgetful functor reflects isomorphisms *)

  Definition elements_forget : Functor elements C
    := Build_Functor elements C pr1 (fun a b f => f.1) (fun _ => idpath) (fun _ _ _ _ _ => idpath).

  Example elements_forget_fmor (a b : elements) (f : hom a b) : fmor elements_forget f = f.1
    := idpath.

  Definition elements_reflect_iso {a b : elements} (f : hom a b) (i : IsIso (C := C) f.1)
    : IsIso f.
  Proof.
    snrefine (Build_IsIso elements a b f (iso_inv i; _) _ _).
    - refine (ap (fmor X (iso_inv i)) f.2^ @ _).
      refine ((ap10 (fmor_comp X f.1 (iso_inv i)) a.2)^ @ _).
      exact (ap (fun m => fmor X m a.2) (iso_sect i) @ ap10 (fmor_id X a.1) a.2).
    - apply path_elem_mor. exact (iso_sect i).
    - apply path_elem_mor. exact (iso_retr i).
  Defined. (* data: its value is computed with *)

End Elements.

(** * 3. Functoriality in the functor *)

Definition elements_on_nattrans `{Funext} {C : PreCategory} {X Y : Functor C hset_precategory}
  (s : NatTrans X Y) : Functor (elements X) (elements Y).
Proof.
  snapply (Build_Functor (elements X) (elements Y) (fun a => (a.1; s a.1 a.2))
             (fun a b f => (f.1; (ap10 (nt_natural s f.1) a.2)^ @ ap (s b.1) f.2))).
  - intro a. apply path_elem_mor. reflexivity.
  - intros a b c f g. apply path_elem_mor. reflexivity.
Defined. (* data: its value is computed with *)

Example elements_on_nattrans_ob `{Funext} {C : PreCategory} {X Y : Functor C hset_precategory}
  (s : NatTrans X Y) (c : C) (x : X c)
  : elements_on_nattrans s (c; x) = ((c; s c x) : elements Y) := idpath.
