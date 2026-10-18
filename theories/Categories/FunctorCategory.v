(** The functor precategory: under Funext, the functors from [C] to [D]
    with natural transformations as morphisms, the identity
    transformation and vertical composition form a precategory; its
    laws hold componentwise by [path_nattrans].

    Translated from UniMath CategoryTheory.FunctorCategory
    ([functor_precategory], [functor_category]; Benedikt Ahrens, Chris
    Kapulkin, Mike Shulman) into the Coq-HoTT foundation; the
    operation instances are local and named, the record
    [functor_precategory] is the interface.

    Contents:
    1. Operation instances on functors
    2. [IsPreCategory] and [functor_precategory]

    Layer: Categories.
    Dependencies: Category, Functor, NaturalTransformation; Hierarchy
    Operations, Notations; HoTT Basics, Types.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor NaturalTransformation.

Section FunctorCategory.

  Context `{Funext} (C D : PreCategory).

  (** * 1. Operation instances on functors *)

  #[local] Instance hom_functor : Hom (Functor C D) := fun F G => NatTrans F G.
  #[local] Instance catid_functor : CatId (Functor C D) := nattrans_id.
  #[local] Instance catcomp_functor : CatComp (Functor C D) := fun F G H s t => nattrans_comp s t.

  (** * 2. [IsPreCategory] and [functor_precategory] *)

  #[local] Instance isprecategory_functor : IsPreCategory (Functor C D).
  Proof.
    snapply Build_IsPreCategory.
    - intros F G. exact (ishset_nattrans (F := F) (G := G)).
    - intros F G s. apply path_nattrans. intro a. exact (id_left (s a)).
    - intros F G s. apply path_nattrans. intro a. exact (id_right (s a)).
    - intros F G K L s t u. apply path_nattrans. intro a. exact (assoc (s a) (t a) (u a)).
  Defined.

  Definition functor_precategory : PreCategory := Build_PreCategory (Functor C D) _ _ _ _.

  Example functor_precategory_id (F : Functor C D) (a : C)
    : nt_component (@cat_id functor_precategory _ _ F) a = cat_id (F a) := idpath.

End FunctorCategory.
