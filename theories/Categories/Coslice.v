(** Coslice precategories. Under an object [x] of [C], the objects of
    [x / C] are morphisms [f : x -> a] and a morphism from [f] to
    [g : x -> b] is an [h : a -> b] with [f · h = g]; two are equal when
    their underlying morphisms are. Forgetting the maps from [x] is a
    functor to [C].

    Translated from UniMath CategoryTheory.coslicecat
    ([coslicecat_ob], [coslicecat_mor], [coslice_precat]; Langston
    Barrett) into the Coq-HoTT foundation; reproved onto the operation
    classes.

    Contents:
    1. The coslice precategory
    2. The forgetful functor

    Layer: Categories.
    Dependencies: Category, Functor; Hierarchy Operations, Notations;
    HoTT Basics, Types.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor.

Section Coslice.

  Context (C : PreCategory) (x : C).

  (** * 1. The coslice precategory *)

  Definition coslice_ob : Type := {a : C & hom x a}.

  #[local] Instance hom_coslice : Hom coslice_ob
    := fun f g => {h : hom f.1 g.1 & cat_comp f.2 h = g.2}.

  #[local] Instance catid_coslice : CatId coslice_ob := fun f => (cat_id f.1; id_right f.2).

  #[local] Instance catcomp_coslice : CatComp coslice_ob
    := fun f g k s t => (cat_comp s.1 t.1; assoc _ _ _ @ ap (fun w => cat_comp w t.1) s.2 @ t.2).

  Lemma path_coslice_mor {f g : coslice_ob} (s t : hom f g) : s.1 = t.1 -> s = t.
  Proof. intro e. exact (path_sigma_hprop s t e). Defined.

  #[local] Instance isprecategory_coslice : IsPreCategory coslice_ob.
  Proof.
    snapply Build_IsPreCategory.
    - intros f g. unfold hom, hom_coslice. exact _.
    - intros f g s. apply path_coslice_mor. exact (id_left s.1).
    - intros f g s. apply path_coslice_mor. exact (id_right s.1).
    - intros f g k l s t u. apply path_coslice_mor. exact (assoc s.1 t.1 u.1).
  Defined.

  Definition coslice : PreCategory := Build_PreCategory coslice_ob _ _ _ _.

  Example coslice_id_mor (f : coslice) : (cat_id f).1 = cat_id f.1 := idpath.

  (** * 2. The forgetful functor *)

  Definition coslice_forget : Functor coslice C
    := Build_Functor coslice C pr1 (fun f g s => s.1) (fun _ => idpath) (fun _ _ _ _ _ => idpath).

  Example coslice_forget_fobj (f : coslice) : coslice_forget f = f.1 := idpath.

End Coslice.
