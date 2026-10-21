(** Comma precategories. For functors [F : A -> C] and [G : B -> C],
    an object of [F ↓ G] is a triple [(a, b, f : F a -> G b)] and a
    morphism to [(a', b', f')] is a pair [(u, v)] of morphisms with
    [F u · f' = f · G v]. The two projections are functors, and the
    morphisms [f] are the components of a natural transformation
    [F π₁ => G π₂], the comma square. The comma of two identities is
    the arrow category.

    Translated from UniMath CategoryTheory.CommaCategories
    ([comma_disp_cat_ob_mor], [comma], [comma_pr1], [comma_pr2],
    [comma_commute]; Benedikt Ahrens, Anthony Bordg, Niels van der
    Weide) into the Coq-HoTT foundation; reproved directly onto the
    operation classes rather than as the total category of a displayed
    category.

    Contents:
    1. The comma precategory
    2. Projections and the comma square
    3. The arrow category

    Layer: Categories.
    Dependencies: Category, Functor, NaturalTransformation; Hierarchy
    Operations, Notations; HoTT Basics, Types.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor NaturalTransformation.

Section Comma.

  Context {A B C : PreCategory} (F : Functor A C) (G : Functor B C).

  (** * 1. The comma precategory *)

  Definition comma_ob : Type := {a : A & {b : B & hom (F a) (G b)}}.

  #[local] Instance hom_comma : Hom comma_ob
    := fun s t => {uv : hom s.1 t.1 * hom s.2.1 t.2.1
                   & cat_comp (fmor F (fst uv)) t.2.2 = cat_comp s.2.2 (fmor G (snd uv))}.

  #[local] Instance catid_comma : CatId comma_ob.
  Proof.
    intro s. refine ((cat_id s.1, cat_id s.2.1); _). cbn.
    rewrite (fmor_id F), (fmor_id G). exact (id_left _ @ (id_right _)^).
  Defined. (* data: an instance whose fields are computed with *)

  #[local] Instance catcomp_comma : CatComp comma_ob.
  Proof.
    intros s t r m n. refine ((cat_comp (fst m.1) (fst n.1), cat_comp (snd m.1) (snd n.1)); _). cbn.
    rewrite (fmor_comp F), (fmor_comp G).
    refine (assoc' _ _ _ @ ap (cat_comp _) n.2 @ assoc _ _ _ @ _).
    refine (ap (fun w => cat_comp w _) m.2 @ assoc' _ _ _).
  Defined. (* data: an instance whose fields are computed with *)

  Lemma path_comma_mor {s t : comma_ob} (m n : hom s t) : m.1 = n.1 -> m = n.
  Proof. intro e. exact (path_sigma_hprop m n e). Qed.

  #[local] Instance isprecategory_comma : IsPreCategory comma_ob.
  Proof.
    snapply Build_IsPreCategory.
    - intros s t. unfold hom, hom_comma. exact _.
    - intros s t m. apply path_comma_mor. exact (path_prod' (id_left _) (id_left _)).
    - intros s t m. apply path_comma_mor. exact (path_prod' (id_right _) (id_right _)).
    - intros s t r q m n k. apply path_comma_mor. exact (path_prod' (assoc _ _ _) (assoc _ _ _)).
  Qed.

  Definition comma : PreCategory := Build_PreCategory comma_ob _ _ _ _.

  Example comma_comp_fst (s t r : comma) (m : hom s t) (n : hom t r)
    : fst (cat_comp m n).1 = cat_comp (fst m.1) (fst n.1) := idpath.

  (** * 2. Projections and the comma square *)

  Definition comma_pr1 : Functor comma A
    := Build_Functor comma A pr1 (fun s t m => fst m.1) (fun _ => idpath) (fun _ _ _ _ _ => idpath).

  Definition comma_pr2 : Functor comma B
    := Build_Functor comma B (fun s => s.2.1) (fun s t m => snd m.1) (fun _ => idpath)
         (fun _ _ _ _ _ => idpath).

  Definition comma_square
    : NatTrans (functor_compose comma_pr1 F) (functor_compose comma_pr2 G)
    := Build_NatTrans comma C (functor_compose comma_pr1 F) (functor_compose comma_pr2 G)
         (fun s => s.2.2) (fun s t m => m.2).

  Example comma_square_component (s : comma) : comma_square s = s.2.2 := idpath.

End Comma.

(** * 3. The arrow category *)

Definition arrow_category (C : PreCategory) : PreCategory
  := comma (functor_identity C) (functor_identity C).

Example arrow_category_ob (C : PreCategory)
  : cat_ob (arrow_category C) = {a : C & {b : C & hom a b}} := idpath.
