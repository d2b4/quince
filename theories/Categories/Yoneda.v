(** The Yoneda lemma. Under Funext, every object [a] of a precategory
    [C] gives a presheaf [yoneda_obj a], sending [x] to the set of
    morphisms from [x] to [a]. For any presheaf [F], natural
    transformations from [yoneda_obj a] to [F] correspond to elements
    of [F a], by evaluation at the identity ([yoneda_lemma]). The
    action [yoneda_mor] of the Yoneda embedding on morphisms is an
    equivalence on each hom-set ([yoneda_fully_faithful]); the Yoneda
    functor itself, with its identity and composition laws into the
    presheaf category, is not built here.

    Translated from UniMath CategoryTheory.yoneda ([yoneda_objects],
    [yoneda_morphisms], [yoneda_map_1], [yoneda_map_2], [yoneda_weq],
    and of [yoneda_fully_faithful] the statement for each pair of
    objects, without the functor [yoneda]; Benedikt Ahrens, Chris
    Kapulkin, Mike Shulman) into the Coq-HoTT foundation; presheaves
    are Functor (opposite C) hset_precategory.

    Contents:
    1. Representable presheaves
    2. The Yoneda lemma
    3. The action on morphisms an equivalence

    Layer: Categories.

    Provenance: UniMath; module UniMath.CategoryTheory.yoneda; commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 411 upstream lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor NaturalTransformation.

Section Yoneda.

  Context `{Funext} (C : PreCategory).

  (** * 1. Representable presheaves *)

  Definition hom_set (x a : C) : HSet := Build_HSet (hom x a).

  Definition yoneda_obj (a : C) : Functor (opposite C) hset_precategory.
  Proof.
    snapply (Build_Functor (opposite C) hset_precategory (fun x => hom_set x a)
               (fun x y (f : @hom C _ y x) (g : @hom C _ x a) => @cat_comp C (cat_hom C) (cat_compm C) y x a f g)).
    - intro x. apply path_forall. intro g. exact (id_left g).
    - intros x y z f g. apply path_forall. intro h. exact (@assoc' C _ _ _ _ z y x a g f h).
  Defined. (* data: its value is computed with *)

  Example yoneda_obj_fmor (a x y : C) (f : @hom C _ y x) (g : @hom C _ x a)
    : @fmor _ _ (yoneda_obj a) x y f g = cat_comp f g := idpath.

  (** * 2. The Yoneda lemma *)

  Definition yoneda_map (F : Functor (opposite C) hset_precategory) (a : C)
    (s : NatTrans (yoneda_obj a) F) : F a
    := s a (cat_id a).

  Definition yoneda_inv (F : Functor (opposite C) hset_precategory) (a : C) (u : F a)
    : NatTrans (yoneda_obj a) F.
  Proof.
    snapply (Build_NatTrans _ _ (yoneda_obj a) F
               (fun x (g : @hom C _ x a) => @fmor _ _ F a x g u)).
    intros x y f. apply path_forall. intro g.
    exact (ap10 (@fmor_comp _ _ F a x y g f) u).
  Defined. (* data: its value is computed with *)

  Theorem yoneda_lemma (F : Functor (opposite C) hset_precategory) (a : C)
    : NatTrans (yoneda_obj a) F <~> F a.
  Proof.
    refine (equiv_adjointify (yoneda_map F a) (yoneda_inv F a) _ _).
    - intro u. exact (ap10 (fmor_id F a) u).
    - intro s. apply path_nattrans. intro x. apply path_forall. intro g.
      refine ((ap10 (nt_natural s (a := a) (b := x) g) (cat_id a))^ @ _).
      exact (ap (s x) (id_right g)).
  Defined. (* data: an equivalence, whose inverse yoneda_fully_faithful unfolds *)

  (** * 3. The action on morphisms an equivalence *)

  Definition yoneda_mor {a b : C} (f : hom a b) : NatTrans (yoneda_obj a) (yoneda_obj b)
    := yoneda_inv (yoneda_obj b) a f.

  Example yoneda_mor_component {a b : C} (f : hom a b) (x : C) (g : @hom C _ x a)
    : yoneda_mor f x g = cat_comp g f := idpath.

  Theorem yoneda_fully_faithful (a b : C) : IsEquiv (@yoneda_mor a b).
  Proof. exact (equiv_isequiv (yoneda_lemma (yoneda_obj b) a)^-1). Qed.

End Yoneda.
