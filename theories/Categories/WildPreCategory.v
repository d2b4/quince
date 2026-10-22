(** Precategories and wild 1-categories. A precategory is a strong wild
    1-category whose 2-cells are the paths of its hom-sets, with
    morphism extensionality; conversely a strong wild 1-category, over
    any 2-graph, whose hom-types are sets is a precategory, and so is a
    wild 1-category whose 2-cells are paths. The two passages agree on
    the operations, and under function extensionality the round trip
    returns the precategory's own laws. A functor of precategories is a
    0- and 1-functor for the path 2-cells, and the morphism of a path
    is the same in both settings. So section 7's results apply to the
    wild 1-categories with set-valued homs and path 2-cells, and the
    wild files are needed only for hom-types that are not sets.

    Original: Coq-HoTT has no statement relating WildCat to
    Categories; the inventory of its re-prove directories asked for
    both directions (docs/sources/coq-hott-inventory.md, "How WildCat
    relates to section 7").

    Contents:
    1. A precategory is a strong wild 1-category
    2. A strong wild 1-category with hom-sets is a precategory
    3. Functors

    Layer: Categories.
    Dependencies: Categories Category, Functor, WildCore, WildStrong,
    WildPaths; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor WildCore WildStrong WildPaths.

Local Open Scope wild_scope.

(** * 1. A precategory is a strong wild 1-category *)

Section FromPreCategory.

  Context {A : Type} `{IsPreCategory A}.

  Local Existing Instance is2graph_paths.

  Definition is1cat_strong_isprecategory : Is1Cat_Strong A.
  Proof.
    snapply Build_Is1Cat_Strong.
    - intros a b; exact (catid_paths (hom a b)).
    - intros a b; exact (catcomp_paths (hom a b)).
    - intros a b; exact (is0gpd_paths (hom a b)).
    - intros a b c g; exact (is0functor_postcomp_paths A a b c g).
    - intros a b c f; exact (is0functor_precomp_paths A a b c f).
    - intros a b c d f g h; exact (assoc f g h).
    - intros a b c d f g h; exact (assoc' f g h).
    - intros a b f; exact (id_left f).
    - intros a b f; exact (id_right f).
  Defined. (* data: a wild-category structure or cell, computed with *)

  Local Existing Instance is1cat_strong_isprecategory.

  Definition is1cat_isprecategory : Is1Cat A := is1cat_is1cat_strong A.

  Local Existing Instance is1cat_isprecategory.

  Definition hasmorext_isprecategory : HasMorExt A.
  Proof.
    intros a b f g.
    exact (isequiv_homotopic idmap (fun p => (hom_path_paths p)^)).
  Defined. (* data: a wild-category structure or cell, computed with *)

  (** The 2-cells of a precategory are paths. *)
  Example gpdhom_isprecategory {a b : A} (f g : hom a b) : (f $== g) = (f = g)
    := idpath.

  (** The morphism of a path is section 7's [idtomor]. *)
  Definition idtomor_hom_path {a b : A} (p : a = b) : idtomor p = Hom_path p
    := match p with idpath => idpath end.

End FromPreCategory.

Definition is1cat_strong_precategory (C : PreCategory)
  : @Is1Cat_Strong C _ (is2graph_paths C) _ _
  := is1cat_strong_isprecategory.

Definition hasmorext_precategory (C : PreCategory)
  : @HasMorExt C _ (is2graph_paths C) _ _ is1cat_isprecategory
  := hasmorext_isprecategory.

(** * 2. A strong wild 1-category with hom-sets is a precategory *)

Definition isprecategory_is1cat_strong (A : Type) `{Is1Cat_Strong A}
  (hs : forall a b : A, IsHSet (hom a b))
  : IsPreCategory A.
Proof.
  snapply Build_IsPreCategory.
  - exact hs.
  - intros a b f; exact (cat_idl_strong f).
  - intros a b f; exact (cat_idr_strong f).
  - intros a b c d f g h; exact (cat_assoc_strong f g h).
Defined. (* data: a wild-category structure or cell, computed with *)

Definition precategory_is1cat_strong (A : Type) `{Is1Cat_Strong A}
  (hs : forall a b : A, IsHSet (hom a b))
  : PreCategory
  := Build_PreCategory A _ _ _ (isprecategory_is1cat_strong A hs).

(** A wild 1-category whose 2-cells are paths has its laws as paths. *)
Definition isprecategory_is1cat_paths (A : Type) `{Hom A} `{!CatId A, !CatComp A}
  `{!@Is1Cat A _ (is2graph_paths A) _ _}
  (hs : forall a b : A, IsHSet (hom a b))
  : IsPreCategory A.
Proof.
  pose (is2graph_paths A).
  snapply Build_IsPreCategory.
  - exact hs.
  - intros a b f; exact (cat_idl f).
  - intros a b f; exact (cat_idr f).
  - intros a b c d f g h; exact (cat_assoc f g h).
Defined. (* data: a wild-category structure or cell, computed with *)

Example precategory_is1cat_strong_hom (A : Type) `{Is1Cat_Strong A}
  (hs : forall a b : A, IsHSet (hom a b)) (a b : A)
  : @hom (precategory_is1cat_strong A hs) _ a b = hom a b
  := idpath.

(** The round trip returns the precategory's laws. *)
Definition isprecategory_is1cat_strong_precategory `{Funext} (C : PreCategory)
  : @isprecategory_is1cat_strong C _ (is2graph_paths C) _ _
      (is1cat_strong_precategory C) (fun a b => cat_homsets a b)
    = cat_is_precategory C
  := path_ishprop _ _.

(** * 3. Functors *)

Section Functors.

  Context {C D : PreCategory} (F : Functor C D).

  Local Existing Instances is2graph_paths is1cat_isprecategory.

  Global Instance is0functor_functor : Is0Functor (fobj F)
    := fun a b f => fmor F f.

  Global Instance is1functor_functor : Is1Functor (fobj F).
  Proof.
    snapply Build_Is1Functor.
    - intros a b f g p; exact (ap (fmor F) p).
    - intro a; exact (fmor_id F a).
    - intros a b c f g; exact (fmor_comp F f g).
  Defined. (* data: a wild-category structure or cell, computed with *)

  Example fmap_functor {a b : C} (f : hom a b) : fmap (fobj F) f = fmor F f
    := idpath.

End Functors.
