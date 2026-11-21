(** The precategory of strict groupoids: the full sub-precategory of
    precategories that are groupoids and strict, with functors as
    morphisms. A map of 1-types gives a functor between their groupoid
    precategories, acting on morphisms by [ap]; between sets it is a
    morphism of this precategory.

    Re-proved from Coq-HoTT Categories.CategoryOfGroupoids
    ([groupoid_cat]); Jason Gross. Coq-HoTT's [sub_pre_cat] is
    [CatPrecategory.cat_precategory]. The functor of a map,
    [functor_groupoid_map], is added.

    Contents:
    1. The precategory of strict groupoids
    2. The functor of a map

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.Categories.CategoryOfGroupoids; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 24 upstream lines; reproved.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor SectionCategory StrictCategory
  CatPrecategory GroupoidCategory.

(** * 1. The precategory of strict groupoids *)

Definition groupoid_cat `{Funext} : PreCategory
  := cat_precategory (fun C => (IsGroupoid C * IsStrictCategory C)%type)
       (fun C D _ hD => @ishset_functor _ C D (snd hD)).

Example groupoid_cat_hom `{Funext} (C D : groupoid_cat) : hom C D = Functor C.1 D.1 := idpath.

(** * 2. The functor of a map *)

Definition functor_groupoid_map {X Y : Type} `{IsTrunc 1 X} `{IsTrunc 1 Y} (f : X -> Y)
  : Functor (groupoid_precategory X) (groupoid_precategory Y).
Proof.
  snapply (Build_Functor (groupoid_precategory X) (groupoid_precategory Y) f
             (fun a b (p : a = b) => (ap f p : @hom (groupoid_precategory Y) _ (f a) (f b)))).
  - intro a. reflexivity.
  - intros a b c p q. exact (ap_pp f p q).
Defined. (* data: its value is computed with *)

Example functor_groupoid_map_fmor {X Y : Type} `{IsTrunc 1 X} `{IsTrunc 1 Y} (f : X -> Y)
  (a b : X) (p : a = b)
  : @fmor _ _ (functor_groupoid_map f) a b p = ap f p := idpath.

(** The groupoid precategory of a set is an object of [groupoid_cat],
    and a map of sets a morphism. *)
Definition groupoid_cat_of_set `{Funext} (X : Type) `{IsHSet X} : groupoid_cat
  := (groupoid_precategory X; (isgroupoid_groupoid_precategory X, isstrict_groupoid X)).

Definition groupoid_cat_map `{Funext} {X Y : Type} `{IsHSet X} `{IsHSet Y} (f : X -> Y)
  : hom (groupoid_cat_of_set X) (groupoid_cat_of_set Y)
  := functor_groupoid_map f.

Example groupoid_cat_map_fobj `{Funext} {X Y : Type} `{IsHSet X} `{IsHSet Y} (f : X -> Y) (x : X)
  : fobj (groupoid_cat_map f) x = f x := idpath.
