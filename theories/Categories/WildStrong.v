(** Strong wild 1-categories, whose unit and associativity laws hold
    as paths, and morphism extensionality, which says that paths of
    morphisms are their 2-cells. A strong wild 1-category is a wild
    1-category, its 2-cells the paths' images under [Hom_path]; a wild
    1-category with morphism extensionality is strong.

    Re-proved from Coq-HoTT WildCat.Core ([Is1Cat_Strong],
    [is1cat_is1cat_strong], [HasMorExt], [path_hom],
    [is1cat_strong_hasmorext]; the module names no author). Coq-HoTT's
    [path_hom] is [path_mor] here. The rest of the module is in
    [WildCore], [WildGroupoid], [WildInitialTerminal] and
    [WildBasepointFunctor].

    Contents:
    1. Strong 1-categories
    2. Morphism extensionality

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.WildCat.Core (strong 1-categories,
    morphism extensionality); commit fd312335d7949eb2b29aa33ad8552d5f49018a32;
    723 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category WildCore.

Local Open Scope wild_scope.

(** * 1. Strong 1-categories *)


(** The laws hold as paths. *)
Class Is1Cat_Strong (A : Type) `{Hom A} `{!Is2Graph A, !CatId A, !CatComp A} := {
  is1cat_hom_id_strong : forall a b : A, CatId (hom a b) ;
  is1cat_hom_comp_strong : forall a b : A, CatComp (hom a b) ;
  is0gpd_hom_strong : forall a b : A, Is0Gpd (hom a b) ;
  is0functor_postcomp_strong : forall (a b c : A) (g : hom b c), Is0Functor (cat_postcomp a g) ;
  is0functor_precomp_strong : forall (a b c : A) (f : hom a b), Is0Functor (cat_precomp c f) ;
  cat_assoc_strong : forall (a b c d : A) (f : hom a b) (g : hom b c) (h : hom c d),
    cat_comp f (cat_comp g h) = cat_comp (cat_comp f g) h ;
  cat_assoc_opp_strong : forall (a b c d : A) (f : hom a b) (g : hom b c) (h : hom c d),
    cat_comp (cat_comp f g) h = cat_comp f (cat_comp g h) ;
  cat_idl_strong : forall (a b : A) (f : hom a b), cat_comp (cat_id a) f = f ;
  cat_idr_strong : forall (a b : A) (f : hom a b), cat_comp f (cat_id b) = f }.

Arguments cat_assoc_strong {A _ _ _ _ _ a b c d} f g h.
Arguments cat_assoc_opp_strong {A _ _ _ _ _ a b c d} f g h.
Arguments cat_idl_strong {A _ _ _ _ _ a b} f.
Arguments cat_idr_strong {A _ _ _ _ _ a b} f.

Definition is1cat_is1cat_strong (A : Type) `{Is1Cat_Strong A} : Is1Cat A.
Proof.
  pose proof is1cat_hom_id_strong as hid.
  srapply Build_Is1Cat.
  - exact is1cat_hom_id_strong.
  - exact is1cat_hom_comp_strong.
  - exact is0gpd_hom_strong.
  - exact is0functor_postcomp_strong.
  - exact is0functor_precomp_strong.
  - intros; apply Hom_path, cat_assoc_strong.
  - intros; apply Hom_path, cat_assoc_opp_strong.
  - intros; apply Hom_path, cat_idl_strong.
  - intros; apply Hom_path, cat_idr_strong.
Defined. (* data: a wild-category structure or cell, computed with *)

#[export] Hint Immediate is1cat_is1cat_strong : typeclass_instances.

(** * 2. Morphism extensionality *)

(** Morphism extensionality: on every hom-type, [Hom_path] is an
    equivalence. *)
Class HasMorExt (A : Type) `{Is1Cat A}
  := isequiv_hom_path :: forall (a b : A) (f g : hom a b),
       IsEquiv (@Hom_path _ _ _ f g).

Definition path_mor {A : Type} `{HasMorExt A} {a b : A} {f g : hom a b} (p : f $== g)
  : f = g
  := (@Hom_path _ _ _ f g)^-1 p.

Global Instance is1cat_strong_hasmorext {A : Type} `{HasMorExt A} : Is1Cat_Strong A.
Proof.
  srapply Build_Is1Cat_Strong; try exact _; intros; apply path_mor.
  - apply cat_assoc.
  - apply cat_assoc_opp.
  - apply cat_idl.
  - apply cat_idr.
Defined. (* data: a wild-category structure or cell, computed with *)
