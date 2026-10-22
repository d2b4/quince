(** Natural equivalences of wild categories, and pointed
    transformations. A natural equivalence is a family of equivalences
    whose underlying morphisms form a 1-natural transformation; one is
    built from a natural transformation whose components are
    equivalences. Natural equivalences have identities, composites,
    whiskerings, opposites and inverses, the inverse's naturality
    squares being those of [WildSquare] turned around. Composing three
    functors in either bracketing gives the same map but different
    functor instances, and the identities form a natural equivalence
    between them. A pointed transformation between basepoint-preserving
    functors into a 1-groupoid also matches their pointings.

    Composition is diagrammatic: [natequiv_compose alpha beta] is
    [alpha] then [beta], and [ptransformation_compose h k] is [h] then
    [k], as in Coq-HoTT for the latter.

    Re-proved from Coq-HoTT WildCat.NatTrans ([NatEquiv],
    [issig_NatEquiv], [nattrans_natequiv], [isnat_natequiv],
    [Build_NatEquiv'], [natequiv_id], [natequiv_compose],
    [natequiv_prewhisker], [natequiv_postwhisker], [natequiv_op],
    [natequiv_inverse], [natequiv_functor_assoc_ff_f],
    [PointedTransformation], [ptransformation_inverse],
    [ptransformation_compose]; the module names no author).
    [nattrans_natequiv] is [wild_nattrans_natequiv], beside
    [WildNatTrans].

    Contents:
    1. Natural equivalences
    2. Pointed transformations

    Layer: Categories.
    Dependencies: Categories Category, WildCore, WildBasepointFunctor,
    WildOpposite, WildGroupoid, WildEquiv, WildEquivFunctor,
    WildEquivInstances, WildSquare, WildNatTrans; HoTT Basics.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category WildCore WildBasepointFunctor WildOpposite
  WildGroupoid WildEquiv WildEquivFunctor WildEquivInstances WildSquare WildNatTrans.

Local Open Scope wild_scope.

(** * 1. Natural equivalences *)

Record NatEquiv {A B : Type} `{Hom A} `{HasEquivs B}
  {F G : A -> B} `{!Is0Functor F, !Is0Functor G} := {
  #[reversible=no]
  cat_equiv_natequiv :> forall a, F a $<~> G a ;
  is1natural_natequiv :: Is1Natural F G (fun a => cate_fun (cat_equiv_natequiv a)) }.

Arguments NatEquiv {A B _ _ _ _ _ _ _} F G {_ _}.
Arguments Build_NatEquiv {A B _ _ _ _ _ _ _} F G {_ _} cat_equiv_natequiv {_}.
Arguments cat_equiv_natequiv {A B _ _ _ _ _ _ _ F G _ _} _ _.
Arguments is1natural_natequiv {A B _ _ _ _ _ _ _ F G _ _} _.

Definition issig_NatEquiv {A B : Type} `{Hom A} `{HasEquivs B}
  (F G : A -> B) `{!Is0Functor F, !Is0Functor G}
  : {e : forall a, F a $<~> G a & Is1Natural F G (fun a => cate_fun (e a))}
    <~> NatEquiv F G
  := ltac:(issig).

Definition wild_nattrans_natequiv {A B : Type} `{Hom A} `{HasEquivs B}
  {F G : A -> B} `{!Is0Functor F, !Is0Functor G}
  (alpha : NatEquiv F G)
  : WildNatTrans F G
  := Build_WildNatTrans (fun a => cate_fun (alpha a)).

Coercion wild_nattrans_natequiv : NatEquiv >-> WildNatTrans.

Definition isnat_natequiv {A B : Type} `{Hom A} `{HasEquivs B}
  {F G : A -> B} `{!Is0Functor F, !Is0Functor G} (alpha : NatEquiv F G)
  {a a' : A} (f : hom a a')
  := isnat (wild_nattrans_natequiv alpha) f.

(** A natural transformation whose components are equivalences. *)
Definition Build_NatEquiv' {A B : Type} `{Hom A} `{HasEquivs B}
  {F G : A -> B} `{!Is0Functor F, !Is0Functor G}
  (alpha : WildNatTrans F G) {ie : forall a, CatIsEquiv (alpha a)}
  : NatEquiv F G.
Proof.
  snapply (Build_NatEquiv F G (fun a => Build_CatEquiv (alpha a) (fe := ie a))).
  snapply Build_Is1Natural'.
  - intros a a' f.
    exact ((fmap F f $@L cate_buildequiv_fun _) $@ isnat alpha f
             $@ ((cate_buildequiv_fun _)^$ $@R fmap G f)).
  - intros a a' f.
    exact ((cate_buildequiv_fun _ $@R fmap G f) $@ isnat_tr alpha f
             $@ (fmap F f $@L (cate_buildequiv_fun _)^$)).
Defined. (* data: a wild-category structure or cell, computed with *)

Definition natequiv_id {A B : Type} `{Hom A} `{HasEquivs B}
  {F : A -> B} `{!Is0Functor F}
  : NatEquiv F F
  := Build_NatEquiv' (wild_nattrans_id F).

(** [alpha] then [beta]. *)
Definition natequiv_compose {A B : Type} {F G K : A -> B} `{Hom A} `{HasEquivs B}
  `{!Is0Functor F, !Is0Functor G, !Is0Functor K}
  (alpha : NatEquiv F G) (beta : NatEquiv G K)
  : NatEquiv F K
  := Build_NatEquiv' (wild_nattrans_comp alpha beta).

Definition natequiv_prewhisker {A B C : Type} {H K : B -> C}
  `{Hom A} `{HasEquivs B} `{HasEquivs C} `{!Is0Functor H, !Is0Functor K}
  (alpha : NatEquiv H K) (F : A -> B) `{!Is0Functor F}
  : NatEquiv (H o F) (K o F)
  := Build_NatEquiv' (wild_nattrans_prewhisker alpha F).

Definition natequiv_postwhisker {A B C : Type} {F G : A -> B}
  `{Hom A} `{HasEquivs B} `{HasEquivs C} `{!Is0Functor F, !Is0Functor G}
  (K : B -> C) (alpha : NatEquiv F G) `{!Is0Functor K, !Is1Functor K}
  : NatEquiv (K o F) (K o G)
  := Build_NatEquiv' (wild_nattrans_postwhisker K alpha)
       (ie := fun a => iemap K (alpha a)).

Definition natequiv_op {A B : Type} `{Hom A} `{HasEquivs B}
  {F G : A -> B} `{!Is0Functor F, !Is0Functor G} (alpha : NatEquiv F G)
  : @NatEquiv (wild_op A) (wild_op B) _ _ _ _ _ _ _ G F _ _
  := @Build_NatEquiv (wild_op A) (wild_op B) _ _ _ _ _ _ _ G F _ _ alpha
       (is1natural_op F G (fun a => cate_fun (alpha a))).

(** The inverse, componentwise; its naturality squares are those of
    [alpha] turned around. *)
Definition natequiv_inverse {A B : Type} `{Hom A} `{HasEquivs B}
  {F G : A -> B} `{!Is0Functor F, !Is0Functor G} (alpha : NatEquiv F G)
  : NatEquiv G F.
Proof.
  snapply (Build_NatEquiv G F (fun a => (alpha a)^-1$)).
  snapply Build_Is1Natural'.
  - intros a a' f.
    exact (gpdhom_square (vinverse (alpha a) (alpha a') (isnat_natequiv alpha f))).
  - intros a a' f.
    exact (gpdhom_square (hinverse (alpha a) (alpha a')
             (isnat_tr (fun a => cate_fun (alpha a)) f))).
Defined. (* data: a wild-category structure or cell, computed with *)

(** [(F o G) o K] and [F o (G o K)] are the same map with different
    functor instances. *)
Definition natequiv_functor_assoc_ff_f {A B C D : Type}
  `{Hom A} `{HasEquivs B} `{HasEquivs C} `{HasEquivs D}
  (F : C -> D) (G : B -> C) (K : A -> B)
  `{!Is0Functor F, !Is0Functor G, !Is0Functor K}
  : NatEquiv ((F o G) o K) (F o (G o K)).
Proof.
  snapply (Build_NatEquiv _ _ (fun a => id_cate _)).
  snapply Build_Is1Natural.
  intros a b f.
  exact ((_ $@L id_cate_fun _) $@ cat_idr _ $@ (cat_idl _)^$ $@ ((id_cate_fun _)^$ $@R _)).
Defined. (* data: a wild-category structure or cell, computed with *)

Example natequiv_id_component {A B : Type} `{Hom A} `{HasEquivs B}
  (F : A -> B) `{!Is0Functor F} (a : A)
  : natequiv_id (F := F) a = Build_CatEquiv (cat_id (F a))
  := idpath.

(** * 2. Pointed transformations *)

Definition PointedTransformation {B C : Type} `{Is1Cat B} `{Is1Gpd C}
  `{IsPointed B} `{IsPointed C} (F G : BasepointPreservingFunctor B C)
  := {eta : F $=> G & eta (point _) $== bp_pointed F $@ (bp_pointed G)^$}.

Notation "F $=>* G" := (PointedTransformation F G) (at level 70) : wild_scope.

Definition ptransformation_inverse {B C : Type} `{Is1Cat B} `{Is1Gpd C}
  `{IsPointed B} `{IsPointed C} (F G : BasepointPreservingFunctor B C)
  : (F $=>* G) -> (G $=>* F).
Proof.
  intros [h p].
  exists (fun x => (h x)^$).
  exact (gpd_rev2 p $@ gpd_rev_pp _ _ $@ (gpd_rev_rev _ $@R _)).
Defined. (* data: a wild-category structure or cell, computed with *)

(** [h] then [k]. *)
Definition ptransformation_compose {B C : Type} `{Is1Cat B} `{Is1Gpd C}
  `{IsPointed B} `{IsPointed C} {F0 F1 F2 : BasepointPreservingFunctor B C}
  : (F0 $=>* F1) -> (F1 $=>* F2) -> (F0 $=>* F2).
Proof.
  intros [h0 p0] [h1 p1].
  exists (trans_comp h0 h1).
  exact ((p0 $@R _) $@ (_ $@L p1) $@ cat_assoc_opp _ _ _ $@ (_ $@L gpd_V_hh _ _)).
Defined. (* data: a wild-category structure or cell, computed with *)

Example ptransformation_compose_component {B C : Type} `{Is1Cat B} `{Is1Gpd C}
  `{IsPointed B} `{IsPointed C} {F0 F1 F2 : BasepointPreservingFunctor B C}
  (h : F0 $=>* F1) (k : F1 $=>* F2) (b : B)
  : (ptransformation_compose h k).1 b = cat_comp (h.1 b) (k.1 b)
  := idpath.
