(** Transformations and natural transformations of wild categories. A
    transformation from [F] to [G] is a family of morphisms
    [hom (F a) (G a)], subject to no law; transformations have
    identities, composites, and whiskerings by a map on either side,
    and one between [F] and [G] is one between [G] and [F] in the
    opposites. A transformation is 1-natural when every morphism of the
    source gives a naturality square, up to a 2-cell; both orientations
    of the square are stored, so that the opposite of the opposite is
    the transformation itself. The bundled [WildNatTrans] pairs a
    transformation with its naturality and is the hom-type of the
    functor categories of [WildFunctorCat].

    Composition is diagrammatic: [trans_comp alpha gamma] is [alpha]
    then [gamma], where Coq-HoTT writes [trans_comp gamma alpha], and
    the naturality square of [alpha] at [f] is
    [cat_comp (fmap F f) (alpha a') $== cat_comp (alpha a) (fmap G f)],
    the [Square] of [WildSquare] with [alpha a] on the left.

    Re-proved from Coq-HoTT WildCat.NatTrans ([Transformation],
    [trans_id], [trans_comp], [trans_prewhisker], [trans_postwhisker],
    [trans_op], [Is1Natural], [Build_Is1Natural], [is1natural_id],
    [is1natural_comp], [is1natural_prewhisker],
    [is1natural_postwhisker], [is1natural_homotopic], [is1natural_op],
    [NatTrans], [issig_NatTrans], [nattrans_id], [nattrans_comp],
    [nattrans_prewhisker], [nattrans_postwhisker], [nattrans_op]; the
    module names no author). The bundled record and its operations are
    [WildNatTrans] and [wild_nattrans_*], since section 7's [NatTrans]
    is the precategory notion.

    Contents:
    1. Transformations
    2. Naturality
    3. Natural transformations, bundled

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.WildCat.NatTrans (transformations,
    naturality, bundled natural transformations); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 375 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category WildCore WildOpposite.

Local Open Scope wild_scope.

(** * 1. Transformations *)

Definition Transformation {A : Type} {B : A -> Type} `{forall x, Hom (B x)}
  (F G : forall x : A, B x)
  := forall a : A, hom (F a) (G a).

Identity Coercion fun_trans : Transformation >-> Funclass.

Notation "F $=> G" := (Transformation F G) : wild_scope.

Definition trans_id {A B : Type} `{CatId B} (F : A -> B) : F $=> F
  := fun a => cat_id (F a).

(** [alpha] then [gamma]. *)
Definition trans_comp {A B : Type} `{CatComp B} {F G K : A -> B}
  (alpha : F $=> G) (gamma : G $=> K)
  : F $=> K
  := fun a => cat_comp (alpha a) (gamma a).

Definition trans_prewhisker {A B C : Type} `{Hom C} {F G : B -> C}
  (gamma : F $=> G) (K : A -> B)
  : F o K $=> G o K
  := fun a => gamma (K a).

Definition trans_postwhisker {A B C : Type} `{Hom B} `{Hom C} {F G : A -> B}
  (K : B -> C) `{!Is0Functor K} (gamma : F $=> G)
  : K o F $=> K o G
  := fun a => fmap K (gamma a).

(** A transformation reverses between the opposites. *)
Definition trans_op {A B : Type} `{Hom B} (F G : A -> B) (alpha : F $=> G)
  : @Transformation (wild_op A) (fun _ => wild_op B) _ G F
  := alpha.

Example trans_comp_id {A B : Type} `{CatComp B} `{!CatId B} (F : A -> B) (a : A)
  : trans_comp (trans_id F) (trans_id F) a = cat_comp (cat_id (F a)) (cat_id (F a))
  := idpath.

(** * 2. Naturality *)

Class Is1Natural {A B : Type} `{Hom A} `{Is1Cat B}
  (F : A -> B) `{!Is0Functor F} (G : A -> B) `{!Is0Functor G}
  (alpha : F $=> G) := Build_Is1Natural' {
  isnat : forall {a a' : A} (f : hom a a'),
    cat_comp (fmap F f) (alpha a') $== cat_comp (alpha a) (fmap G f) ;
  (** The transposed square, so that the opposite of the opposite is
      the transformation itself. *)
  isnat_tr : forall {a a' : A} (f : hom a a'),
    cat_comp (alpha a) (fmap G f) $== cat_comp (fmap F f) (alpha a') }.

Arguments Is1Natural {A B _ _ _ _ _ _} F {_} G {_} alpha.
Arguments isnat {A B _ _ _ _ _ _ F _ G _} alpha {_ a a'} f.
Arguments isnat_tr {A B _ _ _ _ _ _ F _ G _} alpha {_ a a'} f.

Definition Build_Is1Natural {A B : Type} `{Hom A} `{Is1Cat B}
  {F G : A -> B} `{!Is0Functor F, !Is0Functor G} (alpha : F $=> G)
  (h : forall (a a' : A) (f : hom a a'),
    cat_comp (fmap F f) (alpha a') $== cat_comp (alpha a) (fmap G f))
  : Is1Natural F G alpha
  := Build_Is1Natural' _ _ _ _ _ _ _ _ F _ G _ alpha h (fun a a' f => (h a a' f)^$).

Global Instance is1natural_id {A B : Type} `{Hom A} `{Is1Cat B}
  (F : A -> B) `{!Is0Functor F}
  : Is1Natural F F (trans_id F)
  := Build_Is1Natural _ (fun a b f => cat_idr _ $@ (cat_idl _)^$).

Global Instance is1natural_comp {A B : Type} `{Hom A} `{Is1Cat B}
  {F G K : A -> B} `{!Is0Functor F} `{!Is0Functor G} `{!Is0Functor K}
  (alpha : F $=> G) `{!Is1Natural F G alpha}
  (gamma : G $=> K) `{!Is1Natural G K gamma}
  : Is1Natural F K (trans_comp alpha gamma)
  := Build_Is1Natural _ (fun a b f =>
       cat_assoc _ _ _ $@ (isnat alpha f $@R gamma b) $@ cat_assoc_opp _ _ _
       $@ (alpha a $@L isnat gamma f) $@ cat_assoc _ _ _).

Global Instance is1natural_prewhisker {A B C : Type} {F G : B -> C} (K : A -> B)
  `{Hom A} `{Hom B} `{Is1Cat C} `{!Is0Functor F, !Is0Functor G, !Is0Functor K}
  (gamma : F $=> G) `{!Is1Natural F G gamma}
  : Is1Natural (F o K) (G o K) (trans_prewhisker gamma K)
  := Build_Is1Natural _ (fun x y f => isnat gamma (fmap K f)).

Global Instance is1natural_postwhisker {A B C : Type} {F G : A -> B} (K : B -> C)
  `{Hom A} `{Is1Cat B} `{Is1Cat C} `{!Is0Functor F, !Is0Functor G}
  `{!Is0Functor K, !Is1Functor K}
  (gamma : F $=> G) `{!Is1Natural F G gamma}
  : Is1Natural (K o F) (K o G) (trans_postwhisker K gamma)
  := Build_Is1Natural _ (fun x y f =>
       (fmap_comp K _ _)^$ $@ fmap2 K (isnat gamma f) $@ fmap_comp K _ _).

(** Naturality passes to a pointwise 2-cell-equal transformation. *)
Definition is1natural_homotopic {A B : Type} `{Hom A} `{Is1Cat B}
  {F : A -> B} `{!Is0Functor F} {G : A -> B} `{!Is0Functor G}
  {alpha : F $=> G} (gamma : F $=> G) `{!Is1Natural F G gamma}
  (p : forall a, alpha a $== gamma a)
  : Is1Natural F G alpha
  := Build_Is1Natural _ (fun a b f =>
       (fmap F f $@L p b) $@ isnat gamma f $@ ((p a)^$ $@R fmap G f)).

Global Instance is1natural_op {A B : Type} `{Hom A} `{Is1Cat B}
  (F : A -> B) `{!Is0Functor F} (G : A -> B) `{!Is0Functor G}
  (alpha : F $=> G) `{!Is1Natural F G alpha}
  : Is1Natural (G : wild_op A -> wild_op B) (F : wild_op A -> wild_op B) (trans_op F G alpha).
Proof.
  snapply Build_Is1Natural'.
  - intros a b f; exact (@isnat_tr A B _ _ _ _ _ _ F _ G _ alpha _ b a f).
  - intros a b f; exact (@isnat A B _ _ _ _ _ _ F _ G _ alpha _ b a f).
Defined. (* data: a wild-category structure or cell, computed with *)

(** * 3. Natural transformations, bundled *)

Record WildNatTrans {A B : Type} `{Hom A} `{Is1Cat B} {F G : A -> B}
  {ff : Is0Functor F} {fg : Is0Functor G} := {
  #[reversible=no]
  trans_nattrans :> F $=> G ;
  is1natural_nattrans :: Is1Natural F G trans_nattrans }.

Arguments WildNatTrans {A B _ _ _ _ _ _} F G {ff fg}.
Arguments Build_WildNatTrans {A B _ _ _ _ _ _ F G ff fg} trans_nattrans {_}.
Arguments trans_nattrans {A B _ _ _ _ _ _ F G ff fg} _ _.
Arguments is1natural_nattrans {A B _ _ _ _ _ _ F G ff fg} _.

Definition issig_WildNatTrans {A B : Type} `{Hom A} `{Is1Cat B} (F G : A -> B)
  `{!Is0Functor F, !Is0Functor G}
  : {alpha : F $=> G & Is1Natural F G alpha} <~> WildNatTrans F G
  := ltac:(issig).

Definition wild_nattrans_id {A B : Type} (F : A -> B)
  `{Hom A} `{Is1Cat B} `{!Is0Functor F}
  : WildNatTrans F F
  := Build_WildNatTrans (trans_id F).

(** [alpha] then [gamma]. *)
Definition wild_nattrans_comp {A B : Type} {F G K : A -> B}
  `{Hom A} `{Is1Cat B} `{!Is0Functor F, !Is0Functor G, !Is0Functor K}
  : WildNatTrans F G -> WildNatTrans G K -> WildNatTrans F K
  := fun alpha gamma => Build_WildNatTrans (trans_comp alpha gamma).

Definition wild_nattrans_prewhisker {A B C : Type} {F G : B -> C}
  `{Hom A} `{Hom B} `{Is1Cat C} `{!Is0Functor F, !Is0Functor G}
  (alpha : WildNatTrans F G) (K : A -> B) `{!Is0Functor K}
  : WildNatTrans (F o K) (G o K)
  := Build_WildNatTrans (trans_prewhisker alpha K).

Definition wild_nattrans_postwhisker {A B C : Type} {F G : A -> B} (K : B -> C)
  `{Hom A} `{Is1Cat B} `{Is1Cat C} `{!Is0Functor F, !Is0Functor G}
  `{!Is0Functor K, !Is1Functor K}
  : WildNatTrans F G -> WildNatTrans (K o F) (K o G)
  := fun alpha => Build_WildNatTrans (trans_postwhisker K alpha).

Definition wild_nattrans_op {A B : Type} `{Hom A} `{Is1Cat B}
  {F G : A -> B} `{!Is0Functor F, !Is0Functor G}
  : WildNatTrans F G
    -> @WildNatTrans (wild_op A) (wild_op B) _ _ _ _ _ _ G F _ _
  := fun alpha => Build_WildNatTrans (trans_op F G alpha).

Example wild_nattrans_comp_id {A B : Type} `{Hom A} `{Is1Cat B}
  (F : A -> B) `{!Is0Functor F} (a : A)
  : wild_nattrans_comp (wild_nattrans_id F) (wild_nattrans_id F) a
    = cat_comp (cat_id (F a)) (cat_id (F a))
  := idpath.
