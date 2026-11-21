(** Bifunctors of wild categories. A 0-bifunctor [F : A -> B -> C] is
    a 0-functor on [A * B] together with 0-functors in each variable; a
    1-bifunctor makes all three 1-functors and relates the action on a
    pair of morphisms to the two composites of the actions in each
    variable. The class stores this redundant data so that each way of
    building a bifunctor gives the actions one expects; two constructors
    build it from the functor on the product, or from functors in each
    variable and the square they commute. The actions on morphisms
    ([fmap10], [fmap01], [fmap11]) and on 2-cells, the laws for
    identities and composites, equivalences sent to equivalences, and
    squares sent to squares.

    Composition is diagrammatic, and a statement's name reads its
    composite in that order: [fmap11_is_fmap10_fmap01 F f g] says that
    [fmap11 F f g] is [fmap10 F f b0] then [fmap01 F a1 g], which is
    Coq-HoTT's [fmap11_is_fmap01_fmap10]; the two fields swap names.
    [bifunctor_coh] goes from the first composite to the second.

    Re-proved from Coq-HoTT WildCat.Bifunctor ([Is0Bifunctor],
    [Build_Is0Bifunctor'], [Build_Is0Bifunctor''], [fmap10], [fmap01],
    [fmap11], [Is1Bifunctor], [Build_Is1Bifunctor'],
    [Build_Is1Bifunctor''], [bifunctor_coh], [fmap02], [fmap12],
    [fmap20], [fmap21], [fmap22], [fmap01_id], [fmap10_id],
    [fmap11_id], [fmap01_is_fmap11], [fmap10_is_fmap11], [fmap01_comp],
    [fmap10_comp], [fmap11_comp], [iemap10], [iemap01], [iemap11],
    [emap10], [emap01], [emap11], [fmap11_square], [fmap01_square],
    [fmap10_square]; the module names no author). Flipping and
    composing bifunctors are in [WildBifunctorCompose].

    Contents:
    1. Bifunctors and their actions on morphisms
    2. Actions on 2-cells, identities and composites
    3. Equivalences and squares

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.WildCat.Bifunctor (bifunctors, their
    actions and laws, equivalences and squares); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 502 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category WildCore WildEquiv WildEquivFunctor
  WildEquivInstances WildProd WildSquare.

Local Open Scope wild_scope.

(** * 1. Bifunctors and their actions on morphisms *)

Class Is0Bifunctor {A B C : Type} `{Hom A} `{Hom B} `{Hom C} (F : A -> B -> C) := {
  is0functor_bifunctor_uncurried :: Is0Functor (uncurry F) ;
  is0functor01_bifunctor :: forall a, Is0Functor (F a) ;
  is0functor10_bifunctor :: forall b, Is0Functor (flip F b) }.

Arguments Is0Bifunctor {A B C _ _ _} F.
Arguments is0functor_bifunctor_uncurried {A B C _ _ _} F {_}.
Arguments is0functor01_bifunctor {A B C _ _ _} F {_} a.
Arguments is0functor10_bifunctor {A B C _ _ _} F {_} b.

(** From the functor on the product. *)
Definition Build_Is0Bifunctor' {A B C : Type} `{Hom A} `{!CatId A} `{Hom B} `{!CatId B}
  `{Hom C} (F : A -> B -> C) `{!Is0Functor (uncurry F)}
  : Is0Bifunctor F
  := Build_Is0Bifunctor A B C _ _ _ F _
       (is0functor_functor_uncurried01 (uncurry F))
       (is0functor_functor_uncurried10 (uncurry F)).

(** From the functors in each variable, the functor on the product
    going first in the second variable. *)
Definition Build_Is0Bifunctor'' {A B C : Type} `{Hom A} `{Hom B} `{Hom C} `{!CatComp C}
  (F : A -> B -> C)
  `{f01 : !forall a, Is0Functor (F a)} `{f10 : !forall b, Is0Functor (flip F b)}
  : Is0Bifunctor F
  := Build_Is0Bifunctor A B C _ _ _ F
       (is0functor_prod_is0functor (uncurry F)) f01 f10.

(** The action in the first variable. *)
Definition fmap10 {A B C : Type} `{Hom A} `{Hom B} `{Hom C}
  (F : A -> B -> C) `{!Is0Bifunctor F} {a0 a1 : A} (f : hom a0 a1) (b : B)
  : hom (F a0 b) (F a1 b)
  := fmap (flip F b) f.

(** The action in the second variable. *)
Definition fmap01 {A B C : Type} `{Hom A} `{Hom B} `{Hom C}
  (F : A -> B -> C) `{!Is0Bifunctor F} (a : A) {b0 b1 : B} (g : hom b0 b1)
  : hom (F a b0) (F a b1)
  := fmap (F a) g.

(** The action on a pair. *)
Definition fmap11 {A B C : Type} `{Hom A} `{Hom B} `{Hom C}
  (F : A -> B -> C) `{!Is0Bifunctor F} {a0 a1 : A} (f : hom a0 a1)
  {b0 b1 : B} (g : hom b0 b1)
  : hom (F a0 b0) (F a1 b1)
  := fmap_pair (uncurry F) f g.

Class Is1Bifunctor {A B C : Type} `{Is1Cat A} `{Is1Cat B} `{Is1Cat C}
  (F : A -> B -> C) `{!Is0Bifunctor F} := {
  is1functor_bifunctor_uncurried :: Is1Functor (uncurry F) ;
  is1functor01_bifunctor :: forall a, Is1Functor (F a) ;
  is1functor10_bifunctor :: forall b, Is1Functor (flip F b) ;
  fmap11_is_fmap10_fmap01 : forall {a0 a1 : A} (f : hom a0 a1) {b0 b1 : B} (g : hom b0 b1),
    fmap11 F f g $== cat_comp (fmap10 F f b0) (fmap01 F a1 g) ;
  fmap11_is_fmap01_fmap10 : forall {a0 a1 : A} (f : hom a0 a1) {b0 b1 : B} (g : hom b0 b1),
    fmap11 F f g $== cat_comp (fmap01 F a0 g) (fmap10 F f b1) }.

Arguments Is1Bifunctor {A B C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} F {_}.
Arguments is1functor_bifunctor_uncurried {A B C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} F {_ _}.
Arguments is1functor01_bifunctor {A B C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} F {_ _} a.
Arguments is1functor10_bifunctor {A B C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} F {_ _} b.
Arguments fmap11_is_fmap10_fmap01 {A B C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} F {_ _ a0 a1} f {b0 b1} g.
Arguments fmap11_is_fmap01_fmap10 {A B C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} F {_ _ a0 a1} f {b0 b1} g.

(** From the 1-functor on the product. *)
Definition Build_Is1Bifunctor' {A B C : Type} `{Is1Cat A} `{Is1Cat B} `{Is1Cat C}
  (F : A -> B -> C) `{!Is0Functor (uncurry F), !Is1Functor (uncurry F)}
  : @Is1Bifunctor A B C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F (Build_Is0Bifunctor' F).
Proof.
  snapply Build_Is1Bifunctor.
  - exact _.
  - exact (is1functor_functor_uncurried01 (uncurry F)).
  - exact (is1functor_functor_uncurried10 (uncurry F)).
  - intros a0 a1 f b0 b1 g.
    exact ((fmap2_pair (uncurry F) (cat_idr f) (cat_idl g))^$
             $@ fmap_pair_comp (uncurry F) f (cat_id b0) (cat_id a1) g).
  - intros a0 a1 f b0 b1 g.
    exact ((fmap2_pair (uncurry F) (cat_idl f) (cat_idr g))^$
             $@ fmap_pair_comp (uncurry F) (cat_id a0) g f (cat_id b1)).
Defined. (* data: a wild-category structure or cell, computed with *)

(** From the 1-functors in each variable and the square they commute. *)
Definition Build_Is1Bifunctor'' {A B C : Type} `{Is1Cat A} `{Is1Cat B} `{Is1Cat C}
  (F : A -> B -> C)
  `{f01 : !forall a, Is0Functor (F a)} `{f10 : !forall b, Is0Functor (flip F b)}
  `{!forall a, Is1Functor (F a)} `{!forall b, Is1Functor (flip F b)}
  (coh : forall (a0 a1 : A) (f : hom a0 a1) (b0 b1 : B) (g : hom b0 b1),
    cat_comp (fmap (flip F b0) f) (fmap (F a1) g)
    $== cat_comp (fmap (F a0) g) (fmap (flip F b1) f))
  : @Is1Bifunctor A B C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F (Build_Is0Bifunctor'' F).
Proof.
  snapply Build_Is1Bifunctor.
  - exact (is1functor_prod_is1functor (uncurry F) coh).
  - exact _.
  - exact _.
  - intros a0 a1 f b0 b1 g; exact (coh a0 a1 f b0 b1 g)^$.
  - intros a0 a1 f b0 b1 g; exact (cat_id _).
Defined. (* data: a wild-category structure or cell, computed with *)

Example fmap11_pair {A B : Type} `{Hom A} `{Hom B} `{!CatId A} `{!CatId B}
  {a0 a1 : A} (f : hom a0 a1) {b0 b1 : B} (g : hom b0 b1)
  : @fmap11 A B (A * B) _ _ _ pair (Build_Is0Bifunctor' pair) a0 a1 f b0 b1 g = (f, g)
  := idpath.

(** * 2. Actions on 2-cells, identities and composites *)

Section BifunctorLaws.

  Context {A B C : Type} `{Is1Cat A} `{Is1Cat B} `{Is1Cat C}
    (F : A -> B -> C) `{!Is0Bifunctor F, !Is1Bifunctor F}.

  Definition bifunctor_coh {a0 a1 : A} (f : hom a0 a1) {b0 b1 : B} (g : hom b0 b1)
    : cat_comp (fmap10 F f b0) (fmap01 F a1 g) $== cat_comp (fmap01 F a0 g) (fmap10 F f b1)
    := (fmap11_is_fmap10_fmap01 F f g)^$ $@ fmap11_is_fmap01_fmap10 F f g.

  Definition fmap02 (a : A) {b0 b1 : B} {g g' : hom b0 b1} (q : g $== g')
    : fmap01 F a g $== fmap01 F a g'
    := fmap2 (F a) q.

  Definition fmap12 {a0 a1 : A} (f : hom a0 a1) {b0 b1 : B} {g g' : hom b0 b1} (q : g $== g')
    : fmap11 F f g $== fmap11 F f g'
    := fmap2_pair (uncurry F) (cat_id f) q.

  Definition fmap20 {a0 a1 : A} {f f' : hom a0 a1} (p : f $== f') (b : B)
    : fmap10 F f b $== fmap10 F f' b
    := fmap2 (flip F b) p.

  Definition fmap21 {a0 a1 : A} {f f' : hom a0 a1} (p : f $== f') {b0 b1 : B} (g : hom b0 b1)
    : fmap11 F f g $== fmap11 F f' g
    := fmap2_pair (uncurry F) p (cat_id g).

  Definition fmap22 {a0 a1 : A} {f f' : hom a0 a1} (p : f $== f')
    {b0 b1 : B} {g g' : hom b0 b1} (q : g $== g')
    : fmap11 F f g $== fmap11 F f' g'
    := fmap2_pair (uncurry F) p q.

  Definition fmap01_id (a : A) (b : B) : fmap01 F a (cat_id b) $== cat_id (F a b)
    := fmap_id (F a) b.

  Definition fmap10_id (a : A) (b : B) : fmap10 F (cat_id a) b $== cat_id (F a b)
    := fmap_id (flip F b) a.

  Definition fmap11_id (a : A) (b : B) : fmap11 F (cat_id a) (cat_id b) $== cat_id (F a b)
    := fmap_id (uncurry F) (a, b).

  (** [fmap11] with the identity on the left is [fmap01]. *)
  Definition fmap01_is_fmap11 (a : A) {b0 b1 : B} (g : hom b0 b1)
    : fmap11 F (cat_id a) g $== fmap01 F a g
    := fmap11_is_fmap10_fmap01 F _ _ $@ (fmap10_id _ _ $@R _) $@ cat_idl _.

  (** [fmap11] with the identity on the right is [fmap10]. *)
  Definition fmap10_is_fmap11 {a0 a1 : A} (f : hom a0 a1) (b : B)
    : fmap11 F f (cat_id b) $== fmap10 F f b
    := fmap11_is_fmap10_fmap01 F _ _ $@ (_ $@L fmap01_id _ _) $@ cat_idr _.

  Definition fmap01_comp (a : A) {b0 b1 b2 : B} (f : hom b0 b1) (g : hom b1 b2)
    : fmap01 F a (cat_comp f g) $== cat_comp (fmap01 F a f) (fmap01 F a g)
    := fmap_comp (F a) f g.

  Definition fmap10_comp {a0 a1 a2 : A} (f : hom a0 a1) (g : hom a1 a2) (b : B)
    : fmap10 F (cat_comp f g) b $== cat_comp (fmap10 F f b) (fmap10 F g b)
    := fmap_comp (flip F b) f g.

  Definition fmap11_comp {a0 a1 a2 : A} (f : hom a0 a1) (g : hom a1 a2)
    {b0 b1 b2 : B} (h : hom b0 b1) (k : hom b1 b2)
    : fmap11 F (cat_comp f g) (cat_comp h k) $== cat_comp (fmap11 F f h) (fmap11 F g k)
    := fmap_pair_comp (uncurry F) f h g k.

End BifunctorLaws.

(** * 3. Equivalences and squares *)

Global Instance iemap10 {A B C : Type} `{HasEquivs A} `{Is1Cat B} `{HasEquivs C}
  (F : A -> B -> C) `{!Is0Bifunctor F, !Is1Bifunctor F}
  {a0 a1 : A} (f : a0 $<~> a1) (b : B)
  : CatIsEquiv (fmap10 F (cate_fun f) b)
  := iemap (flip F b) f.

Global Instance iemap01 {A B C : Type} `{Is1Cat A} `{HasEquivs B} `{HasEquivs C}
  (F : A -> B -> C) `{!Is0Bifunctor F, !Is1Bifunctor F}
  (a : A) {b0 b1 : B} (g : b0 $<~> b1)
  : CatIsEquiv (fmap01 F a (cate_fun g))
  := iemap (F a) g.

Global Instance iemap11 {A B C : Type} `{HasEquivs A} `{HasEquivs B} `{HasEquivs C}
  (F : A -> B -> C) `{!Is0Bifunctor F, !Is1Bifunctor F}
  {a0 a1 : A} (f : a0 $<~> a1) {b0 b1 : B} (g : b0 $<~> b1)
  : CatIsEquiv (fmap11 F (cate_fun f) (cate_fun g))
  := iemap (uncurry F) (a := (a0, b0)) (b := (a1, b1))
       ((f, g) : @CatEquiv (A * B) _ _ _ _ _ _ (a0, b0) (a1, b1)).

Definition emap10 {A B C : Type} `{HasEquivs A} `{Is1Cat B} `{HasEquivs C}
  (F : A -> B -> C) `{!Is0Bifunctor F, !Is1Bifunctor F}
  {a0 a1 : A} (f : a0 $<~> a1) (b : B)
  : F a0 b $<~> F a1 b
  := Build_CatEquiv (fmap10 F (cate_fun f) b).

Definition emap01 {A B C : Type} `{Is1Cat A} `{HasEquivs B} `{HasEquivs C}
  (F : A -> B -> C) `{!Is0Bifunctor F, !Is1Bifunctor F}
  (a : A) {b0 b1 : B} (g : b0 $<~> b1)
  : F a b0 $<~> F a b1
  := Build_CatEquiv (fmap01 F a (cate_fun g)).

Definition emap11 {A B C : Type} `{HasEquivs A} `{HasEquivs B} `{HasEquivs C}
  (F : A -> B -> C) `{!Is0Bifunctor F, !Is1Bifunctor F}
  {a0 a1 : A} (f : a0 $<~> a1) {b0 b1 : B} (g : b0 $<~> b1)
  : F a0 b0 $<~> F a1 b1
  := Build_CatEquiv (fmap11 F (cate_fun f) (cate_fun g)).

Section BifunctorSquares.

  Context {A B C : Type} `{Is1Cat A} `{Is1Cat B} `{Is1Cat C}
    (F : A -> B -> C) `{!Is0Bifunctor F, !Is1Bifunctor F}.

  Definition fmap11_square {a00 a20 a02 a22 : A} {f10 : hom a00 a20} {f12 : hom a02 a22}
    {f01 : hom a00 a02} {f21 : hom a20 a22}
    {b00 b20 b02 b22 : B} {g10 : hom b00 b20} {g12 : hom b02 b22}
    {g01 : hom b00 b02} {g21 : hom b20 b22}
    (p : Square f01 f21 f10 f12) (q : Square g01 g21 g10 g12)
    : Square (fmap11 F f01 g01) (fmap11 F f21 g21) (fmap11 F f10 g10) (fmap11 F f12 g12)
    := (fmap11_comp F _ _ _ _)^$ $@ fmap22 F (gpdhom_square p) (gpdhom_square q)
         $@ fmap11_comp F _ _ _ _.

  Definition fmap01_square {a : A} {b00 b20 b02 b22 : B} {g10 : hom b00 b20}
    {g12 : hom b02 b22} {g01 : hom b00 b02} {g21 : hom b20 b22}
    (q : Square g01 g21 g10 g12)
    : Square (fmap01 F a g01) (fmap01 F a g21) (fmap01 F a g10) (fmap01 F a g12)
    := (fmap01_comp F _ _ _)^$ $@ fmap02 F a (gpdhom_square q) $@ fmap01_comp F _ _ _.

  Definition fmap10_square {a00 a20 a02 a22 : A} {f10 : hom a00 a20} {f12 : hom a02 a22}
    {f01 : hom a00 a02} {f21 : hom a20 a22} {b : B} (p : Square f01 f21 f10 f12)
    : Square (fmap10 F f01 b) (fmap10 F f21 b) (fmap10 F f10 b) (fmap10 F f12 b)
    := (fmap10_comp F _ _ _)^$ $@ fmap20 F (gpdhom_square p) _ $@ fmap10_comp F _ _ _.

End BifunctorSquares.
