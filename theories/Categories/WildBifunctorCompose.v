(** Operations on bifunctors of wild categories. Flipping the variables
    of a bifunctor gives a bifunctor. A bifunctor composes with a functor
    after it, and with a functor before each variable; two bifunctors
    nest into a functor of three variables, bracketed either way. A
    transformation between bifunctors is natural once it is natural in
    each variable, and it flips with them. A bifunctor is one between
    the opposites.

    Composition is diagrammatic, as in [WildBifunctor], so flipping a
    bifunctor exchanges [fmap11_is_fmap10_fmap01] and
    [fmap11_is_fmap01_fmap10], and so does passing to the opposites.

    Re-proved from Coq-HoTT WildCat.Bifunctor ([is0bifunctor_flip],
    [is1bifunctor_flip], [is0bifunctor_postcompose],
    [is1bifunctor_postcompose], [is0bifunctor_precompose],
    [is1bifunctor_precompose], [is0functor_uncurry_uncurry_left],
    [is1functor_uncurry_uncurry_left], [is0functor_uncurry_uncurry_right],
    [is1functor_uncurry_uncurry_right], [is1natural_uncurry],
    [nattrans_flip], [is0bifunctor_op], [is1bifunctor_op],
    [is0bifunctor_op'], [is1bifunctor_op']; the module names no
    author). [nattrans_flip] is [wild_nattrans_flip], beside
    [WildNatTrans]; [is0bifunctor_op'] and [is1bifunctor_op'] are
    definitions, as [is0functor_op'] is in [WildOpposite].

    Contents:
    1. Flipping
    2. Composites with functors and with bifunctors
    3. Natural transformations between bifunctors
    4. Opposites

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.WildCat.Bifunctor (flipping, composites,
    natural transformations, opposites); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 502 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category WildCore WildOpposite WildProd
  WildSquare WildNatTrans WildBifunctor.

Local Open Scope wild_scope.

(** * 1. Flipping *)

Definition is0bifunctor_flip {A B C : Type} `{Hom A} `{Hom B} `{Hom C}
  (F : A -> B -> C) `{!Is0Bifunctor F}
  : Is0Bifunctor (flip F)
  := Build_Is0Bifunctor B A C _ _ _ (flip F)
       (is0functor_compose (equiv_prod_symm B A) (uncurry F))
       (fun b => is0functor10_bifunctor F b) (fun a => is0functor01_bifunctor F a).

#[export] Hint Immediate is0bifunctor_flip : typeclass_instances.

Definition is1bifunctor_flip {A B C : Type} `{Is1Cat A} `{Is1Cat B} `{Is1Cat C}
  (F : A -> B -> C) `{!Is0Bifunctor F, !Is1Bifunctor F}
  : Is1Bifunctor (flip F).
Proof.
  snapply Build_Is1Bifunctor.
  - exact (is1functor_compose (equiv_prod_symm B A) (uncurry F)).
  - exact (is1functor10_bifunctor F).
  - exact (is1functor01_bifunctor F).
  - intros b0 b1 g a0 a1 f; exact (fmap11_is_fmap01_fmap10 F f g).
  - intros b0 b1 g a0 a1 f; exact (fmap11_is_fmap10_fmap01 F f g).
Defined. (* data: a wild-category structure or cell, computed with *)

#[export] Hint Immediate is1bifunctor_flip : typeclass_instances.

Example fmap11_flip {A B C : Type} `{Hom A} `{Hom B} `{Hom C}
  (F : A -> B -> C) `{!Is0Bifunctor F} {a0 a1 : A} (f : hom a0 a1) {b0 b1 : B} (g : hom b0 b1)
  : fmap11 (flip F) g f = fmap11 F f g
  := idpath.

(** * 2. Composites with functors and with bifunctors *)

Global Instance is0bifunctor_postcompose {A B C D : Type} `{Hom A} `{Hom B} `{Hom C} `{Hom D}
  (F : A -> B -> C) `{!Is0Bifunctor F} (G : C -> D) `{!Is0Functor G}
  : Is0Bifunctor (fun a b => G (F a b)) | 10
  := Build_Is0Bifunctor A B D _ _ _ (fun a b => G (F a b))
       (is0functor_compose (uncurry F) G)
       (fun a => is0functor_compose (F a) G) (fun b => is0functor_compose (flip F b) G).

Global Instance is1bifunctor_postcompose {A B C D : Type}
  `{Is1Cat A} `{Is1Cat B} `{Is1Cat C} `{Is1Cat D}
  (F : A -> B -> C) (G : C -> D) `{!Is0Functor G, !Is1Functor G}
  `{!Is0Bifunctor F, !Is1Bifunctor F}
  : Is1Bifunctor (fun a b => G (F a b)) | 10.
Proof.
  snapply Build_Is1Bifunctor.
  - exact (is1functor_compose (uncurry F) G).
  - exact (fun a => is1functor_compose (F a) G).
  - exact (fun b => is1functor_compose (flip F b) G).
  - intros a0 a1 f b0 b1 g.
    exact (fmap2 G (fmap11_is_fmap10_fmap01 F f g) $@ fmap_comp G _ _).
  - intros a0 a1 f b0 b1 g.
    exact (fmap2 G (fmap11_is_fmap01_fmap10 F f g) $@ fmap_comp G _ _).
Defined. (* data: a wild-category structure or cell, computed with *)

Global Instance is0bifunctor_precompose {A B C D E : Type}
  `{Hom A} `{Hom B} `{Hom C} `{Hom D} `{Hom E}
  (G : A -> B) (K : E -> C) (F : B -> C -> D)
  `{!Is0Functor G, !Is0Bifunctor F, !Is0Functor K}
  : Is0Bifunctor (fun a b => F (G a) (K b)) | 10
  := Build_Is0Bifunctor A E D _ _ _ (fun a b => F (G a) (K b))
       (is0functor_compose (functor_prod G K) (uncurry F))
       (fun a => is0functor_compose K (F (G a)))
       (fun e => is0functor_compose G (flip F (K e))).

Global Instance is1bifunctor_precompose {A B C D E : Type}
  `{Is1Cat A} `{Is1Cat B} `{Is1Cat C} `{Is1Cat D} `{Is1Cat E}
  (G : A -> B) (K : E -> C) (F : B -> C -> D)
  `{!Is0Functor G, !Is1Functor G, !Is0Bifunctor F, !Is1Bifunctor F,
    !Is0Functor K, !Is1Functor K}
  : Is1Bifunctor (fun a b => F (G a) (K b)) | 10.
Proof.
  snapply Build_Is1Bifunctor.
  - exact (is1functor_compose (functor_prod G K) (uncurry F)).
  - exact (fun a => is1functor_compose K (F (G a))).
  - exact (fun e => is1functor_compose G (flip F (K e))).
  - intros a0 a1 f b0 b1 g; exact (fmap11_is_fmap10_fmap01 F (fmap G f) (fmap K g)).
  - intros a0 a1 f b0 b1 g; exact (fmap11_is_fmap01_fmap10 F (fmap G f) (fmap K g)).
Defined. (* data: a wild-category structure or cell, computed with *)

(** Two bifunctors nested in the first variable of the outer one. *)
Global Instance is0functor_uncurry_uncurry_left {A B C D E : Type}
  (F : A -> B -> C) (G : C -> D -> E)
  `{Hom A} `{Hom B} `{Hom C} `{Hom D} `{Hom E} `{!Is0Bifunctor F, !Is0Bifunctor G}
  : Is0Functor (uncurry (uncurry (fun x y z => G (F x y) z)))
  := is0functor_compose (functor_prod (uncurry F) idmap) (uncurry G).

Global Instance is1functor_uncurry_uncurry_left {A B C D E : Type}
  (F : A -> B -> C) (G : C -> D -> E)
  `{Is1Cat A} `{Is1Cat B} `{Is1Cat C} `{Is1Cat D} `{Is1Cat E}
  `{!Is0Bifunctor F, !Is1Bifunctor F, !Is0Bifunctor G, !Is1Bifunctor G}
  : Is1Functor (uncurry (uncurry (fun x y z => G (F x y) z)))
  := is1functor_compose (functor_prod (uncurry F) idmap) (uncurry G).

(** Two bifunctors nested in the second variable of the outer one. *)
Global Instance is0functor_uncurry_uncurry_right {A B C D E : Type}
  (F : A -> B -> D) (G : C -> D -> E)
  `{Hom A} `{Hom B} `{Hom C} `{Hom D} `{Hom E} `{!Is0Bifunctor F, !Is0Bifunctor G}
  : Is0Functor (uncurry (uncurry (fun x y z => G x (F y z)))).
Proof.
  intros cab cab' [[h f] g].
  exact (fmap11 G h (fmap11 F f g)).
Defined. (* data: a wild-category structure or cell, computed with *)

Global Instance is1functor_uncurry_uncurry_right {A B C D E : Type}
  (F : A -> B -> D) (G : C -> D -> E)
  `{Is1Cat A} `{Is1Cat B} `{Is1Cat C} `{Is1Cat D} `{Is1Cat E}
  `{!Is0Bifunctor F, !Is1Bifunctor F, !Is0Bifunctor G, !Is1Bifunctor G}
  : Is1Functor (uncurry (uncurry (fun x y z => G x (F y z)))).
Proof.
  snapply Build_Is1Functor.
  - intros cab cab' [[h f] g] [[h' f'] g'] [[q p] r].
    exact (fmap22 G q (fmap22 F p r)).
  - intros cab.
    exact (fmap12 G _ (fmap11_id F _ _) $@ fmap11_id G _ _).
  - intros cab cab' cab'' [[h f] g] [[h' f'] g'].
    exact (fmap12 G _ (fmap11_comp F _ _ _ _) $@ fmap11_comp G _ _ _ _).
Defined. (* data: a wild-category structure or cell, computed with *)

(** * 3. Natural transformations between bifunctors *)

(** Natural in each variable, so natural: the two squares pasted. *)
Global Instance is1natural_uncurry {A B C : Type} `{Is1Cat A} `{Is1Cat B} `{Is1Cat C}
  (F : A -> B -> C) `{!Is0Bifunctor F, !Is1Bifunctor F}
  (G : A -> B -> C) `{!Is0Bifunctor G, !Is1Bifunctor G}
  (alpha : uncurry F $=> uncurry G)
  (nat_l : forall b, Is1Natural (flip F b) (flip G b) (fun x : A => alpha (x, b)))
  (nat_r : forall a, Is1Natural (F a) (G a) (fun y : B => alpha (a, y)))
  : Is1Natural (uncurry F) (uncurry G) alpha.
Proof.
  snapply Build_Is1Natural.
  intros [a b] [a' b'] [f f'].
  exact (gpdhom_square (vconcatR
    (vconcatL (fmap11_is_fmap10_fmap01 F f f')
      (hconcat (@isnat _ _ _ _ _ _ _ _ _ _ _ _ _ (nat_l b) _ _ f)
               (@isnat _ _ _ _ _ _ _ _ _ _ _ _ _ (nat_r a') _ _ f')))
    (fmap11_is_fmap10_fmap01 G f f'))).
Defined. (* data: a wild-category structure or cell, computed with *)

Definition wild_nattrans_flip {A B C : Type} `{Is1Cat A} `{Is1Cat B} `{Is1Cat C}
  {F : A -> B -> C} `{!Is0Bifunctor F, !Is1Bifunctor F}
  {G : A -> B -> C} `{!Is0Bifunctor G, !Is1Bifunctor G}
  : WildNatTrans (uncurry F) (uncurry G)
    -> WildNatTrans (uncurry (flip F)) (uncurry (flip G)).
Proof.
  intros alpha.
  snapply (Build_WildNatTrans (fun p => alpha (snd p, fst p))).
  snapply Build_Is1Natural'.
  - intros [b a] [b' a'] [g f].
    exact (isnat alpha (a := (a, b)) (a' := (a', b')) (f, g)).
  - intros [b a] [b' a'] [g f].
    exact (isnat_tr alpha (a := (a, b)) (a' := (a', b')) (f, g)).
Defined. (* data: a wild-category structure or cell, computed with *)

(** * 4. Opposites *)

Global Instance is0bifunctor_op {A B C : Type} `{Hom A} `{Hom B} `{Hom C}
  (F : A -> B -> C) `{!Is0Bifunctor F}
  : Is0Bifunctor (F : wild_op A -> wild_op B -> wild_op C)
  := Build_Is0Bifunctor (wild_op A) (wild_op B) (wild_op C) _ _ _ F
       (@is0functor_op (A * B) C _ _ (uncurry F) (is0functor_bifunctor_uncurried F))
       (fun a => @is0functor_op B C _ _ (F a) (is0functor01_bifunctor F a))
       (fun b => @is0functor_op A C _ _ (flip F b) (is0functor10_bifunctor F b)).

Global Instance is1bifunctor_op {A B C : Type} `{Is1Cat A} `{Is1Cat B} `{Is1Cat C}
  (F : A -> B -> C) `{!Is0Bifunctor F, !Is1Bifunctor F}
  : Is1Bifunctor (F : wild_op A -> wild_op B -> wild_op C).
Proof.
  snapply Build_Is1Bifunctor.
  - exact (@is1functor_op (A * B) C _ _ _ _ _ _ _ _ _ _ (uncurry F) _
             (is1functor_bifunctor_uncurried F)).
  - exact (fun a => @is1functor_op B C _ _ _ _ _ _ _ _ _ _ (F a) _
             (is1functor01_bifunctor F a)).
  - exact (fun b => @is1functor_op A C _ _ _ _ _ _ _ _ _ _ (flip F b) _
             (is1functor10_bifunctor F b)).
  - intros a0 a1 f b0 b1 g.
    exact (@fmap11_is_fmap01_fmap10 A B C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F _ _ a1 a0 f b1 b0 g).
  - intros a0 a1 f b0 b1 g.
    exact (@fmap11_is_fmap10_fmap01 A B C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F _ _ a1 a0 f b1 b0 g).
Defined. (* data: a wild-category structure or cell, computed with *)

Definition is0bifunctor_op' {A B C : Type} `{Hom A} `{Hom B} `{Hom C}
  (F : wild_op A -> wild_op B -> wild_op C) `{!Is0Bifunctor F}
  : Is0Bifunctor (F : A -> B -> C)
  := @is0bifunctor_op (wild_op A) (wild_op B) (wild_op C) _ _ _ F _.

Definition is1bifunctor_op' {A B C : Type} `{Is1Cat A} `{Is1Cat B} `{Is1Cat C}
  (F : wild_op A -> wild_op B -> wild_op C) `{!Is0Bifunctor F, !Is1Bifunctor F}
  : @Is1Bifunctor A B C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F (is0bifunctor_op' F)
  := @is1bifunctor_op (wild_op A) (wild_op B) (wild_op C)
       _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F _ _.
