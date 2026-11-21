(** Binary products of wild categories, with morphisms and 2-cells
    componentwise, and the functors into and out of them. A functor of
    two variables is a functor on the product when it is one in each
    variable and the two orders of applying it to a pair of morphisms
    agree up to a 2-cell.

    Re-proved from Coq-HoTT WildCat.Prod (the graph, (0,1)-category,
    0-groupoid, 2-graph and 1-category instances; [is0functor_prod_functor],
    [is1functor_prod_functor], [is0functor_fst], [is0functor_snd],
    [is0functor_equiv_prod_symm], [is1functor_equiv_prod_symm], the
    inclusions [is0functor_prod_include10] and [01] with their 1-functor
    instances, the uncurried functors, [is0functor_prod_is0functor],
    [is1functor_prod_is1functor], [fmap11_uncurry], [fmap_pair],
    [fmap_pair_comp], [fmap2_pair]; the module names no author). The
    equivalences of a product ([hasequivs_prod], [isequivs_prod]) are
    in [WildEquivInstances].

    Contents:
    1. Products
    2. Functors into and out of products

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.WildCat.Prod; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 287 upstream lines; adapted.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category WildCore.

Local Open Scope wild_scope.

(** * 1. Products *)

Section Prod.

  Context {A B : Type}.

  Global Instance hom_prod `{Hom A} `{Hom B} : Hom (A * B)
    := fun x y => hom (fst x) (fst y) * hom (snd x) (snd y).

  Global Instance catid_prod `{Hom A} `{Hom B} `{!CatId A} `{!CatId B} : CatId (A * B)
    := fun x => (cat_id (fst x), cat_id (snd x)).

  Global Instance catcomp_prod `{Hom A} `{Hom B} `{!CatComp A} `{!CatComp B} : CatComp (A * B)
    := fun x y z f g => (cat_comp (fst f) (fst g), cat_comp (snd f) (snd g)).

  Global Instance is0gpd_prod `{Is0Gpd A} `{Is0Gpd B} : Is0Gpd (A * B)
    := fun x y f => ((fst f)^$, (snd f)^$).

End Prod.

Global Instance is2graph_prod {A B : Type} `{Is2Graph A} `{Is2Graph B} : Is2Graph (A * B)
  := fun x y => @hom_prod (hom (fst x) (fst y)) (hom (snd x) (snd y))
                  (is2graph_hom _ _) (is2graph_hom _ _).

Global Instance is1cat_prod {A B : Type} `{Is1Cat A} `{Is1Cat B} : Is1Cat (A * B).
Proof.
  snapply Build_Is1Cat.
  - intros x y; exact (@catid_prod _ _ _ _ (is1cat_hom_id _ _) (is1cat_hom_id _ _)).
  - intros x y; exact (@catcomp_prod _ _ _ _ (is1cat_hom_comp _ _) (is1cat_hom_comp _ _)).
  - intros x y; exact (@is0gpd_prod _ _ _ _ _ (is0gpd_hom _ _) _ _ _ (is0gpd_hom _ _)).
  - intros x y z h f g p; exact (fst p $@R fst h, snd p $@R snd h).
  - intros x y z h f g p; exact (fst h $@L fst p, snd h $@L snd p).
  - intros w x y z f g h; exact (cat_assoc (fst f) (fst g) (fst h), cat_assoc (snd f) (snd g) (snd h)).
  - intros w x y z f g h;
      exact (cat_assoc_opp (fst f) (fst g) (fst h), cat_assoc_opp (snd f) (snd g) (snd h)).
  - intros x y f; exact (cat_idl (fst f), cat_idl (snd f)).
  - intros x y f; exact (cat_idr (fst f), cat_idr (snd f)).
Defined. (* data: a wild-category structure or cell, computed with *)

Example cat_comp_prod {A B : Type} `{Hom A} `{Hom B} `{!CatComp A} `{!CatComp B}
  {a1 a2 a3 : A} {b1 b2 b3 : B} (f : hom a1 a2) (f' : hom a2 a3) (g : hom b1 b2) (g' : hom b2 b3)
  : @cat_comp (A * B) _ _ (a1, b1) (a2, b2) (a3, b3) (f, g) (f', g') = (cat_comp f f', cat_comp g g')
  := idpath.

(** * 2. Functors into and out of products *)

Global Instance is0functor_prod_functor {A B C D : Type} `{Hom A} `{Hom B} `{Hom C} `{Hom D}
  (F : A -> B) (G : C -> D) `{!Is0Functor F} `{!Is0Functor G}
  : Is0Functor (functor_prod F G)
  := fun x y f => (fmap F (fst f), fmap G (snd f)).

Global Instance is1functor_prod_functor {A B C D : Type}
  `{Is1Cat A} `{Is1Cat B} `{Is1Cat C} `{Is1Cat D}
  (F : A -> B) (G : C -> D) `{!Is0Functor F, !Is1Functor F} `{!Is0Functor G, !Is1Functor G}
  : Is1Functor (functor_prod F G).
Proof.
  snapply Build_Is1Functor.
  - intros x y f g p; exact (fmap2 F (fst p), fmap2 G (snd p)).
  - intro x; exact (fmap_id F (fst x), fmap_id G (snd x)).
  - intros x y z f g; exact (fmap_comp F (fst f) (fst g), fmap_comp G (snd f) (snd g)).
Defined. (* data: a wild-category structure or cell, computed with *)

Global Instance is0functor_fst {A B : Type} `{Hom A} `{Hom B} : Is0Functor (@fst A B)
  := fun x y f => fst f.

Global Instance is0functor_snd {A B : Type} `{Hom A} `{Hom B} : Is0Functor (@snd A B)
  := fun x y f => snd f.

Global Instance is0functor_equiv_prod_symm {A B : Type} `{Hom A} `{Hom B}
  : Is0Functor (equiv_prod_symm A B)
  := fun x y f => (snd f, fst f).

Global Instance is1functor_equiv_prod_symm {A B : Type} `{Is1Cat A} `{Is1Cat B}
  : Is1Functor (equiv_prod_symm A B).
Proof.
  snapply Build_Is1Functor.
  - intros x y f g p; exact (snd p, fst p).
  - intro x; exact (cat_id _, cat_id _).
  - intros x y z f g; exact (cat_id _, cat_id _).
Defined. (* data: a wild-category structure or cell, computed with *)

Global Instance is0functor_prod_include10 {A B : Type} `{Hom A} `{Hom B} `{!CatId B} (b : B)
  : Is0Functor (fun a : A => (a, b))
  := fun a c f => (f, cat_id b).

Global Instance is1functor_prod_include10 {A B : Type} `{Is1Cat A} `{Is1Cat B} (b : B)
  : Is1Functor (fun a : A => (a, b)).
Proof.
  snapply Build_Is1Functor.
  - intros a c f g p; exact (p, cat_id _).
  - intro a; exact (cat_id _, cat_id _).
  - intros a c d f g; exact (cat_id _, (cat_idl (cat_id b))^$).
Defined. (* data: a wild-category structure or cell, computed with *)

Global Instance is0functor_prod_include01 {A B : Type} `{Hom A} `{!CatId A} `{Hom B} (a : A)
  : Is0Functor (fun b : B => (a, b))
  := fun b c f => (cat_id a, f).

Global Instance is1functor_prod_include01 {A B : Type} `{Is1Cat A} `{Is1Cat B} (a : A)
  : Is1Functor (fun b : B => (a, b)).
Proof.
  snapply Build_Is1Functor.
  - intros b c f g p; exact (cat_id _, p).
  - intro b; exact (cat_id _, cat_id _).
  - intros b c d f g; exact ((cat_idl (cat_id a))^$, cat_id _).
Defined. (* data: a wild-category structure or cell, computed with *)

Global Instance is0functor_functor_uncurried01 {A B C : Type} `{Hom A} `{!CatId A} `{Hom B} `{Hom C}
  (F : A * B -> C) `{!Is0Functor F} (a : A)
  : Is0Functor (fun b => F (a, b))
  := is0functor_compose (fun b => (a, b)) F.

Global Instance is1functor_functor_uncurried01 {A B C : Type} `{Is1Cat A} `{Is1Cat B} `{Is1Cat C}
  (F : A * B -> C) `{!Is0Functor F, !Is1Functor F} (a : A)
  : Is1Functor (fun b => F (a, b))
  := is1functor_compose (fun b => (a, b)) F.

Global Instance is0functor_functor_uncurried10 {A B C : Type} `{Hom A} `{Hom B} `{!CatId B} `{Hom C}
  (F : A * B -> C) `{!Is0Functor F} (b : B)
  : Is0Functor (fun a => F (a, b))
  := is0functor_compose (fun a => (a, b)) F.

Global Instance is1functor_functor_uncurried10 {A B C : Type} `{Is1Cat A} `{Is1Cat B} `{Is1Cat C}
  (F : A * B -> C) `{!Is0Functor F, !Is1Functor F} (b : B)
  : Is1Functor (fun a => F (a, b))
  := is1functor_compose (fun a => (a, b)) F.

(** A functor in each variable is a functor on the product: first in
    the second variable, then in the first. *)
Definition is0functor_prod_is0functor {A B C : Type} `{Hom A} `{Hom B} `{Hom C} `{!CatComp C}
  (F : A * B -> C)
  `{!forall a, Is0Functor (fun b => F (a, b)), !forall b, Is0Functor (fun a => F (a, b))}
  : Is0Functor F
  := fun x y f =>
       cat_comp (fmap (fun b0 => F (fst x, b0)) (snd f)) (fmap (fun a0 => F (a0, snd y)) (fst f)).

Definition is1functor_prod_is1functor {A B C : Type} `{Is1Cat A} `{Is1Cat B} `{Is1Cat C}
  (F : A * B -> C)
  `{!forall a, Is0Functor (fun b => F (a, b)), !forall b, Is0Functor (fun a => F (a, b))}
  `{!forall a, Is1Functor (fun b => F (a, b)), !forall b, Is1Functor (fun a => F (a, b))}
  (bifunctor_coh : forall (a0 a1 : A) (f : hom a0 a1) (b0 b1 : B) (g : hom b0 b1),
    cat_comp (fmap (fun a => F (a, b0)) f) (fmap (fun b => F (a1, b)) g)
    $== cat_comp (fmap (fun b => F (a0, b)) g) (fmap (fun a => F (a, b1)) f))
  : @Is1Functor _ _ _ _ _ _ _ _ _ _ _ _ F (is0functor_prod_is0functor F).
Proof.
  snapply Build_Is1Functor.
  - intros [a b] [a' b'] f g p; cbn in *.
    exact (fmap2 (fun b0 => F (a, b0)) (snd p) $@@ fmap2 (fun a0 => F (a0, b')) (fst p)).
  - intros [a b]; cbn.
    exact ((fmap_id (fun b0 => F (a, b0)) b $@@ fmap_id (fun a0 => F (a0, b)) a)
             $@ cat_idl _).
  - intros [a b] [a' b'] [a'' b''] [f g] [f' g']; cbn in *.
    refine ((fmap_comp (fun b0 => F (a, b0)) g g' $@@ fmap_comp (fun a0 => F (a0, b'')) f f') $@ _).
    refine (cat_assoc_opp _ _ _ $@ _ $@ cat_assoc _ _ _).
    refine (_ $@L (cat_assoc _ _ _ $@ ((bifunctor_coh a a' f b' b'' g')^$ $@R _)
                     $@ cat_assoc_opp _ _ _)).
Defined. (* data: a wild-category structure or cell, computed with *)

Definition fmap11_uncurry {A B C : Type} `{Hom A} `{Hom B} `{Hom C}
  (F : A -> B -> C) `{!Is0Functor (uncurry F)}
  {a0 a1 : A} (f : hom a0 a1) {b0 b1 : B} (g : hom b0 b1)
  : hom (F a0 b0) (F a1 b1)
  := @fmap _ _ _ _ (uncurry F) _ (a0, b0) (a1, b1) (f, g).

Definition fmap_pair {A B C : Type} `{Hom A} `{Hom B} `{Hom C}
  (F : A * B -> C) `{!Is0Functor F}
  {a0 a1 : A} (f : hom a0 a1) {b0 b1 : B} (g : hom b0 b1)
  : hom (F (a0, b0)) (F (a1, b1))
  := @fmap _ _ _ _ F _ (a0, b0) (a1, b1) (f, g).

Definition fmap_pair_comp {A B C : Type} `{Is1Cat A} `{Is1Cat B} `{Is1Cat C}
  (F : A * B -> C) `{!Is0Functor F, !Is1Functor F}
  {a0 a1 a2 : A} {b0 b1 b2 : B}
  (f : hom a0 a1) (h : hom b0 b1) (g : hom a1 a2) (i : hom b1 b2)
  : fmap_pair F (cat_comp f g) (cat_comp h i) $== cat_comp (fmap_pair F f h) (fmap_pair F g i)
  := @fmap_comp _ _ _ _ _ _ _ _ _ _ _ _ F _ _ (a0, b0) (a1, b1) (a2, b2) (f, h) (g, i).

Definition fmap2_pair {A B C : Type} `{Is1Cat A} `{Is1Cat B} `{Is1Cat C}
  (F : A * B -> C) `{!Is0Functor F, !Is1Functor F}
  {a0 a1 : A} {f f' : hom a0 a1} (p : f $== f')
  {b0 b1 : B} {g g' : hom b0 b1} (q : g $== g')
  : fmap_pair F f g $== fmap_pair F f' g'
  := @fmap2 _ _ _ _ _ _ _ _ _ _ _ _ F _ _ (a0, b0) (a1, b1) (f, g) (f', g') (p, q).

Example fmap_fst {A B : Type} `{Hom A} `{Hom B} {a1 a2 : A} {b1 b2 : B}
  (f : hom a1 a2) (g : hom b1 b2)
  : @fmap (A * B) A _ _ fst _ (a1, b1) (a2, b2) (f, g) = f
  := idpath.
