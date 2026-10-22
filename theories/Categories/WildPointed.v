(** Pointed wild categories: a wild 1-category with a zero object, one
    that is both initial and terminal. The zero morphism between two
    objects factors through it; composing with a zero morphism on either
    side gives a zero morphism, and so does a composite through an
    object equivalent to zero. A pointed functor preserves initial and
    terminal objects; when both categories have equivalences, it is
    enough that it sends the zero object to one equivalent to zero, and
    a pointed functor preserves zero morphisms. The opposite of a
    pointed wild category is pointed.

    Composition is diagrammatic: [zero_morphism a b] is the morphism to
    the zero object followed by the one out of it, and [cat_zero_l f]
    says [cat_comp f (zero_morphism b c)] is zero, where Coq-HoTT writes
    the zero morphism on the left.

    Re-proved from Coq-HoTT WildCat.PointedCat ([IsPointedCat],
    [zero_morphism], [cat_zero_source], [cat_zero_target],
    [cat_zero_l], [cat_zero_r], [cat_zero_m], [IsPointedFunctor],
    [Build_IsPointedFunctor'], [pfunctor_zero], [fmap_zero_morphism],
    [ispointedcat_op]; the module names no author).

    Contents:
    1. Zero objects and zero morphisms
    2. Pointed functors
    3. The opposite

    Layer: Categories.
    Dependencies: Categories Category, WildCore, WildInitialTerminal,
    WildOpposite, WildEquiv, WildEquivMove, WildEquivFunctor,
    WildEquivCore; HoTT Basics.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category WildCore WildInitialTerminal WildOpposite
  WildEquiv WildEquivMove WildEquivFunctor WildEquivCore.

Local Open Scope wild_scope.

(** * 1. Zero objects and zero morphisms *)

Class IsPointedCat (A : Type) `{Is1Cat A} := {
  zero_object : A ;
  isinitial_zero_object :: IsWildInitial zero_object ;
  isterminal_zero_object :: IsWildTerminal zero_object }.

Definition zero_morphism {A : Type} `{IsPointedCat A} (a b : A) : hom a b
  := cat_comp (mor_terminal a zero_object) (mor_initial zero_object b).

Section ZeroLaws.

  Context {A : Type} `{IsPointedCat A} {a b c : A} (f : hom a b) (g : hom b c).

  Definition cat_zero_source (h : hom zero_object a) : h $== zero_morphism zero_object a
    := (mor_initial_unique _ _ h)^$ $@ mor_initial_unique _ _ _.

  Definition cat_zero_target (h : hom a zero_object) : h $== zero_morphism a zero_object
    := (mor_terminal_unique _ _ h)^$ $@ mor_terminal_unique _ _ _.

  Definition cat_zero_l : cat_comp f (zero_morphism b c) $== zero_morphism a c
    := cat_assoc _ _ _ $@ ((mor_terminal_unique _ _ _)^$ $@R _).

  Definition cat_zero_r : cat_comp (zero_morphism a b) g $== zero_morphism a c
    := cat_assoc_opp _ _ _ $@ (_ $@L (mor_initial_unique _ _ _)^$).

  (** A composite through an object equivalent to zero is zero. *)
  Definition cat_zero_m `{!HasEquivs A} (be : b $<~> zero_object)
    : cat_comp f g $== zero_morphism a c
    := (f $@L (compose_h_Vh be g)^$) $@ cat_assoc _ _ _
         $@ ((mor_terminal_unique a zero_object _)^$ $@R _)
         $@ (_ $@L (mor_initial_unique zero_object c _)^$).

End ZeroLaws.

(** * 2. Pointed functors *)

Class IsPointedFunctor {A B : Type} (F : A -> B) `{Is1Functor A B F} := {
  preservesinitial_pfunctor :: PreservesInitial F ;
  preservesterminal_pfunctor :: PreservesTerminal F }.

Definition Build_IsPointedFunctor' {A B : Type} (F : A -> B)
  `{HasEquivs A} `{HasEquivs B} `{!Is0Functor F, !Is1Functor F}
  `{!IsPointedCat A, !IsPointedCat B}
  (p : F zero_object $<~> zero_object)
  : IsPointedFunctor F.
Proof.
  snapply Build_IsPointedFunctor.
  - intros x inx.
    exact (isinitial_cate zero_object (F x)
             (compose_cate p^-1$ (emap F (cate_isinitial zero_object x _ inx))) _).
  - intros x tx.
    exact (isterminal_cate zero_object (F x)
             (compose_cate (emap F (cate_isterminal zero_object x _ tx)) p) _).
Defined. (* data: a wild-category structure or cell, computed with *)

Definition pfunctor_zero {A B : Type} (F : A -> B)
  `{IsPointedCat A} `{IsPointedCat B} `{!HasEquivs B}
  `{!Is0Functor F, !Is1Functor F, !IsPointedFunctor F}
  : F zero_object $<~> zero_object
  := cate_isinitial (F zero_object) zero_object _ _.

Definition fmap_zero_morphism {A B : Type} (F : A -> B)
  `{IsPointedCat A} `{IsPointedCat B} `{!HasEquivs B}
  `{!Is0Functor F, !Is1Functor F, !IsPointedFunctor F} {a b : A}
  : fmap F (zero_morphism a b) $== zero_morphism (F a) (F b)
  := fmap_comp F _ _
       $@ (fmap_terminal F a zero_object _ $@@ fmap_initial F zero_object b _)
       $@ cat_zero_m _ _ (pfunctor_zero F).

(** * 3. The opposite *)

Global Instance ispointedcat_op {A : Type} `{IsPointedCat A} : IsPointedCat (wild_op A).
Proof.
  snapply Build_IsPointedCat.
  - exact (@zero_object A _ _ _ _ _ _).
  - exact (isinitial_op_isterminal _).
  - exact (isterminal_op_isinitial _).
Defined. (* data: a wild-category structure or cell, computed with *)

Example zero_morphism_def {A : Type} `{IsPointedCat A} (a b : A)
  : zero_morphism a b = cat_comp (mor_terminal a zero_object) (mor_initial zero_object b)
  := idpath.
