(** Displayed functors on displayed equivalences, and univalent
    displayed wild categories. A displayed 1-functor sends displayed
    equivalences to displayed equivalences, over [emap], with its laws
    over [emap_id], [emap_compose], [emap_compose'] and [emap_inv]. A
    path over a path gives a displayed equivalence over the path's
    equivalence; a displayed wild category is univalent when this is an
    equivalence, and then the total category of a univalent base is
    univalent.

    Composition is diagrammatic, as in [WildDisplayedEquiv], and each
    displayed 2-cell lies over [WildEquiv]'s 2-cell for the same law.

    Re-proved from Coq-HoTT WildCat.DisplayedEquiv ([diemap], [demap],
    [demap_id], [demap_compose], [demap_compose'], [demap_inv],
    [dcat_equiv_path], [IsDUnivalent1Cat], [dcat_path_equiv],
    [dcat_equiv_path_total], [isunivalent1cat_total]; the module names
    no author).

    Contents:
    1. Displayed functors on displayed equivalences
    2. Univalent displayed wild categories

    Layer: Categories.
    Dependencies: Categories Category, WildCore, WildEquiv,
    WildEquivFunctor, WildDisplayed, WildDisplayedTotal,
    WildDisplayedFunctor, WildDisplayedEquiv, WildDisplayedEquivCompose;
    HoTT Basics, Types.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category WildCore WildEquiv WildEquivFunctor WildDisplayed
  WildDisplayedTotal WildDisplayedFunctor WildDisplayedEquiv
  WildDisplayedEquivCompose.

Local Open Scope wild_scope.

(** The displayed graph of 2-cells between [a'] and [b']. *)
Local Notation DH a' b' := (fun k => DHom k a' b').

(** Refine by a displayed 2-cell, its hom-category instances left open,
    as in [WildDisplayedEquiv]. *)
Local Tactic Notation "dref" uconstr(t)
  := refine t; try exact isd01cat_hom; try exact isd0gpd_hom.

(** * 1. Displayed functors on displayed equivalences *)

Section Functors.

  Context {A B : Type} {DA : A -> Type} `{DHasEquivs A DA} {DB : B -> Type}
    `{DHasEquivs B DB} (F : A -> B) `{!Is0Functor F, !Is1Functor F}
    (F' : forall a : A, DA a -> DB (F a)) `{!IsD0Functor F F', !IsD1Functor F F'}.

  Global Instance diemap {a b : A} {f : a $<~> b} {a' : DA a} {b' : DA b}
    (f' : DCatEquiv f a' b')
    : DCatIsEquiv (fe := iemap F f) (dfmap F F' (dcate_fun f')).
  Proof.
    snrefine (dcatie_adjointify (dfmap F F' (dcate_fun f')) (dfmap F F' (dcate_fun f'^-1$')) _ _).
    1: exact _.
    - dref (_ $@' dfmap_id F F' b'). dref (_ $@' dfmap2 F F' _ _ (dcate_isretr f')).
      dref (dfmap_comp F F' _ _)^$'.
    - dref (_ $@' dfmap_id F F' a'). dref (_ $@' dfmap2 F F' _ _ (dcate_issect f')).
      dref (dfmap_comp F F' _ _)^$'.
  Defined. (* data: a wild-category structure or cell, computed with *)

  Definition demap {a b : A} {f : a $<~> b} {a' : DA a} {b' : DA b} (f' : DCatEquiv f a' b')
    : DCatEquiv (emap F f) (F' a a') (F' b b')
    := Build_DCatEquiv (fe := iemap F f) (dfmap F F' (dcate_fun f')) (fe' := diemap f').

  Definition demap_id {a : A} (a' : DA a)
    : DHom (D := DH (F' a a') (F' a a')) (emap_id F (a := a)) (dcate_fun (demap (did_cate a')))
        (dcate_fun (did_cate (F' a a'))).
  Proof.
    dref (_ $@' (did_cate_fun (F' a a'))^$'). dref (_ $@' dfmap_id F F' a').
    dref (_ $@' dfmap2 F F' _ _ (did_cate_fun a')). dref (dcate_buildequiv_fun _).
  Defined. (* data: a wild-category structure or cell, computed with *)

  Definition demap_compose {a b c : A} {f : a $<~> b} {g : b $<~> c} {a' : DA a} {b' : DA b}
    {c' : DA c} (f' : DCatEquiv f a' b') (g' : DCatEquiv g b' c')
    : DHom (D := DH (F' a a') (F' c c')) (emap_compose F f g)
        (dcate_fun (demap (dcompose_cate f' g')))
        (dcat_comp (dfmap F F' (dcate_fun f')) (dfmap F F' (dcate_fun g'))).
  Proof.
    dref (_ $@' dfmap_comp F F' _ _). dref (_ $@' dfmap2 F F' _ _ (dcompose_cate_fun f' g')).
    dref (dcate_buildequiv_fun _).
  Defined. (* data: a wild-category structure or cell, computed with *)

  Definition demap_compose' {a b c : A} {f : a $<~> b} {g : b $<~> c} {a' : DA a} {b' : DA b}
    {c' : DA c} (f' : DCatEquiv f a' b') (g' : DCatEquiv g b' c')
    : DHom (D := DH (F' a a') (F' c c')) (emap_compose' F f g)
        (dcate_fun (demap (dcompose_cate f' g'))) (dcate_fun (dcompose_cate (demap f') (demap g'))).
  Proof.
    dref (_ $@' _^$'). 1: exact (demap_compose f' g').
    dref (_ $@' (dcate_buildequiv_fun _ $@@' dcate_buildequiv_fun _)).
    dref (dcompose_cate_fun _ _).
  Defined. (* data: a wild-category structure or cell, computed with *)

  Definition demap_inv {a b : A} {e : a $<~> b} {a' : DA a} {b' : DA b} (e' : DCatEquiv e a' b')
    : DHom (D := DH (F' b b') (F' a a')) (emap_inv F e) (dcate_fun (demap e')^-1$')
        (dcate_fun (demap e'^-1$')).
  Proof.
    dref (_ $@' (dcate_buildequiv_fun _)^$'). dref (dcate_inv_adjointify _ _ _ _).
  Defined. (* data: a wild-category structure or cell, computed with *)

End Functors.

(** * 2. Univalent displayed wild categories *)

(** A path over [p] gives a displayed equivalence over [p]'s
    equivalence. *)
Definition dcat_equiv_path {A : Type} {D : A -> Type} `{DHasEquivs A D} {a b : A} (p : a = b)
  (a' : D a) (b' : D b)
  : transport D p a' = b' -> DCatEquiv (cat_equiv_path a b p) a' b'.
Proof. intro p'. destruct p, p'. exact (did_cate a'). Defined. (* data: an equivalence, computed with *)

Example dcat_equiv_path_idpath {A : Type} {D : A -> Type} `{DHasEquivs A D} {a : A} (a' : D a)
  : dcat_equiv_path idpath a' a' idpath = did_cate a'
  := idpath.

Class IsDUnivalent1Cat {A : Type} (D : A -> Type) `{DHasEquivs A D}
  := isequiv_dcat_equiv_path :: forall {a b : A} (p : a = b) (a' : D a) (b' : D b),
       IsEquiv (dcat_equiv_path p a' b').

Definition dcat_path_equiv {A : Type} {D : A -> Type} `{IsDUnivalent1Cat A D} {a b : A}
  (p : a = b) (a' : D a) (b' : D b)
  : DCatEquiv (cat_equiv_path a b p) a' b' -> transport D p a' = b'
  := (dcat_equiv_path p a' b')^-1.

(** On the total category, [cat_equiv_path] is this map up to
    [path_sigma_uncurried]; it is an equivalence when the base is
    univalent, by [isequiv_functor_sigma]. *)
Definition dcat_equiv_path_total {A : Type} {D : A -> Type} `{DHasEquivs A D} {a b : A}
  (a' : D a) (b' : D b)
  : {p : a = b & transport D p a' = b'} -> {e : a $<~> b & DCatEquiv e a' b'}
  := functor_sigma (cat_equiv_path a b) (fun p => dcat_equiv_path p a' b').

Global Instance isunivalent1cat_total {A : Type} `{IsUnivalent1Cat A} (D : A -> Type)
  `{!IsDGraph D, !IsD2Graph D, !IsD01Cat D, !IsD1Cat D, !DHasEquivs D, !IsDUnivalent1Cat D}
  : IsUnivalent1Cat (sig D).
Proof.
  intros x y.
  apply (isequiv_homotopic (dcat_equiv_path_total x.2 y.2 o (path_sigma_uncurried D x y)^-1)).
  intros []. reflexivity.
Defined. (* data: an instance, computed with *)
