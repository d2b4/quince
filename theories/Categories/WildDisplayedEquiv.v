(** Equivalences in displayed wild categories. Over a wild 1-category
    with equivalences, [DHasEquivs D] chooses, over each equivalence
    [f], a type of displayed equivalences with an underlying displayed
    morphism over [cate_fun f], a predicate of being a displayed
    equivalence over a morphism that is one, a way to build a displayed
    equivalence, a displayed inverse with its two cancellation 2-cells,
    and the rule that a displayed morphism with a two-sided displayed
    inverse is a displayed equivalence, each over the base's. The total
    category then has equivalences, the pairs of an equivalence and a
    displayed one. Displayed inverses, with their laws over the
    base's.

    Composition is diagrammatic, as in [WildEquiv]: [dcompose_cate f' g']
    is [f'] then [g'], over [compose_cate f g], and each displayed
    2-cell lies over the 2-cell [WildEquiv] gives the same law, its
    proof the displayed form of that 2-cell's term. Coq-HoTT's proofs,
    over Coq-HoTT's 2-cells, differ in bracketing.

    Re-proved from Coq-HoTT WildCat.DisplayedEquiv ([DHasEquivs],
    [Build_DCatEquiv], [dcate_adjointify], [dcate_inv], [dcate_issect],
    [dcate_isretr], [dcate_inverse_sect], [dcate_inverse_retr],
    [dcate_inv_adjointify], [hasequivs_total]; the module names no
    author). Identities and composites are in
    [WildDisplayedEquivCompose], the cancellation and movement laws in
    [WildDisplayedEquivLaws], and the image under a displayed functor
    and univalence in [WildDisplayedEquivMaps].

    Contents:
    1. The class [DHasEquivs]
    2. Displayed inverses
    3. The total category's equivalences

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.WildCat.DisplayedEquiv (`DHasEquivs`,
    displayed inverses, `hasequivs_total`); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 557 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category WildCore WildEquiv WildDisplayed
  WildDisplayedTotal.

Local Open Scope wild_scope.

(** The displayed graph of 2-cells between [a'] and [b']. *)
Local Notation DH a' b' := (fun k => DHom k a' b').

(** Refine by a displayed 2-cell whose hom-category instances are left
    open: a composite of displayed 2-cells is built from its last
    factor back, so each factor is elaborated against a known base
    2-cell. *)
Local Tactic Notation "dref" uconstr(t)
  := refine t; try exact isd01cat_hom; try exact isd0gpd_hom.

(** * 1. The class [DHasEquivs] *)

Class DHasEquivs {A : Type} `{HasEquivs A} (D : A -> Type)
  `{!IsDGraph D, !IsD2Graph D, !IsD01Cat D, !IsD1Cat D} := {
  DCatEquiv : forall {a b : A}, a $<~> b -> D a -> D b -> Type ;
  DCatIsEquiv : forall {a b : A} {f : hom a b} {fe : CatIsEquiv f} {a' : D a} {b' : D b},
    DHom f a' b' -> Type ;
  dcate_fun : forall {a b : A} {f : a $<~> b} {a' : D a} {b' : D b},
    DCatEquiv f a' b' -> DHom (cate_fun f) a' b' ;
  dcate_isequiv : forall {a b : A} {f : a $<~> b} {a' : D a} {b' : D b}
    (f' : DCatEquiv f a' b'), DCatIsEquiv (dcate_fun f') ;
  dcate_buildequiv : forall {a b : A} {f : hom a b} {fe : CatIsEquiv f} {a' : D a} {b' : D b}
    (f' : DHom f a' b') {fe' : DCatIsEquiv f'}, DCatEquiv (Build_CatEquiv f) a' b' ;
  dcate_buildequiv_fun : forall {a b : A} {f : hom a b} {fe : CatIsEquiv f} {a' : D a}
    {b' : D b} (f' : DHom f a' b') {fe' : DCatIsEquiv f'},
    DHom (D := DH a' b') (cate_buildequiv_fun f) (dcate_fun (dcate_buildequiv f' (fe' := fe'))) f' ;
  dcate_inv' : forall {a b : A} {f : a $<~> b} {a' : D a} {b' : D b},
    DCatEquiv f a' b' -> DHom (cate_inv' a b f) b' a' ;
  dcate_issect' : forall {a b : A} {f : a $<~> b} {a' : D a} {b' : D b} (f' : DCatEquiv f a' b'),
    DHom (D := DH a' a') (cate_issect' a b f) (dcat_comp (dcate_fun f') (dcate_inv' f')) (DId a') ;
  dcate_isretr' : forall {a b : A} {f : a $<~> b} {a' : D a} {b' : D b} (f' : DCatEquiv f a' b'),
    DHom (D := DH b' b') (cate_isretr' a b f) (dcat_comp (dcate_inv' f') (dcate_fun f')) (DId b') ;
  dcatie_adjointify : forall {a b : A} {f : hom a b} {g : hom b a}
    {r : cat_comp g f $== cat_id b} {s : cat_comp f g $== cat_id a} {a' : D a} {b' : D b}
    (f' : DHom f a' b') (g' : DHom g b' a')
    (r' : DHom (D := DH b' b') r (dcat_comp g' f') (DId b'))
    (s' : DHom (D := DH a' a') s (dcat_comp f' g') (DId a')),
    DCatIsEquiv (fe := catie_adjointify f g r s) f' }.

Existing Class DCatIsEquiv.
Global Existing Instance dcate_isequiv.

Definition Build_DCatEquiv {A : Type} {D : A -> Type} `{DHasEquivs A D} {a b : A}
  {f : hom a b} {fe : CatIsEquiv f} {a' : D a} {b' : D b} (f' : DHom f a' b')
  {fe' : DCatIsEquiv f'}
  : DCatEquiv (Build_CatEquiv f) a' b'
  := dcate_buildequiv f' (fe' := fe').

Definition dcate_adjointify {A : Type} {D : A -> Type} `{DHasEquivs A D} {a b : A}
  {f : hom a b} {g : hom b a} {r : cat_comp g f $== cat_id b} {s : cat_comp f g $== cat_id a}
  {a' : D a} {b' : D b} (f' : DHom f a' b') (g' : DHom g b' a')
  (r' : DHom (D := DH b' b') r (dcat_comp g' f') (DId b'))
  (s' : DHom (D := DH a' a') s (dcat_comp f' g') (DId a'))
  : DCatEquiv (cate_adjointify f g r s) a' b'
  := Build_DCatEquiv f' (fe' := dcatie_adjointify f' g' r' s').

(** * 2. Displayed inverses *)

Definition dcate_inv {A : Type} {D : A -> Type} `{DHasEquivs A D} {a b : A} {f : a $<~> b}
  {a' : D a} {b' : D b} (f' : DCatEquiv f a' b')
  : DCatEquiv f^-1$ b' a'
  := dcate_adjointify (dcate_inv' f') (dcate_fun f') (dcate_issect' f') (dcate_isretr' f').

Notation "f ^-1$'" := (dcate_inv f) : wild_scope.

Section Inverses.

  Context {A : Type} {D : A -> Type} `{DHasEquivs A D}.

  Definition dcate_issect {a b : A} {f : a $<~> b} {a' : D a} {b' : D b} (f' : DCatEquiv f a' b')
    : DHom (D := DH a' a') (cate_issect f) (dcat_comp (dcate_fun f') (dcate_fun f'^-1$')) (DId a')
    := (dcate_fun f' $@L' dcate_buildequiv_fun _) $@' dcate_issect' f'.

  Definition dcate_isretr {a b : A} {f : a $<~> b} {a' : D a} {b' : D b} (f' : DCatEquiv f a' b')
    : DHom (D := DH b' b') (cate_isretr f) (dcat_comp (dcate_fun f'^-1$') (dcate_fun f')) (DId b')
    := (dcate_buildequiv_fun _ $@R' dcate_fun f') $@' dcate_isretr' f'.

  (** A displayed inverse is determined by either cancellation. *)
  Definition dcate_inverse_sect {a b : A} {f : a $<~> b} {g : hom b a}
    {p : cat_comp g (cate_fun f) $== cat_id b} {a' : D a} {b' : D b}
    (f' : DCatEquiv f a' b') (g' : DHom g b' a')
    (p' : DHom (D := DH b' b') p (dcat_comp g' (dcate_fun f')) (DId b'))
    : DHom (D := DH b' a') (cate_inverse_sect f g p) (dcate_fun f'^-1$') g'.
  Proof.
    dref (_ $@' dcat_idr g'). dref (_ $@' (g' $@L' dcate_issect f')).
    dref (_ $@' dcat_assoc_opp g' (dcate_fun f') _). dref (_ $@' (p'^$' $@R' _)).
    dref (dcat_idl _)^$'.
  Defined. (* data: a wild-category structure or cell, computed with *)

  Definition dcate_inverse_retr {a b : A} {f : a $<~> b} {g : hom b a}
    {p : cat_comp (cate_fun f) g $== cat_id a} {a' : D a} {b' : D b}
    (f' : DCatEquiv f a' b') (g' : DHom g b' a')
    (p' : DHom (D := DH a' a') p (dcat_comp (dcate_fun f') g') (DId a'))
    : DHom (D := DH b' a') (cate_inverse_retr f g p) (dcate_fun f'^-1$') g'.
  Proof.
    dref (_ $@' dcat_idl g'). dref (_ $@' (dcate_isretr f' $@R' g')).
    dref (_ $@' dcat_assoc _ (dcate_fun f') g'). dref (_ $@' (_ $@L' p'^$')).
    dref (dcat_idr _)^$'.
  Defined. (* data: a wild-category structure or cell, computed with *)

  Definition dcate_inv_adjointify {a b : A} {f : hom a b} {g : hom b a}
    {r : cat_comp g f $== cat_id b} {s : cat_comp f g $== cat_id a} {a' : D a} {b' : D b}
    (f' : DHom f a' b') (g' : DHom g b' a')
    (r' : DHom (D := DH b' b') r (dcat_comp g' f') (DId b'))
    (s' : DHom (D := DH a' a') s (dcat_comp f' g') (DId a'))
    : DHom (D := DH b' a') (cate_inv_adjointify f g r s) (dcate_fun (dcate_adjointify f' g' r' s')^-1$') g'.
  Proof.
    refine (dcate_inverse_sect _ g' _).
    dref (_ $@' r'). dref (g' $@L' dcate_buildequiv_fun f').
  Defined. (* data: a wild-category structure or cell, computed with *)

End Inverses.

(** * 3. The total category's equivalences *)

Global Instance hasequivs_total {A : Type} (D : A -> Type) `{DHasEquivs A D} : HasEquivs (sig D).
Proof.
  snapply Build_HasEquivs.
  - intros x y. exact {f : x.1 $<~> y.1 & DCatEquiv f x.2 y.2}.
  - intros x y f. exact {fe : CatIsEquiv f.1 & DCatIsEquiv (fe := fe) f.2}.
  - intros x y f. exists (cate_fun f.1). exact (dcate_fun f.2).
  - intros x y f. exists (cate_isequiv f.1). exact (dcate_isequiv f.2).
  - intros x y f fe. exists (Build_CatEquiv f.1 (fe := fe.1)). exact (Build_DCatEquiv f.2 (fe' := fe.2)).
  - intros x y f fe. exists (cate_buildequiv_fun f.1). exact (dcate_buildequiv_fun f.2).
  - intros x y f. exists (cate_fun f.1^-1$). exact (dcate_fun f.2^-1$').
  - intros x y f. exists (cate_issect f.1). exact (dcate_issect f.2).
  - intros x y f. exists (cate_isretr f.1). exact (dcate_isretr f.2).
  - intros x y f g r s. exists (catie_adjointify f.1 g.1 r.1 s.1).
    exact (dcatie_adjointify f.2 g.2 r.2 s.2).
Defined. (* data: a wild-category structure or cell, computed with *)

Example cate_fun_total {A : Type} (D : A -> Type) `{DHasEquivs A D} {x y : sig D}
  (f : x $<~> y)
  : cate_fun f = (cate_fun f.1; dcate_fun f.2)
  := idpath.
