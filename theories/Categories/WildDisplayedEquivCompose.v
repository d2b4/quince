(** Identities and composites of displayed equivalences. The identity
    displayed morphism is a displayed equivalence over the identity, and
    so is a displayed morphism homotopic to one; displayed equivalences
    compose, over [compose_cate], with the associativity and unit laws
    over [WildEquiv]'s.

    Composition is diagrammatic, as in [WildDisplayedEquiv]:
    [dcompose_cate f' g'] is [f'] then [g'], over [compose_cate f g].

    Re-proved from Coq-HoTT WildCat.DisplayedEquiv ([dcatie_id],
    [did_cate], [reflexive_dcate], [dcatie_homotopic],
    [dcompose_catie], [dcompose_catie'], [dcompose_cate],
    [dcompose_cate_fun], [dcompose_cate_funinv], [did_cate_fun],
    [dcompose_cate_assoc], [dcompose_cate_idl], [dcompose_cate_idr];
    the module names no author). [dcompose_catie_isretr] and
    [dcompose_catie_issect] are the displayed forms of [WildEquiv]'s
    [compose_catie_isretr] and [compose_catie_issect].

    Contents:
    1. Identities
    2. Composites

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.WildCat.DisplayedEquiv (identities and
    composites of displayed equivalences); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 557 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category WildCore WildEquiv WildDisplayed
  WildDisplayedEquiv.

Local Open Scope wild_scope.

(** The displayed graph of 2-cells between [a'] and [b']. *)
Local Notation DH a' b' := (fun k => DHom k a' b').

(** Refine by a displayed 2-cell whose hom-category instances are left
    open: a composite of displayed 2-cells is built from its last
    factor back, so each factor is elaborated against a known base
    2-cell. *)
Local Tactic Notation "dref" uconstr(t)
  := refine t; try exact isd01cat_hom; try exact isd0gpd_hom.

(** * 1. Identities *)

Global Instance dcatie_id {A : Type} {D : A -> Type} `{DHasEquivs A D} {a : A} (a' : D a)
  : DCatIsEquiv (DId a')
  := dcatie_adjointify (DId a') (DId a') (dcat_idl (DId a')) (dcat_idr (DId a')).

Definition did_cate {A : Type} {D : A -> Type} `{DHasEquivs A D} {a : A} (a' : D a)
  : DCatEquiv (id_cate a) a' a'
  := Build_DCatEquiv (DId a').

Global Instance reflexive_dcate {A : Type} {D : A -> Type} `{DHasEquivs A D} {a : A}
  : Reflexive (DCatEquiv (id_cate a))
  := did_cate.

(** * 2. Composites *)

Section Composites.

  Context {A : Type} {D : A -> Type} `{DHasEquivs A D}.

  (** Anything homotopic to a displayed equivalence is one; not an
      instance. *)
  Definition dcatie_homotopic {a b : A} {f : hom a b} `{!CatIsEquiv f} {g : hom a b}
    {p : f $== g} {a' : D a} {b' : D b} (f' : DHom f a' b') `{fe' : !DCatIsEquiv f'}
    {g' : DHom g a' b'} (p' : DHom (D := DH a' b') p f' g')
    : DCatIsEquiv (fe := catie_homotopic f p) g'.
  Proof.
    snrefine (dcatie_adjointify g' (dcate_fun (Build_DCatEquiv f' (fe' := fe'))^-1$') _ _).
    - dref (_ $@' dcate_isretr _). dref (_ $@' (_ $@L' (dcate_buildequiv_fun f')^$')).
      dref (_ $@L' p'^$').
    - dref (_ $@' dcate_issect _). dref (_ $@' ((dcate_buildequiv_fun f')^$' $@R' _)).
      dref (p'^$' $@R' _).
  Defined. (* data: a wild-category structure or cell, computed with *)

  Definition dcompose_catie_isretr {a b c : A} {f : a $<~> b} {g : b $<~> c} {a' : D a}
    {b' : D b} {c' : D c} (f' : DCatEquiv f a' b') (g' : DCatEquiv g b' c')
    : DHom (D := DH c' c') (compose_catie_isretr f g)
        (dcat_comp (dcat_comp (dcate_fun g'^-1$') (dcate_fun f'^-1$'))
           (dcat_comp (dcate_fun f') (dcate_fun g')))
        (DId c').
  Proof.
    dref (_ $@' dcate_isretr g'). dref (_ $@' (_ $@L' dcat_idl _)).
    dref (_ $@' (_ $@L' (dcate_isretr f' $@R' _))). dref (_ $@' (_ $@L' dcat_assoc _ _ _)).
    dref (dcat_assoc_opp _ _ _).
  Defined. (* data: a wild-category structure or cell, computed with *)

  Definition dcompose_catie_issect {a b c : A} {f : a $<~> b} {g : b $<~> c} {a' : D a}
    {b' : D b} {c' : D c} (f' : DCatEquiv f a' b') (g' : DCatEquiv g b' c')
    : DHom (D := DH a' a') (compose_catie_issect f g)
        (dcat_comp (dcat_comp (dcate_fun f') (dcate_fun g'))
           (dcat_comp (dcate_fun g'^-1$') (dcate_fun f'^-1$')))
        (DId a').
  Proof.
    dref (_ $@' dcate_issect f'). dref (_ $@' (_ $@L' dcat_idl _)).
    dref (_ $@' (_ $@L' (dcate_issect g' $@R' _))). dref (_ $@' (_ $@L' dcat_assoc _ _ _)).
    dref (dcat_assoc_opp _ _ _).
  Defined. (* data: a wild-category structure or cell, computed with *)

  Global Instance dcompose_catie {a b c : A} {f : a $<~> b} {g : b $<~> c} {a' : D a}
    {b' : D b} {c' : D c} (f' : DCatEquiv f a' b') (g' : DCatEquiv g b' c')
    : DCatIsEquiv (dcat_comp (dcate_fun f') (dcate_fun g'))
    := dcatie_adjointify _ (dcat_comp (dcate_fun g'^-1$') (dcate_fun f'^-1$'))
         (dcompose_catie_isretr f' g') (dcompose_catie_issect f' g').

  Global Instance dcompose_catie' {a b c : A} {f : hom a b} {fe : CatIsEquiv f} {g : hom b c}
    {ge : CatIsEquiv g} {a' : D a} {b' : D b} {c' : D c} (f' : DHom f a' b')
    {fe' : DCatIsEquiv (fe := fe) f'} (g' : DHom g b' c') {ge' : DCatIsEquiv (fe := ge) g'}
    : DCatIsEquiv (dcat_comp f' g')
    := dcatie_homotopic
         (fe' := dcompose_catie (Build_DCatEquiv f' (fe' := fe')) (Build_DCatEquiv g' (fe' := ge'))) _
         (dcate_buildequiv_fun f' $@@' dcate_buildequiv_fun g').

  (** The composite of displayed equivalences, [f'] then [g']. *)
  Definition dcompose_cate {a b c : A} {f : a $<~> b} {g : b $<~> c} {a' : D a} {b' : D b}
    {c' : D c} (f' : DCatEquiv f a' b') (g' : DCatEquiv g b' c')
    : DCatEquiv (compose_cate f g) a' c'
    := Build_DCatEquiv (fe := compose_catie f g) (dcat_comp (dcate_fun f') (dcate_fun g'))
         (fe' := dcompose_catie f' g').

  Definition dcompose_cate_fun {a b c : A} {f : a $<~> b} {g : b $<~> c} {a' : D a} {b' : D b}
    {c' : D c} (f' : DCatEquiv f a' b') (g' : DCatEquiv g b' c')
    : DHom (D := DH a' c') (compose_cate_fun f g) (dcate_fun (dcompose_cate f' g'))
        (dcat_comp (dcate_fun f') (dcate_fun g'))
    := dcate_buildequiv_fun _.

  Definition dcompose_cate_funinv {a b c : A} {f : a $<~> b} {g : b $<~> c} {a' : D a}
    {b' : D b} {c' : D c} (f' : DCatEquiv f a' b') (g' : DCatEquiv g b' c')
    : DHom (D := DH a' c') (compose_cate_funinv f g) (dcat_comp (dcate_fun f') (dcate_fun g'))
        (dcate_fun (dcompose_cate f' g'))
    := (dcompose_cate_fun f' g')^$'.

  Definition did_cate_fun {a : A} (a' : D a)
    : DHom (D := DH a' a') (id_cate_fun a) (dcate_fun (did_cate a')) (DId a')
    := dcate_buildequiv_fun _.

  Definition dcompose_cate_assoc {a b c d : A} {f : a $<~> b} {g : b $<~> c} {h : c $<~> d}
    {a' : D a} {b' : D b} {c' : D c} {d' : D d} (f' : DCatEquiv f a' b')
    (g' : DCatEquiv g b' c') (h' : DCatEquiv h c' d')
    : DHom (D := DH a' d') (compose_cate_assoc f g h) (dcate_fun (dcompose_cate f' (dcompose_cate g' h')))
        (dcate_fun (dcompose_cate (dcompose_cate f' g') h')).
  Proof.
    dref (_ $@' dcompose_cate_funinv _ h'). dref (_ $@' (dcompose_cate_funinv f' g' $@R' dcate_fun h')).
    dref (_ $@' dcat_assoc (dcate_fun f') (dcate_fun g') (dcate_fun h')).
    dref (_ $@' (dcate_fun f' $@L' dcompose_cate_fun g' h')). dref (dcompose_cate_fun f' _).
  Defined. (* data: a wild-category structure or cell, computed with *)

  Definition dcompose_cate_idl {a b : A} {f : a $<~> b} {a' : D a} {b' : D b}
    (f' : DCatEquiv f a' b')
    : DHom (D := DH a' b') (compose_cate_idl f) (dcate_fun (dcompose_cate (did_cate a') f'))
        (dcate_fun f').
  Proof.
    dref (_ $@' dcat_idl _). dref (_ $@' (did_cate_fun a' $@R' dcate_fun f')).
    dref (dcompose_cate_fun _ f').
  Defined. (* data: a wild-category structure or cell, computed with *)

  Definition dcompose_cate_idr {a b : A} {f : a $<~> b} {a' : D a} {b' : D b}
    (f' : DCatEquiv f a' b')
    : DHom (D := DH a' b') (compose_cate_idr f) (dcate_fun (dcompose_cate f' (did_cate b')))
        (dcate_fun f').
  Proof.
    dref (_ $@' dcat_idr _). dref (_ $@' (dcate_fun f' $@L' did_cate_fun b')).
    dref (dcompose_cate_fun f' _).
  Defined. (* data: a wild-category structure or cell, computed with *)

End Composites.
