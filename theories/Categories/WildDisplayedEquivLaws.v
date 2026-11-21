(** Laws of displayed equivalences. Cancellation of a displayed
    equivalence against its inverse; displayed equivalences are monic
    and epic over the base's equivalences; movement of a displayed
    equivalence across a displayed 2-cell; inverses of homotopic, of
    composite and of inverse displayed equivalences.

    Composition is diagrammatic, as in [WildDisplayedEquiv], and each
    displayed 2-cell lies over [WildEquiv]'s 2-cell for the same law;
    the cancellation lemmas are named by their diagrammatic composites
    as there ([dcompose_hh_V] over [compose_hh_V]), and the movement
    lemmas keep Coq-HoTT's names, as [WildEquiv]'s do.

    Re-proved from Coq-HoTT WildCat.DisplayedEquiv ([dcompose_V_hh],
    [dcompose_h_Vh], [dcompose_hh_V], [dcompose_hV_h],
    [dcate_monic_equiv], [dcate_epic_equiv], [dcate_moveR_eM],
    [dcate_moveR_Ve], [dcate_moveL_V1], [dcate_moveL_1V],
    [dcate_moveR_V1], [dcate_moveR_1V], [dcate_inv2],
    [dcate_inv_compose], [dcate_inv_V]; the module names no author).
    Coq-HoTT's [dcate_inv_compose] keeps its statement here;
    [dcate_inv_compose'], its first step, lies over [WildEquivMove]'s
    [cate_inv_compose'] with the composite of the inverses as a
    displayed composite, and has no displayed form in Coq-HoTT.
    Displayed functors on
    displayed equivalences and univalence are in
    [WildDisplayedEquivMaps].

    Contents:
    1. Cancellation, monic and epic displayed equivalences
    2. Movement and inverses

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.WildCat.DisplayedEquiv (cancellation,
    monic and epic displayed equivalences, movement, inverses); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 557 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category WildCore WildEquiv
  WildEquivMove WildDisplayed WildDisplayedEquiv WildDisplayedEquivCompose.

Local Open Scope wild_scope.

(** The displayed graph of 2-cells between [a'] and [b']. *)
Local Notation DH a' b' := (fun k => DHom k a' b').

(** Refine by a displayed 2-cell, its hom-category instances left open,
    as in [WildDisplayedEquiv]. *)
Local Tactic Notation "dref" uconstr(t)
  := refine t; try exact isd01cat_hom; try exact isd0gpd_hom.

(** * 1. Cancellation, monic and epic displayed equivalences *)

Section Cancellation.

  Context {A : Type} {D : A -> Type} `{DHasEquivs A D}.

  Definition dcompose_hh_V {a b c : A} {f : hom a b} {g : b $<~> c} {a' : D a} {b' : D b}
    {c' : D c} (f' : DHom f a' b') (g' : DCatEquiv g b' c')
    : DHom (D := DH a' b') (compose_hh_V f g)
        (dcat_comp (dcat_comp f' (dcate_fun g')) (dcate_fun g'^-1$')) f'.
  Proof.
    dref (_ $@' dcat_idr f'). dref (_ $@' (f' $@L' dcate_issect g')). dref (dcat_assoc_opp _ _ _).
  Defined. (* data: a wild-category structure or cell, computed with *)

  Definition dcompose_hV_h {a b c : A} {f : hom a b} {g : c $<~> b} {a' : D a} {b' : D b}
    {c' : D c} (f' : DHom f a' b') (g' : DCatEquiv g c' b')
    : DHom (D := DH a' b') (compose_hV_h f g)
        (dcat_comp (dcat_comp f' (dcate_fun g'^-1$')) (dcate_fun g')) f'.
  Proof.
    dref (_ $@' dcat_idr f'). dref (_ $@' (f' $@L' dcate_isretr g')). dref (dcat_assoc_opp _ _ _).
  Defined. (* data: a wild-category structure or cell, computed with *)

  Definition dcompose_V_hh {a b c : A} {f : a $<~> b} {g : hom b c} {a' : D a} {b' : D b}
    {c' : D c} (f' : DCatEquiv f a' b') (g' : DHom g b' c')
    : DHom (D := DH b' c') (compose_V_hh f g)
        (dcat_comp (dcate_fun f'^-1$') (dcat_comp (dcate_fun f') g')) g'.
  Proof.
    dref (_ $@' dcat_idl g'). dref (_ $@' (dcate_isretr f' $@R' g')). dref (dcat_assoc _ _ _).
  Defined. (* data: a wild-category structure or cell, computed with *)

  Definition dcompose_h_Vh {a b c : A} {f : b $<~> a} {g : hom b c} {a' : D a} {b' : D b}
    {c' : D c} (f' : DCatEquiv f b' a') (g' : DHom g b' c')
    : DHom (D := DH b' c') (compose_h_Vh f g)
        (dcat_comp (dcate_fun f') (dcat_comp (dcate_fun f'^-1$') g')) g'.
  Proof.
    dref (_ $@' dcat_idl g'). dref (_ $@' (dcate_issect f' $@R' g')). dref (dcat_assoc _ _ _).
  Defined. (* data: a wild-category structure or cell, computed with *)

  Definition dcate_monic_equiv {a b : A} {e : a $<~> b} {a' : D a} {b' : D b}
    (e' : DCatEquiv e a' b')
    : DMonic (mon := cate_monic_equiv e) (dcate_fun e').
  Proof.
    intros c f g p c' f' g' p'.
    dref (_ $@' dcompose_hh_V g' e'). dref (_ $@' (p' $@R' _)). dref (dcompose_hh_V f' e')^$'.
  Defined. (* data: a wild-category structure or cell, computed with *)

  Definition dcate_epic_equiv {a b : A} {e : a $<~> b} {a' : D a} {b' : D b}
    (e' : DCatEquiv e a' b')
    : DEpic (epi := cate_epic_equiv e) (dcate_fun e').
  Proof.
    intros c f g p c' f' g' p'.
    dref (_ $@' dcompose_V_hh e' g'). dref (_ $@' (_ $@L' p')). dref (dcompose_V_hh e' f')^$'.
  Defined. (* data: a wild-category structure or cell, computed with *)

End Cancellation.

(** * 2. Movement and inverses *)

Section Movement.

  Context {A : Type} {D : A -> Type} `{DHasEquivs A D}.

  Definition dcate_moveR_eM {a b c : A} {e : b $<~> a} {f : hom a c} {g : hom b c}
    {p : f $== cat_comp (cate_fun e^-1$) g} {a' : D a} {b' : D b} {c' : D c}
    (e' : DCatEquiv e b' a') (f' : DHom f a' c') (g' : DHom g b' c')
    (p' : DHom (D := DH a' c') p f' (dcat_comp (dcate_fun e'^-1$') g'))
    : DHom (D := DH b' c') (cate_moveR_eM e f g p) (dcat_comp (dcate_fun e') f') g'.
  Proof.
    refine (dcate_epic_equiv e'^-1$' _ _ _ _ _ _ g' _).
    dref (_ $@' p'). dref (dcompose_V_hh e' f').
  Defined. (* data: a wild-category structure or cell, computed with *)

  Definition dcate_moveR_Ve {a b c : A} {e : b $<~> c} {f : hom a c} {g : hom a b}
    {p : f $== cat_comp g (cate_fun e)} {a' : D a} {b' : D b} {c' : D c}
    (e' : DCatEquiv e b' c') (f' : DHom f a' c') (g' : DHom g a' b')
    (p' : DHom (D := DH a' c') p f' (dcat_comp g' (dcate_fun e')))
    : DHom (D := DH a' b') (cate_moveR_Ve e f g p) (dcat_comp f' (dcate_fun e'^-1$')) g'.
  Proof.
    refine (dcate_monic_equiv e' _ _ _ _ _ _ g' _).
    dref (_ $@' p'). dref (dcompose_hV_h f' e').
  Defined. (* data: a wild-category structure or cell, computed with *)

  Definition dcate_moveL_V1 {a b : A} {e : a $<~> b} {f : hom b a}
    {p : cat_comp f (cate_fun e) $== cat_id b} {a' : D a} {b' : D b}
    (e' : DCatEquiv e a' b') (f' : DHom f b' a')
    (p' : DHom (D := DH b' b') p (dcat_comp f' (dcate_fun e')) (DId b'))
    : DHom (D := DH b' a') (cate_moveL_V1 (e := e) f p) f' (dcate_fun e'^-1$').
  Proof.
    refine (dcate_monic_equiv e' _ _ _ _ _ f' _ _).
    dref (_ $@' (dcate_isretr e')^$'). exact p'.
  Defined. (* data: a wild-category structure or cell, computed with *)

  Definition dcate_moveL_1V {a b : A} {e : a $<~> b} {f : hom b a}
    {p : cat_comp (cate_fun e) f $== cat_id a} {a' : D a} {b' : D b}
    (e' : DCatEquiv e a' b') (f' : DHom f b' a')
    (p' : DHom (D := DH a' a') p (dcat_comp (dcate_fun e') f') (DId a'))
    : DHom (D := DH b' a') (cate_moveL_1V (e := e) f p) f' (dcate_fun e'^-1$').
  Proof.
    refine (dcate_epic_equiv e' _ _ _ _ _ f' _ _).
    dref (_ $@' (dcate_issect e')^$'). exact p'.
  Defined. (* data: a wild-category structure or cell, computed with *)

  Definition dcate_moveR_V1 {a b : A} {e : a $<~> b} {f : hom b a}
    {p : cat_id b $== cat_comp f (cate_fun e)} {a' : D a} {b' : D b}
    (e' : DCatEquiv e a' b') (f' : DHom f b' a')
    (p' : DHom (D := DH b' b') p (DId b') (dcat_comp f' (dcate_fun e')))
    : DHom (D := DH b' a') (cate_moveR_V1 (e := e) f p) (dcate_fun e'^-1$') f'.
  Proof.
    refine (dcate_monic_equiv e' _ _ _ _ _ _ f' _).
    dref (_ $@' p'). exact (dcate_isretr e').
  Defined. (* data: a wild-category structure or cell, computed with *)

  Definition dcate_moveR_1V {a b : A} {e : a $<~> b} {f : hom b a}
    {p : cat_id a $== cat_comp (cate_fun e) f} {a' : D a} {b' : D b}
    (e' : DCatEquiv e a' b') (f' : DHom f b' a')
    (p' : DHom (D := DH a' a') p (DId a') (dcat_comp (dcate_fun e') f'))
    : DHom (D := DH b' a') (cate_moveR_1V (e := e) f p) (dcate_fun e'^-1$') f'.
  Proof.
    refine (dcate_epic_equiv e' _ _ _ _ _ _ f' _).
    dref (_ $@' p'). exact (dcate_issect e').
  Defined. (* data: a wild-category structure or cell, computed with *)

  (** Homotopic displayed equivalences have homotopic inverses. *)
  Definition dcate_inv2 {a b : A} {e f : a $<~> b} {p : cate_fun e $== cate_fun f}
    {a' : D a} {b' : D b} (e' : DCatEquiv e a' b') (f' : DCatEquiv f a' b')
    (p' : DHom (D := DH a' b') p (dcate_fun e') (dcate_fun f'))
    : DHom (D := DH b' a') (cate_inv2 p) (dcate_fun e'^-1$') (dcate_fun f'^-1$').
  Proof.
    refine (dcate_moveL_V1 f' _ _).
    dref (_ $@' dcate_isretr e'). dref (_ $@L' p'^$').
  Defined. (* data: a wild-category structure or cell, computed with *)

  Definition dcate_inv_compose' {a b c : A} {e : a $<~> b} {f : b $<~> c} {a' : D a}
    {b' : D b} {c' : D c} (e' : DCatEquiv e a' b') (f' : DCatEquiv f b' c')
    : DHom (D := DH c' a') (cate_inv_compose' e f) (dcate_fun (dcompose_cate e' f')^-1$')
        (dcat_comp (dcate_fun f'^-1$') (dcate_fun e'^-1$'))
    := dcate_inv_adjointify _ _ _ _.

  Definition dcate_inv_compose {a b c : A} {e : a $<~> b} {f : b $<~> c} {a' : D a}
    {b' : D b} {c' : D c} (e' : DCatEquiv e a' b') (f' : DCatEquiv f b' c')
    : DHom (D := DH c' a') (cate_inv_compose e f) (dcate_fun (dcompose_cate e' f')^-1$')
        (dcate_fun (dcompose_cate f'^-1$' e'^-1$')).
  Proof.
    dref (_ $@' dcompose_cate_funinv _ _). exact (dcate_inv_compose' e' f').
  Defined. (* data: a wild-category structure or cell, computed with *)

  Definition dcate_inv_V {a b : A} {e : a $<~> b} {a' : D a} {b' : D b}
    (e' : DCatEquiv e a' b')
    : DHom (D := DH a' b') (cate_inv_V e) (dcate_fun (e'^-1$')^-1$') (dcate_fun e').
  Proof.
    refine (dcate_moveR_V1 e'^-1$' _ _). dref (dcate_issect e')^$'.
  Defined. (* data: a wild-category structure or cell, computed with *)

End Movement.
