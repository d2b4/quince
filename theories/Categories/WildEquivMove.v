(** Cancellation and movement laws for equivalences in wild
    1-categories: an equivalence cancels against its inverse on either
    side of a composite, so equivalences are monic and epic; a 2-cell
    with an equivalence or its inverse on one side moves it to the other
    side; and inverses respect 2-cells, reverse composites and are
    involutive up to 2-cells.

    The cancellation lemmas are named by their diagrammatic composites
    as in [WildGroupoid] ([compose_hh_V] for
    [cat_comp (cat_comp f g) g^-1]); the movement lemmas keep Coq-HoTT's
    names, which read Coq-HoTT's right-to-left composites, so
    [cate_moveL_eM] turns [cat_comp e^-1 f $== g] into
    [f $== cat_comp e g]. Coq-HoTT proves half of the lemmas from the
    other half in the opposite category; here each is proved directly.

    Re-proved from Coq-HoTT WildCat.Equiv ([compose_V_hh] and the other
    cancellations, [cate_monic_equiv], [cate_epic_equiv], the
    [cate_move] lemmas, [cate_inv2], [cate_inv_compose],
    [cate_inv_compose'], [cate_inv_V]; the module names no author). The
    rest of the module is in [WildEquiv], [WildEquivFunctor] and
    [WildEquivCore].

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.WildCat.Equiv (cancellation and
    movement); commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 719 upstream
    lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From Quince.Categories Require Import Category WildCore WildGroupoid WildEquiv.

Local Open Scope wild_scope.

(** * Cancellation and movement *)

Section Movement.

  Context {A : Type} `{HasEquivs A}.

  Definition compose_hh_V {a b c : A} (f : hom a b) (g : b $<~> c)
    : cat_comp (cat_comp f (cate_fun g)) (cate_fun g^-1$) $== f
    := cat_assoc_opp _ _ _ $@ (f $@L cate_issect g) $@ cat_idr f.

  Definition compose_hV_h {a b c : A} (f : hom a b) (g : c $<~> b)
    : cat_comp (cat_comp f (cate_fun g^-1$)) (cate_fun g) $== f
    := cat_assoc_opp _ _ _ $@ (f $@L cate_isretr g) $@ cat_idr f.

  Definition compose_V_hh {a b c : A} (f : a $<~> b) (g : hom b c)
    : cat_comp (cate_fun f^-1$) (cat_comp (cate_fun f) g) $== g
    := cat_assoc _ _ _ $@ (cate_isretr f $@R g) $@ cat_idl g.

  Definition compose_h_Vh {a b c : A} (f : b $<~> a) (g : hom b c)
    : cat_comp (cate_fun f) (cat_comp (cate_fun f^-1$) g) $== g
    := cat_assoc _ _ _ $@ (cate_issect f $@R g) $@ cat_idl g.

  Definition cate_monic_equiv {a b : A} (e : a $<~> b) : Monic (cate_fun e)
    := fun c f g p => (compose_hh_V f e)^$ $@ (p $@R _) $@ compose_hh_V g e.

  Definition cate_epic_equiv {a b : A} (e : a $<~> b) : Epic (cate_fun e)
    := fun c f g p => (compose_V_hh e f)^$ $@ (_ $@L p) $@ compose_V_hh e g.

  Definition cate_moveL_eM {a b c : A} (e : a $<~> b) (f : hom a c) (g : hom b c)
    (p : cat_comp (cate_fun e^-1$) f $== g)
    : f $== cat_comp (cate_fun e) g
    := cate_epic_equiv e^-1$ _ f _ (p $@ (compose_V_hh e g)^$).

  Definition cate_moveR_eM {a b c : A} (e : b $<~> a) (f : hom a c) (g : hom b c)
    (p : f $== cat_comp (cate_fun e^-1$) g)
    : cat_comp (cate_fun e) f $== g
    := cate_epic_equiv e^-1$ _ _ g (compose_V_hh e f $@ p).

  Definition cate_moveL_Me {a b c : A} (e : b $<~> c) (f : hom a c) (g : hom a b)
    (p : cat_comp f (cate_fun e^-1$) $== g)
    : f $== cat_comp g (cate_fun e)
    := cate_monic_equiv e^-1$ _ f _ (p $@ (compose_hh_V g e)^$).

  Definition cate_moveR_Me {a b c : A} (e : c $<~> b) (f : hom a c) (g : hom a b)
    (p : f $== cat_comp g (cate_fun e^-1$))
    : cat_comp f (cate_fun e) $== g
    := cate_monic_equiv e^-1$ _ _ g (compose_hh_V f e $@ p).

  Definition cate_moveL_eV {a b c : A} (e : a $<~> b) (f : hom b c) (g : hom a c)
    (p : cat_comp (cate_fun e) f $== g)
    : f $== cat_comp (cate_fun e^-1$) g
    := cate_epic_equiv e _ f _ (p $@ (compose_h_Vh e g)^$).

  Definition cate_moveR_eV {a b c : A} (e : b $<~> a) (f : hom b c) (g : hom a c)
    (p : f $== cat_comp (cate_fun e) g)
    : cat_comp (cate_fun e^-1$) f $== g
    := cate_epic_equiv e _ _ g (compose_h_Vh e f $@ p).

  Definition cate_moveL_Ve {a b c : A} (e : b $<~> c) (f : hom a b) (g : hom a c)
    (p : cat_comp f (cate_fun e) $== g)
    : f $== cat_comp g (cate_fun e^-1$)
    := cate_monic_equiv e _ f _ (p $@ (compose_hV_h g e)^$).

  Definition cate_moveR_Ve {a b c : A} (e : b $<~> c) (f : hom a c) (g : hom a b)
    (p : f $== cat_comp g (cate_fun e))
    : cat_comp f (cate_fun e^-1$) $== g
    := cate_monic_equiv e _ _ g (compose_hV_h f e $@ p).

  Definition cate_moveL_V1 {a b : A} {e : a $<~> b} (f : hom b a)
    (p : cat_comp f (cate_fun e) $== cat_id b)
    : f $== cate_fun e^-1$
    := cate_monic_equiv e _ f _ (p $@ (cate_isretr e)^$).

  Definition cate_moveL_1V {a b : A} {e : a $<~> b} (f : hom b a)
    (p : cat_comp (cate_fun e) f $== cat_id a)
    : f $== cate_fun e^-1$
    := cate_epic_equiv e _ f _ (p $@ (cate_issect e)^$).

  Definition cate_moveR_V1 {a b : A} {e : a $<~> b} (f : hom b a)
    (p : cat_id b $== cat_comp f (cate_fun e))
    : cate_fun e^-1$ $== f
    := cate_monic_equiv e _ _ f (cate_isretr e $@ p).

  Definition cate_moveR_1V {a b : A} {e : a $<~> b} (f : hom b a)
    (p : cat_id a $== cat_comp (cate_fun e) f)
    : cate_fun e^-1$ $== f
    := cate_epic_equiv e _ _ f (cate_issect e $@ p).

  Definition cate_inv2 {a b : A} {e f : a $<~> b} (p : cate_fun e $== cate_fun f)
    : cate_fun e^-1$ $== cate_fun f^-1$
    := cate_moveL_V1 (e := f) _ ((_ $@L p^$) $@ cate_isretr e).

  Definition cate_inv_compose' {a b c : A} (e : a $<~> b) (f : b $<~> c)
    : cate_fun (compose_cate e f)^-1$ $== cat_comp (cate_fun f^-1$) (cate_fun e^-1$)
    := cate_inv_adjointify _ _ _ _.

  Definition cate_inv_compose {a b c : A} (e : a $<~> b) (f : b $<~> c)
    : cate_fun (compose_cate e f)^-1$ $== cate_fun (compose_cate f^-1$ e^-1$)
    := cate_inv_compose' e f $@ compose_cate_funinv _ _.

  Definition cate_inv_V {a b : A} (e : a $<~> b) : cate_fun (e^-1$)^-1$ $== cate_fun e
    := cate_moveR_V1 (e := e^-1$) _ (cate_issect e)^$.

End Movement.
