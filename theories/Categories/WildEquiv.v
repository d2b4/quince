(** Equivalences in wild 1-categories. [HasEquivs A] chooses, for each
    pair of objects, a type of equivalences with an underlying morphism,
    a predicate of being an equivalence, a way to build an equivalence
    from a morphism with the predicate, an inverse with the two
    cancellation 2-cells, and the rule that a morphism with a two-sided
    inverse up to 2-cells is an equivalence. The choice is left open so
    that each wild category can use its own notion (equivalences of
    types, isomorphisms of groups); the bi-invertible morphisms of
    [WildEquivCore] are an instance for every wild 1-category.

    From the class: inverses, identities and composites of
    equivalences, their associativity and unit laws up to 2-cells,
    cancellation and movement laws, equivalences monic and epic, and the
    image of an equivalence under a 1-functor. A path of objects gives
    an equivalence, and a univalent wild 1-category is one where this is
    an equivalence of types.

    Composition is diagrammatic, [cat_comp f g] for f then g, and
    [compose_cate f g] composes equivalences in the same order. The
    cancellation lemmas are named by their diagrammatic composites as in
    [WildGroupoid] ([compose_hh_V] for [cat_comp (cat_comp f g) g^-1]);
    the movement lemmas keep Coq-HoTT's names, which read Coq-HoTT's
    right-to-left composites, so [cate_moveL_eM] turns
    [cat_comp e^-1 f $== g] into [f $== cat_comp e g]. Coq-HoTT proves
    half of the lemmas from the other half in the opposite category;
    here each is proved directly.

    Re-proved from Coq-HoTT WildCat.Equiv ([HasEquivs], [CatEquiv],
    [cate_fun], [CatIsEquiv], [Build_CatEquiv], [catie_adjointify],
    [cate_adjointify], [cate_inv], [cate_issect], [cate_isretr],
    [cate_inverse_sect], [cate_inverse_retr], [cate_inv_adjointify],
    [catie_id], [id_cate], [catie_homotopic], [compose_catie],
    [compose_catie'], [compose_cate] and its laws, [compose_V_hh] and
    the other cancellations, [cate_monic_equiv], [cate_epic_equiv], the
    [cate_move] lemmas, [cate_inv2], [cate_inv_compose],
    [cate_inv_compose'], [cate_inv_V], [iemap], [emap] and its laws,
    [cat_equiv_path], [IsUnivalent1Cat], [cat_path_equiv]; the module
    names no author). Equivalences carry no coercion to morphisms, so
    [cate_fun] is written out.

    Contents:
    1. The class [HasEquivs]
    2. Inverses
    3. Identities and composites
    4. Cancellation and movement
    5. Functors on equivalences
    6. Univalent wild 1-categories

    Layer: Categories.
    Dependencies: Categories Category, WildCore, WildGroupoid; HoTT Basics.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category WildCore WildGroupoid.

Local Open Scope wild_scope.

(** * 1. The class [HasEquivs] *)

Class HasEquivs (A : Type) `{Is1Cat A} := {
  CatEquiv' : A -> A -> Type ;
  CatIsEquiv' : forall a b : A, hom a b -> Type ;
  cate_fun' : forall a b : A, CatEquiv' a b -> hom a b ;
  cate_isequiv' : forall (a b : A) (f : CatEquiv' a b), CatIsEquiv' a b (cate_fun' a b f) ;
  cate_buildequiv' : forall (a b : A) (f : hom a b), CatIsEquiv' a b f -> CatEquiv' a b ;
  cate_buildequiv_fun' : forall (a b : A) (f : hom a b) (fe : CatIsEquiv' a b f),
    cate_fun' a b (cate_buildequiv' a b f fe) $== f ;
  cate_inv' : forall a b : A, CatEquiv' a b -> hom b a ;
  cate_issect' : forall (a b : A) (f : CatEquiv' a b),
    cat_comp (cate_fun' a b f) (cate_inv' a b f) $== cat_id a ;
  cate_isretr' : forall (a b : A) (f : CatEquiv' a b),
    cat_comp (cate_inv' a b f) (cate_fun' a b f) $== cat_id b ;
  catie_adjointify' : forall (a b : A) (f : hom a b) (g : hom b a),
    cat_comp g f $== cat_id b -> cat_comp f g $== cat_id a -> CatIsEquiv' a b f }.

Definition CatEquiv {A : Type} `{HasEquivs A} (a b : A) : Type := CatEquiv' a b.
Notation "a $<~> b" := (CatEquiv a b) : wild_scope.
Arguments CatEquiv : simpl never.

Definition cate_fun {A : Type} `{HasEquivs A} {a b : A} (f : a $<~> b) : hom a b
  := cate_fun' a b f.

(** Being an equivalence, as a class. *)
Class CatIsEquiv {A : Type} `{HasEquivs A} {a b : A} (f : hom a b)
  := catisequiv : CatIsEquiv' a b f.

Global Instance cate_isequiv {A : Type} `{HasEquivs A} {a b : A} (f : a $<~> b)
  : CatIsEquiv (cate_fun f)
  := cate_isequiv' a b f.

Definition Build_CatEquiv {A : Type} `{HasEquivs A} {a b : A} (f : hom a b)
  {fe : CatIsEquiv f}
  : a $<~> b
  := cate_buildequiv' a b f fe.

Definition cate_buildequiv_fun {A : Type} `{HasEquivs A} {a b : A} (f : hom a b)
  {fe : CatIsEquiv f}
  : cate_fun (Build_CatEquiv f) $== f
  := cate_buildequiv_fun' a b f fe.

Definition catie_adjointify {A : Type} `{HasEquivs A} {a b : A} (f : hom a b) (g : hom b a)
  (r : cat_comp g f $== cat_id b) (s : cat_comp f g $== cat_id a)
  : CatIsEquiv f
  := catie_adjointify' a b f g r s.

Definition cate_adjointify {A : Type} `{HasEquivs A} {a b : A} (f : hom a b) (g : hom b a)
  (r : cat_comp g f $== cat_id b) (s : cat_comp f g $== cat_id a)
  : a $<~> b
  := Build_CatEquiv f (fe := catie_adjointify f g r s).

(** * 2. Inverses *)

Definition cate_inv {A : Type} `{HasEquivs A} {a b : A} (f : a $<~> b) : b $<~> a
  := cate_adjointify (cate_inv' a b f) (cate_fun f) (cate_issect' a b f) (cate_isretr' a b f).
Notation "f ^-1$" := (cate_inv f) : wild_scope.

Section Inverses.

  Context {A : Type} `{HasEquivs A}.

  Definition cate_issect {a b : A} (f : a $<~> b)
    : cat_comp (cate_fun f) (cate_fun f^-1$) $== cat_id a
    := (cate_fun f $@L cate_buildequiv_fun _) $@ cate_issect' a b f.

  Definition cate_isretr {a b : A} (f : a $<~> b)
    : cat_comp (cate_fun f^-1$) (cate_fun f) $== cat_id b
    := (cate_buildequiv_fun _ $@R cate_fun f) $@ cate_isretr' a b f.

  (** An inverse is determined by either cancellation. *)
  Definition cate_inverse_sect {a b : A} (f : a $<~> b) (g : hom b a)
    (p : cat_comp g (cate_fun f) $== cat_id b)
    : cate_fun f^-1$ $== g
    := (cat_idl _)^$ $@ (p^$ $@R _) $@ cat_assoc_opp g (cate_fun f) _
         $@ (g $@L cate_issect f) $@ cat_idr g.

  Definition cate_inverse_retr {a b : A} (f : a $<~> b) (g : hom b a)
    (p : cat_comp (cate_fun f) g $== cat_id a)
    : cate_fun f^-1$ $== g
    := (cat_idr _)^$ $@ (_ $@L p^$) $@ cat_assoc _ (cate_fun f) g
         $@ (cate_isretr f $@R g) $@ cat_idl g.

  Definition cate_inv_adjointify {a b : A} (f : hom a b) (g : hom b a)
    (r : cat_comp g f $== cat_id b) (s : cat_comp f g $== cat_id a)
    : cate_fun (cate_adjointify f g r s)^-1$ $== g
    := cate_inverse_sect _ g ((g $@L cate_buildequiv_fun f) $@ r).

End Inverses.

(** * 3. Identities and composites *)

Global Instance catie_id {A : Type} `{HasEquivs A} (a : A) : CatIsEquiv (cat_id a)
  := catie_adjointify (cat_id a) (cat_id a) (cat_idl _) (cat_idr _).

Definition id_cate {A : Type} `{HasEquivs A} (a : A) : a $<~> a := Build_CatEquiv (cat_id a).

Global Instance reflexive_cate {A : Type} `{HasEquivs A} : Reflexive (@CatEquiv A _ _ _ _ _ _)
  := id_cate.

Global Instance symmetric_cate {A : Type} `{HasEquivs A} : Symmetric (@CatEquiv A _ _ _ _ _ _)
  := fun a b f => f^-1$.

Section Composites.

  Context {A : Type} `{HasEquivs A}.

  Definition catie_homotopic {a b : A} (f : hom a b) `{!CatIsEquiv f} {g : hom a b}
    (p : f $== g)
    : CatIsEquiv g
    := catie_adjointify g (cate_fun (Build_CatEquiv f)^-1$)
         ((_ $@L p^$) $@ (_ $@L (cate_buildequiv_fun f)^$) $@ cate_isretr _)
         ((p^$ $@R _) $@ ((cate_buildequiv_fun f)^$ $@R _) $@ cate_issect _).

  Definition compose_catie_isretr {a b c : A} (f : a $<~> b) (g : b $<~> c)
    : cat_comp (cat_comp (cate_fun g^-1$) (cate_fun f^-1$)) (cat_comp (cate_fun f) (cate_fun g))
      $== cat_id c
    := cat_assoc_opp _ _ _ $@ (_ $@L cat_assoc _ _ _)
         $@ (_ $@L (cate_isretr f $@R _)) $@ (_ $@L cat_idl _) $@ cate_isretr g.

  Definition compose_catie_issect {a b c : A} (f : a $<~> b) (g : b $<~> c)
    : cat_comp (cat_comp (cate_fun f) (cate_fun g)) (cat_comp (cate_fun g^-1$) (cate_fun f^-1$))
      $== cat_id a
    := cat_assoc_opp _ _ _ $@ (_ $@L cat_assoc _ _ _)
         $@ (_ $@L (cate_issect g $@R _)) $@ (_ $@L cat_idl _) $@ cate_issect f.

  Global Instance compose_catie {a b c : A} (f : a $<~> b) (g : b $<~> c)
    : CatIsEquiv (cat_comp (cate_fun f) (cate_fun g))
    := catie_adjointify _ (cat_comp (cate_fun g^-1$) (cate_fun f^-1$))
         (compose_catie_isretr f g) (compose_catie_issect f g).

  Global Instance compose_catie' {a b c : A} (f : hom a b) `{!CatIsEquiv f}
    (g : hom b c) `{!CatIsEquiv g}
    : CatIsEquiv (cat_comp f g)
    := catie_homotopic _ (cate_buildequiv_fun f $@@ cate_buildequiv_fun g).

  (** The composite of equivalences, [f] then [g]. *)
  Definition compose_cate {a b c : A} (f : a $<~> b) (g : b $<~> c) : a $<~> c
    := Build_CatEquiv (cat_comp (cate_fun f) (cate_fun g)).

  Definition compose_cate_fun {a b c : A} (f : a $<~> b) (g : b $<~> c)
    : cate_fun (compose_cate f g) $== cat_comp (cate_fun f) (cate_fun g)
    := cate_buildequiv_fun _.

  Definition compose_cate_funinv {a b c : A} (f : a $<~> b) (g : b $<~> c)
    : cat_comp (cate_fun f) (cate_fun g) $== cate_fun (compose_cate f g)
    := (compose_cate_fun f g)^$.

  Definition id_cate_fun (a : A) : cate_fun (id_cate a) $== cat_id a
    := cate_buildequiv_fun _.

  Definition compose_cate_assoc {a b c d : A} (f : a $<~> b) (g : b $<~> c) (h : c $<~> d)
    : cate_fun (compose_cate f (compose_cate g h)) $== cate_fun (compose_cate (compose_cate f g) h)
    := compose_cate_fun f _ $@ (cate_fun f $@L compose_cate_fun g h)
         $@ cat_assoc (cate_fun f) (cate_fun g) (cate_fun h)
         $@ (compose_cate_funinv f g $@R cate_fun h) $@ compose_cate_funinv _ h.

  Definition compose_cate_assoc_opp {a b c d : A} (f : a $<~> b) (g : b $<~> c) (h : c $<~> d)
    : cate_fun (compose_cate (compose_cate f g) h) $== cate_fun (compose_cate f (compose_cate g h))
    := (compose_cate_assoc f g h)^$.

  Definition compose_cate_idl {a b : A} (f : a $<~> b)
    : cate_fun (compose_cate (id_cate a) f) $== cate_fun f
    := compose_cate_fun _ f $@ (id_cate_fun a $@R cate_fun f) $@ cat_idl _.

  Definition compose_cate_idr {a b : A} (f : a $<~> b)
    : cate_fun (compose_cate f (id_cate b)) $== cate_fun f
    := compose_cate_fun f _ $@ (cate_fun f $@L id_cate_fun b) $@ cat_idr _.

End Composites.

Global Instance transitive_cate {A : Type} `{HasEquivs A} : Transitive (@CatEquiv A _ _ _ _ _ _)
  := fun a b c f g => compose_cate f g.

(** * 4. Cancellation and movement *)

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

(** * 5. Functors on equivalences *)

Section Functors.

  Context {A B : Type} `{HasEquivs A} `{HasEquivs B} (F : A -> B)
    `{!Is0Functor F, !Is1Functor F}.

  Global Instance iemap {a b : A} (f : a $<~> b) : CatIsEquiv (fmap F (cate_fun f))
    := catie_adjointify (fmap F (cate_fun f)) (fmap F (cate_fun f^-1$))
         ((fmap_comp F _ _)^$ $@ fmap2 F (cate_isretr f) $@ fmap_id F b)
         ((fmap_comp F _ _)^$ $@ fmap2 F (cate_issect f) $@ fmap_id F a).

  Definition emap {a b : A} (f : a $<~> b) : F a $<~> F b
    := Build_CatEquiv (fmap F (cate_fun f)).

  Definition emap_id {a : A} : cate_fun (emap (id_cate a)) $== cate_fun (id_cate (F a))
    := cate_buildequiv_fun _ $@ fmap2 F (id_cate_fun a) $@ fmap_id F a
         $@ (id_cate_fun (F a))^$.

  Definition emap_compose {a b c : A} (f : a $<~> b) (g : b $<~> c)
    : cate_fun (emap (compose_cate f g)) $== cat_comp (fmap F (cate_fun f)) (fmap F (cate_fun g))
    := cate_buildequiv_fun _ $@ fmap2 F (compose_cate_fun f g) $@ fmap_comp F _ _.

  Definition emap_compose' {a b c : A} (f : a $<~> b) (g : b $<~> c)
    : cate_fun (emap (compose_cate f g)) $== cate_fun (compose_cate (emap f) (emap g))
    := emap_compose f g
         $@ ((compose_cate_fun _ _) $@ (cate_buildequiv_fun _ $@@ cate_buildequiv_fun _))^$.

  Definition emap_inv {a b : A} (e : a $<~> b)
    : cate_fun (emap e)^-1$ $== cate_fun (emap e^-1$)
    := cate_inv_adjointify _ _ _ _ $@ (cate_buildequiv_fun _)^$.

  Definition emap_inv' {a b : A} (e : a $<~> b)
    : cate_fun (emap e)^-1$ $== fmap F (cate_fun e^-1$)
    := emap_inv e $@ cate_buildequiv_fun _.

End Functors.

(** * 6. Univalent wild 1-categories *)

Definition cat_equiv_path {A : Type} `{HasEquivs A} (a b : A) : a = b -> a $<~> b
  := fun p => match p with idpath => id_cate a end.

Example cat_equiv_path_idpath {A : Type} `{HasEquivs A} (a : A)
  : cat_equiv_path a a idpath = id_cate a
  := idpath.

Class IsUnivalent1Cat (A : Type) `{HasEquivs A}
  := isequiv_cat_equiv_path :: forall a b : A, IsEquiv (cat_equiv_path a b).

Definition cat_path_equiv {A : Type} `{IsUnivalent1Cat A} (a b : A) : a $<~> b -> a = b
  := (cat_equiv_path a b)^-1.
