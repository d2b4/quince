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
    equivalences, and their associativity and unit laws up to 2-cells.
    The cancellation and movement laws are in [WildEquivMove]; the image
    of an equivalence under a 1-functor and univalent wild 1-categories
    are in [WildEquivFunctor].

    Composition is diagrammatic, [cat_comp f g] for f then g, and
    [compose_cate f g] composes equivalences in the same order.
    Coq-HoTT proves half of the lemmas from the other half in the
    opposite category; here each is proved directly.

    Re-proved from Coq-HoTT WildCat.Equiv ([HasEquivs], [CatEquiv],
    [cate_fun], [CatIsEquiv], [Build_CatEquiv], [catie_adjointify],
    [cate_adjointify], [cate_inv], [cate_issect], [cate_isretr],
    [cate_inverse_sect], [cate_inverse_retr], [cate_inv_adjointify],
    [catie_id], [id_cate], [catie_homotopic], [compose_catie],
    [compose_catie'], [compose_cate] and its laws; the module names no
    author).
    Equivalences carry no coercion to morphisms, so [cate_fun] is
    written out.

    Contents:
    1. The class [HasEquivs]
    2. Inverses
    3. Identities and composites

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.WildCat.Equiv (`HasEquivs`, inverses,
    identities and composites); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 719 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category WildCore.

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
