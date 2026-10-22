(** Comonoid objects of the opposite: a comonoid object of [wild_op A]
    is a monoid object of [A], and a cocommutative one a commutative
    one. Each law of the comonoid, read at [A]'s types, is the monoid's
    law with an inverse associator or unitor, which moves across with
    the [cate_move] lemmas of [WildEquiv]. Section 7's wild categories
    (e3).

    Composition is diagrammatic, as in [WildCore].

    Re-proved from Coq-HoTT Algebra.Categorical.MonoidObject
    ([mo_co_op], [cmo_coco_op]; the module names no author). Coq-HoTT
    applies the move lemmas to the opposite's components directly;
    here each is first rewritten to the inverse of [A]'s, with
    [associator_op_inv] and its unitor analogues from
    [WildMonoidObject], and the comonoid's laws are read at [A]'s types
    through explicit casts.

    Contents:
    1. Comonoid objects of the opposite
    2. Example

    Layer: Categories.
    Dependencies: Categories Category, WildCore, WildOpposite,
    WildEquiv, WildEquivMove, WildEquivInstances, WildBifunctor,
    WildBifunctorCompose, WildNatTrans, WildNatEquiv, WildMonoidal,
    WildMonoidObject; HoTT Basics, Types.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category WildCore WildOpposite WildEquiv WildEquivMove
  WildEquivInstances WildBifunctor WildBifunctorCompose WildNatTrans WildNatEquiv
  WildMonoidal WildMonoidObject.

Local Open Scope wild_scope.

(** * 1. Comonoid objects of the opposite *)

(** A comonoid object of [wild_op A] is a monoid object of [A]: each law
    of the comonoid, read at [A]'s types, is the monoid's with an
    inverse associator or unitor, which moves across. *)
Definition mo_co_op {A : Type} {tensor : A -> A -> A} {unit : A}
  `{HasEquivs A, !Is0Bifunctor tensor, !Is1Bifunctor tensor}
  `{!Associator tensor, !LeftUnitor tensor unit, !RightUnitor tensor unit}
  {x : A} `{C : !IsComonoidObject (A := wild_op A) tensor unit x}
  : IsMonoidObject tensor unit x.
Proof.
  pose (m := (co_comult (A := wild_op A) tensor unit (x := x) : @hom A _ (tensor x x) x)).
  pose (u := (co_counit (A := wild_op A) tensor unit (x := x) : @hom A _ unit x)).
  pose (a := (cate_fun (wild_associator (A := wild_op A) (F := tensor) x x x)
              : @hom A _ (tensor (tensor x x) x) (tensor x (tensor x x)))).
  pose (l := (cate_fun (left_unitor (A := wild_op A) (F := tensor) (unit := unit) x)
              : @hom A _ x (tensor unit x))).
  pose (r := (cate_fun (right_unitor (A := wild_op A) (F := tensor) (unit := unit) x)
              : @hom A _ x (tensor x unit))).
  pose (ca := co_coassoc (A := wild_op A) tensor unit (x := x) (IsComonoidObject0 := C)
              : @hom (@hom A _ (tensor (tensor x x) x) x) (is2graph_hom _ _)
                  (cat_comp (cat_comp a (fmap01 tensor x m)) m) (cat_comp (fmap10 tensor m x) m)).
  pose (cl := co_left_counit (A := wild_op A) tensor unit (x := x) (IsComonoidObject0 := C)
              : @hom (@hom A _ x x) (is2graph_hom _ _)
                  (cat_comp (cat_comp l (fmap10 tensor u x)) m) (cat_id x)).
  pose (cr := co_right_counit (A := wild_op A) tensor unit (x := x) (IsComonoidObject0 := C)
              : @hom (@hom A _ x x) (is2graph_hom _ _)
                  (cat_comp (cat_comp r (fmap01 tensor x u)) m) (cat_id x)).
  snapply Build_IsMonoidObject.
  - exact m.
  - exact u.
  - exact (cate_moveR_eM (wild_associator x x x) _ _
             (ca^$ $@ (((associator_op_inv tensor x $@R _) $@R _) $@ cat_assoc_opp _ _ _))).
  - exact (cate_moveL_eM (left_unitor x) _ (cat_id x)
             (cat_assoc _ _ _ $@ (((left_unitor_op_inv tensor unit x)^$ $@R _) $@R _) $@ cl)
           $@ cat_idr _).
  - exact (cate_moveL_eM (right_unitor x) _ (cat_id x)
             (cat_assoc _ _ _ $@ (((right_unitor_op_inv tensor unit x)^$ $@R _) $@R _) $@ cr)
           $@ cat_idr _).
Defined. (* data: a monoid object, computed with *)

(** A cocommutative comonoid object of [wild_op A] is a commutative
    monoid object of [A]. *)
Definition cmo_coco_op {A : Type} {tensor : A -> A -> A} {unit : A}
  `{HasEquivs A, !Is0Bifunctor tensor, !Is1Bifunctor tensor}
  `{!Associator tensor, !LeftUnitor tensor unit, !RightUnitor tensor unit, !Braiding tensor}
  {x : A} `{C : !IsCocommutativeComonoidObject (A := wild_op A) tensor unit x}
  : IsCommutativeMonoidObject tensor unit x.
Proof.
  snapply Build_IsCommutativeMonoidObject.
  - exact (mo_co_op (C := co_cco (A := wild_op A) tensor unit)).
  - exact (cco_cocomm (A := wild_op A) tensor unit).
Defined. (* data: a commutative monoid object, computed with *)

(** * 2. Example *)

(** The multiplication is the comultiplication of the comonoid. *)
Example mo_co_op_mult {A : Type} {tensor : A -> A -> A} {unit : A}
  `{HasEquivs A, !Is0Bifunctor tensor, !Is1Bifunctor tensor}
  `{!Associator tensor, !LeftUnitor tensor unit, !RightUnitor tensor unit}
  {x : A} `{C : !IsComonoidObject (A := wild_op A) tensor unit x}
  : mo_mult tensor (IsMonoidObject := mo_co_op (C := C))
    = co_comult (A := wild_op A) tensor unit (IsComonoidObject0 := C)
  := idpath.
