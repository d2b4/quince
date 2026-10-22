(** Monoid and commutative monoid objects of a monoidal wild
    1-category, and comonoid and cocommutative comonoid objects as
    monoid objects of the opposite, with their laws read at [A]'s
    types. Only the tensor, the associator and the unitors are assumed,
    not the triangle or the pentagon, so the classes apply to every
    flavour of monoidal structure. Section 7's wild categories (e3).

    Composition is diagrammatic, as in [WildCore]: [mo_assoc] reads
    [assoc ; (m (x) 1 ; m) $== 1 (x) m ; m].

    Re-proved from Coq-HoTT Algebra.Categorical.MonoidObject
    ([IsMonoidObject], [IsCommutativeMonoidObject], [IsComonoidObject],
    [Build_IsComonoidObject], [co_comult], [co_counit], [co_coassoc],
    [co_left_counit], [co_right_counit],
    [IsCocommutativeComonoidObject],
    [Build_IsCocommutativeComonoidObject], [co_cco], [cco_cocomm]; the
    module names no author). The opposite's associator and unitors are
    the inverses of [A]'s only up to [cate_buildequiv_fun], so
    [associator_op_inv], [left_unitor_op_inv] and [right_unitor_op_inv]
    name those 2-cells, and the comonoid laws are proved through them.

    Contents:
    1. Monoid objects
    2. Comonoid objects
    3. Examples

    Layer: Categories.
    Dependencies: Categories Category, WildCore, WildOpposite,
    WildEquiv, WildEquivMove, WildEquivInstances, WildBifunctor,
    WildBifunctorCompose, WildNatTrans, WildNatEquiv, WildMonoidal; HoTT
    Basics, Types.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category WildCore WildOpposite WildEquiv WildEquivMove
  WildEquivInstances WildBifunctor WildBifunctorCompose WildNatTrans WildNatEquiv
  WildMonoidal.

Local Open Scope wild_scope.

(** * 1. Monoid objects *)

Section MonoidObject.

  Context {A : Type} (tensor : A -> A -> A) {unit : A}
    `{HasEquivs A, !Is0Bifunctor tensor, !Is1Bifunctor tensor}
    `{!Associator tensor, !LeftUnitor tensor unit, !RightUnitor tensor unit}.

  Class IsMonoidObject (x : A) := {
    mo_mult : tensor x x $-> x ;
    mo_unit : unit $-> x ;
    mo_assoc
      : cat_comp (cate_fun (wild_associator (F := tensor) x x x))
          (cat_comp (fmap10 tensor mo_mult x) mo_mult)
        $== cat_comp (fmap01 tensor x mo_mult) mo_mult ;
    mo_left_unit : cat_comp (fmap10 tensor mo_unit x) mo_mult $== cate_fun (left_unitor x) ;
    mo_right_unit
      : cat_comp (fmap01 tensor x mo_unit) mo_mult $== cate_fun (right_unitor x) }.

  Context `{!Braiding tensor}.

  Class IsCommutativeMonoidObject (x : A) := {
    cmo_mo :: IsMonoidObject x ;
    cmo_comm : cat_comp (braid x x) mo_mult $== mo_mult }.

End MonoidObject.

Arguments IsMonoidObject {A} tensor unit {_ _ _ _ _ _ _ _ _ _ _} x.
Arguments IsCommutativeMonoidObject {A} tensor unit {_ _ _ _ _ _ _ _ _ _ _ _} x.

(** * 2. Comonoid objects *)

Section ComonoidObject.

  Context {A : Type} (tensor : A -> A -> A) (unit : A)
    `{HasEquivs A, !Is0Bifunctor tensor, !Is1Bifunctor tensor}
    `{!Associator tensor, !LeftUnitor tensor unit, !RightUnitor tensor unit}.

  (** A comonoid object is a monoid object in the opposite. *)
  Class IsComonoidObject (x : A)
    := ismonoid_comonoid_op :: IsMonoidObject (A := wild_op A) tensor unit x.

  (** The opposite's associator and unitors, at [A]'s types, are the
      inverses of [A]'s. *)
  Definition associator_op_inv (x : A)
    : @hom (@hom A _ (tensor (tensor x x) x) (tensor x (tensor x x))) (is2graph_hom _ _)
        (cate_fun (wild_associator (A := wild_op A) (F := tensor) x x x))
        (cate_fun (wild_associator (F := tensor) x x x)^-1$)
    := cate_buildequiv_fun _.

  Definition left_unitor_op_inv (x : A)
    : @hom (@hom A _ x (tensor unit x)) (is2graph_hom _ _)
        (cate_fun (left_unitor (A := wild_op A) (F := tensor) (unit := unit) x))
        (cate_fun (left_unitor (F := tensor) (unit := unit) x)^-1$)
    := cate_buildequiv_fun _.

  Definition right_unitor_op_inv (x : A)
    : @hom (@hom A _ x (tensor x unit)) (is2graph_hom _ _)
        (cate_fun (right_unitor (A := wild_op A) (F := tensor) (unit := unit) x))
        (cate_fun (right_unitor (F := tensor) (unit := unit) x)^-1$)
    := cate_buildequiv_fun _.

  Definition Build_IsComonoidObject (x : A) (co_comult : x $-> tensor x x)
    (co_counit : x $-> unit)
    (co_coassoc : cat_comp co_comult
                    (cat_comp (fmap01 tensor x co_comult)
                       (cate_fun (wild_associator (F := tensor) x x x)))
                  $== cat_comp co_comult (fmap10 tensor co_comult x))
    (co_left_counit : cat_comp co_comult
                        (cat_comp (fmap10 tensor co_counit x) (cate_fun (left_unitor x)))
                      $== cat_id x)
    (co_right_counit : cat_comp co_comult
                         (cat_comp (fmap01 tensor x co_counit) (cate_fun (right_unitor x)))
                       $== cat_id x)
    : IsComonoidObject x.
  Proof.
    pose (a := cate_moveR_Ve (wild_associator x x x)
                 (cat_comp co_comult (fmap10 tensor co_comult x))
                 (cat_comp co_comult (fmap01 tensor x co_comult))
                 (cat_assoc_opp _ _ _ $@ co_coassoc)^$).
    pose (l := cate_moveL_Ve (left_unitor x) (cat_comp co_comult (fmap10 tensor co_counit x))
                 (cat_id x) (cat_assoc_opp _ _ _ $@ co_left_counit) $@ cat_idl _).
    pose (r := cate_moveL_Ve (right_unitor x) (cat_comp co_comult (fmap01 tensor x co_counit))
                 (cat_id x) (cat_assoc_opp _ _ _ $@ co_right_counit) $@ cat_idl _).
    snapply Build_IsMonoidObject.
    - exact co_comult.
    - exact co_counit.
    - exact ((_ $@L associator_op_inv x) $@ a).
    - exact (l $@ (left_unitor_op_inv x)^$).
    - exact (r $@ (right_unitor_op_inv x)^$).
  Defined. (* data: a comonoid object, computed with *)

  Definition co_comult {x : A} `{!IsComonoidObject x} : x $-> tensor x x
    := mo_mult (A := wild_op A) tensor (unit := unit) (x := x).

  Definition co_counit {x : A} `{!IsComonoidObject x} : x $-> unit
    := mo_unit (A := wild_op A) tensor (unit := unit) (x := x).

  Definition co_coassoc {x : A} `{!IsComonoidObject x}
    : cat_comp co_comult
        (cat_comp (fmap01 tensor x co_comult) (cate_fun (wild_associator (F := tensor) x x x)))
      $== cat_comp co_comult (fmap10 tensor co_comult x).
  Proof.
    pose (m := mo_assoc (A := wild_op A) tensor (unit := unit) (x := x)).
    pose (m' := m : @hom (@hom A _ x (tensor x (tensor x x))) (is2graph_hom _ _)
                      (cat_comp (cat_comp co_comult (fmap10 tensor co_comult x))
                         (cate_fun (wild_associator (A := wild_op A) (F := tensor) x x x)))
                      (cat_comp co_comult (fmap01 tensor x co_comult))).
    refine (cat_assoc _ _ _ $@ cate_moveR_Me _ _ _ _).
    exact (m'^$ $@ (_ $@L associator_op_inv x)).
  Defined. (* data: a 2-cell, computed with *)

  Definition co_left_counit {x : A} `{!IsComonoidObject x}
    : cat_comp co_comult (cat_comp (fmap10 tensor co_counit x) (cate_fun (left_unitor x)))
      $== cat_id x.
  Proof.
    pose (m := mo_left_unit (A := wild_op A) tensor (unit := unit) (x := x)).
    pose (m' := m : @hom (@hom A _ x (tensor unit x)) (is2graph_hom _ _)
                      (cat_comp co_comult (fmap10 tensor co_counit x))
                      (cate_fun (left_unitor (A := wild_op A) (F := tensor) (unit := unit) x))).
    refine (cat_assoc _ _ _ $@ cate_moveR_Me _ _ _ _).
    exact (m' $@ left_unitor_op_inv x $@ (cat_idl _)^$).
  Defined. (* data: a 2-cell, computed with *)

  Definition co_right_counit {x : A} `{!IsComonoidObject x}
    : cat_comp co_comult (cat_comp (fmap01 tensor x co_counit) (cate_fun (right_unitor x)))
      $== cat_id x.
  Proof.
    pose (m := mo_right_unit (A := wild_op A) tensor (unit := unit) (x := x)).
    pose (m' := m : @hom (@hom A _ x (tensor x unit)) (is2graph_hom _ _)
                      (cat_comp co_comult (fmap01 tensor x co_counit))
                      (cate_fun (right_unitor (A := wild_op A) (F := tensor) (unit := unit) x))).
    refine (cat_assoc _ _ _ $@ cate_moveR_Me _ _ _ _).
    exact (m' $@ right_unitor_op_inv x $@ (cat_idl _)^$).
  Defined. (* data: a 2-cell, computed with *)

  Context `{!Braiding tensor}.

  (** A cocommutative comonoid object is a commutative monoid object in
      the opposite. *)
  Class IsCocommutativeComonoidObject (x : A)
    := iscommutativemonoid_cocommutativecomonoid_op
       :: IsCommutativeMonoidObject (A := wild_op A) tensor unit x.

  Definition Build_IsCocommutativeComonoidObject (x : A) `{!IsComonoidObject x}
    (cco_cocomm : cat_comp co_comult (braid x x) $== co_comult)
    : IsCocommutativeComonoidObject x.
  Proof.
    snapply Build_IsCommutativeMonoidObject.
    - exact _.
    - exact cco_cocomm.
  Defined. (* data: a cocommutative comonoid object, computed with *)

  Global Instance co_cco {x : A} `{!IsCocommutativeComonoidObject x} : IsComonoidObject x
    := cmo_mo (A := wild_op A) tensor (unit := unit) (x := x).

  Definition cco_cocomm {x : A} `{!IsCocommutativeComonoidObject x}
    : cat_comp co_comult (braid x x) $== co_comult
    := cmo_comm (A := wild_op A) tensor (unit := unit) (x := x).

End ComonoidObject.

(** * 3. Examples *)

(** The comultiplication is the multiplication of the opposite. *)
Example co_comult_mo_mult {A : Type} (tensor : A -> A -> A) (unit : A)
  `{HasEquivs A, !Is0Bifunctor tensor, !Is1Bifunctor tensor}
  `{!Associator tensor, !LeftUnitor tensor unit, !RightUnitor tensor unit}
  (x : A) `{C : !IsComonoidObject tensor unit x}
  : co_comult tensor unit (x := x) = mo_mult (A := wild_op A) tensor (IsMonoidObject := C)
  := idpath.
