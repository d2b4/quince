(** Upper bounds and least upper bounds of a family under a relation.

    Translated from UniMath.OrderTheory.DCPOs.Core.Basics
    (Tom de Jong) into the Coq-HoTT foundation; split from
    [OrderTheory/DCPOs] on 2026-10-22 (known defect S3-5), so a file
    that needs least upper bounds but not DCPOs can cite them alone.

    Contents:
    1. Upper bounds and least upper bounds, over [CompleteLattice]'s
       upper bounds; the record [Lub]
    2. Uniqueness of least upper bounds; in a partial order [Lub] is a
       mere proposition

    Layer: OrderTheory.

    Provenance: UniMath; module UniMath.OrderTheory.DCPOs.Core.Basics (upper
    and least upper bounds, `eq_lub`); commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 413 upstream lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import CompleteLattice.

(** * 1. Upper bounds and least upper bounds *)

Section UpperBounds.

  Context `{Funext}.
  Context {X : Type} (R : Relation X) `{!PreOrder R}.
  Context `{forall x y, IsHProp (R x y)}.
  Context {I : Type} (D : I -> X).

  Definition is_upperbound (x : X) : Type :=
    @is_upper_bound X R I D x.

  Definition is_least_upperbound (x : X) : Type :=
    is_upperbound x * (forall y, is_upperbound y -> R x y).

  Global Instance ishprop_is_upperbound (x : X) : IsHProp (is_upperbound x).
  Proof.
    unfold is_upperbound. exact _.
  Qed.

  Global Instance ishprop_is_least_upperbound (x : X)
    : IsHProp (is_least_upperbound x).
  Proof.
    unfold is_least_upperbound. exact _.
  Qed.

  Definition lub_is_ub {x : X} (Hx : is_least_upperbound x)
    : is_upperbound x := fst Hx.

  Definition lub_is_least {x : X} (Hx : is_least_upperbound x)
      {y : X} (Hy : is_upperbound y) : R x y := snd Hx y Hy.

End UpperBounds.

Arguments is_upperbound {X} R {I} D x.
Arguments is_least_upperbound {X} R {I} D x.
Arguments lub_is_ub {X R I D x} Hx.
Arguments lub_is_least {X R I D x} Hx {y} Hy.

(** The type of least upper bounds, as a record with named projections
    (standards: hierarchy.md, "Sigma types are not packaging"). *)
Record Lub {X : Type} (R : Relation X) {I : Type} (D : I -> X) := {
  lub_element : X ;
  lub_property : is_least_upperbound R D lub_element
}.

Arguments Build_Lub {X R I D} _ _.
Arguments lub_element {X R I D} _.
Arguments lub_property {X R I D} _.

Example lub_element_build {X : Type} (R : Relation X) {I : Type} (D : I -> X)
    (x : X) (Hx : is_least_upperbound R D x)
  : lub_element (Build_Lub x Hx) = x
  := idpath.

(** * 2. Uniqueness of least upper bounds *)

Section LubUnique.

  Context `{Funext}.
  Context {X : Type} (R : Relation X) `{!PreOrder R}.
  Context `{forall x y, IsHProp (R x y)}.
  Context (antisymm : forall x y : X, R x y -> R y x -> x = y).
  Context {I : Type} (D : I -> X).

  Lemma eq_lub {x y : X}
      (Hx : is_least_upperbound R D x)
      (Hy : is_least_upperbound R D y)
    : x = y.
  Proof.
    apply antisymm.
    - exact (lub_is_least Hx (lub_is_ub Hy)).
    - exact (lub_is_least Hy (lub_is_ub Hx)).
  Qed.

  (** In a partial order, the type of least upper bounds is a mere
      proposition. *)
  Definition issig_lub : { x : X & is_least_upperbound R D x } <~> Lub R D
    := ltac:(issig).

  Global Instance ishprop_lub : IsHProp (Lub R D).
  Proof.
    refine (istrunc_equiv_istrunc _ issig_lub).
    apply hprop_allpath. intros [x Hx] [y Hy].
    apply path_sigma_hprop. exact (eq_lub Hx Hy).
  Qed.

End LubUnique.
