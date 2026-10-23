(** The completeness axiom of the axiomatic reals: every predicate
    [E : R -> HProp] that is merely bounded above and merely inhabited
    has a least upper bound. Least upper bounds are unique, so the
    mere hypotheses give an actual element. This is the tenth axiom of
    [R], beside the nine of Reals/Axioms, Derived; the Dedekind-cut model of
    section 2 of the concept map is to prove it under ExcludedMiddle.

    The predicates are [Hierarchy/CompleteField]'s at [R]:
    [is_upper_bound] and [is_lub] are abbreviations of
    [is_upper_bound_pred] and [is_lub_pred], so a lemma about least
    upper bounds in a complete field applies here as stated, and the
    [IsHProp] instances and uniqueness ([is_lub_pred_unique]) are
    proved there once.

    Original: the statement follows the shape of Rocq Stdlib's
    Raxioms.v ([is_upper_bound], [bound], [is_lub], [completeness])
    with HProp-valued predicates and truncated hypotheses; written
    fresh against Coq-HoTT.

    Contents:
    1. Upper bounds and least upper bounds
    2. The completeness axiom
    3. An example

    Layer: Reals.
    Dependencies: Axioms; Hierarchy Operations, Notations,
    CompleteField; HoTT Basics, Types, Truncations.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations CompleteField.
From Quince.Reals Require Import Axioms Derived.
Local Open Scope hierarchy_scope.

(** * 1. Upper bounds and least upper bounds *)

Notation is_upper_bound := (@is_upper_bound_pred R R_le).

Notation is_lub := (@is_lub_pred R R_le).

Definition bound (E : R -> HProp) : Type := merely {m : R & is_upper_bound E m}.

(** * 2. The completeness axiom *)

Axiom completeness
  : forall E : R -> HProp, bound E -> merely {x : R & E x} -> {m : R & is_lub E m}.

(** * 3. An example *)

(** The predicate of being [0]. *)
Definition is_zero (x : R) : HProp := Build_HProp (x = 0).

Example is_lub_is_zero : is_lub is_zero 0.
Proof.
  split.
  - intros x p. exact (transport (fun w => w ≤ 0) p^ (Rle_refl 0)).
  - intros b Hb. exact (Hb 0 idpath).
Qed.
