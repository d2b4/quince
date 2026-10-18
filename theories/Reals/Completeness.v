(** The completeness axiom of the axiomatic reals: every predicate
    [E : R -> HProp] that is merely bounded above and merely inhabited
    has a least upper bound. Least upper bounds are unique, so the
    mere hypotheses give an actual element. This is the tenth axiom of
    [R], beside the nine of Reals/Axioms; the Dedekind-cut model of
    section 2 of the concept map is to prove it under ExcludedMiddle.

    Original: the statement follows the shape of Rocq Stdlib's
    Raxioms.v ([is_upper_bound], [bound], [is_lub], [completeness])
    with HProp-valued predicates and truncated hypotheses; written
    fresh against Coq-HoTT.

    Contents:
    1. Upper bounds and least upper bounds
    2. The completeness axiom
    3. Uniqueness and an example

    Layer: Reals.
    Dependencies: Axioms; Hierarchy Operations, Notations; HoTT Basics,
    Types, Truncations.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms.
Local Open Scope hierarchy_scope.

(** * 1. Upper bounds and least upper bounds *)

Definition is_upper_bound (E : R -> HProp) (m : R) : Type := forall x : R, E x -> x ≤ m.

Definition bound (E : R -> HProp) : Type := merely {m : R & is_upper_bound E m}.

Definition is_lub (E : R -> HProp) (m : R) : Type
  := is_upper_bound E m * (forall b : R, is_upper_bound E b -> m ≤ b).

Global Instance ishprop_is_upper_bound `{Funext} (E : R -> HProp) (m : R)
  : IsHProp (is_upper_bound E m).
Proof. unfold is_upper_bound. exact _. Qed.

Global Instance ishprop_is_lub `{Funext} (E : R -> HProp) (m : R) : IsHProp (is_lub E m).
Proof. unfold is_lub. exact _. Qed.

(** * 2. The completeness axiom *)

Axiom completeness
  : forall E : R -> HProp, bound E -> merely {x : R & E x} -> {m : R & is_lub E m}.

(** * 3. Uniqueness and an example *)

Lemma is_lub_unique (E : R -> HProp) (m m' : R) : is_lub E m -> is_lub E m' -> m = m'.
Proof.
  intros [Hm Hlm] [Hm' Hlm']. exact (Rle_antisym _ _ (Hlm m' Hm') (Hlm' m Hm)).
Qed.

(** The predicate of being [0]. *)
Definition is_zero (x : R) : HProp := Build_HProp (x = 0).

Example is_lub_is_zero : is_lub is_zero 0.
Proof.
  split.
  - intros x p. exact (transport (fun w => w ≤ 0) p^ (Rle_refl 0)).
  - intros b Hb. exact (Hb 0 idpath).
Defined.
