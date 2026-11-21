(** Complements in a bounded lattice: y is a complement of x when
    x ⊔ y = ⊤ and x ⊓ y = ⊥.

    Translated from UniMath.OrderTheory.Lattice.Complement (Langston
    Barrett, 2019, over Catherine Lelay's lattices of 2016) into the
    Coq-HoTT foundation; refounded on 2026-10-17 over the
    [IsBoundedLattice] class.

    Complements need not be unique in a general bounded lattice, so
    [complement x] is a type, not a proposition; uniqueness under
    distributivity is proved in DistributiveLattice.v, and a choice of
    complement for every element is a field of [IsBooleanAlgebra].

    Contents:
    1. Complements [is_complement], [complement]
    2. Negation complements Bool

    Layer: Hierarchy.

    Provenance: UniMath; module UniMath.OrderTheory.Lattice.Complement; commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 35 upstream lines; adapted.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import
  Operations Notations Lattice BoundedLattice.
Local Open Scope hierarchy_scope.

(** * 1. Complements *)

Section Complement.

  Context {A : Type} `{IsBoundedLattice A}.

  Definition is_complement (x y : A) : Type :=
    (x ⊔ y = ⊤) * (x ⊓ y = ⊥).

  Global Instance ishprop_is_complement (x y : A)
    : IsHProp (is_complement x y).
  Proof.
    unfold is_complement. exact _.
  Qed.

  Lemma is_complement_symm (x y : A)
    : is_complement x y -> is_complement y x.
  Proof.
    intros [Ht Hb].
    exact (join_comm y x @ Ht, meet_comm y x @ Hb).
  Qed.

  (** The type of complements of x: a subtype formed once. *)
  Definition complement (x : A) : Type := { y : A & is_complement x y }.

  Definition complement_element {x : A} (y : complement x) : A := y.1.

  Definition complement_top {x : A} (y : complement x)
    : x ⊔ complement_element y = ⊤ := fst y.2.

  Definition complement_bottom {x : A} (y : complement x)
    : x ⊓ complement_element y = ⊥ := snd y.2.

End Complement.

(** * 2. Negation complements Bool *)

Definition bool_complement (b : Bool) : complement b.
Proof.
  exists (negb b). destruct b; split; reflexivity.
Defined. (* data: its value is computed with *)

Example bool_complement_true
  : complement_element (bool_complement true) = false := idpath.
