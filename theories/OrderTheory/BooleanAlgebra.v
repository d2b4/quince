(** Boolean algebras: distributive bounded lattices in which every
    element has a complement.

    Translated from UniMath.OrderTheory.Lattice.Boolean
    (Catherine Lelay, 2016) into the Coq-HoTT foundation.  The
    upstream file's final lemma (every Boolean algebra is a Heyting
    algebra) is aborted upstream and is not ported.

    Because complements are unique in a distributive lattice, being
    Boolean is a proposition.

    Contents:
    1. The Boolean property [is_boolean] and [BooleanAlgebra]
    2. Accessors: the complement operation and its laws
    3. Double complement
    4. Bool as a Boolean algebra

    Layer: OrderTheory.
    Dependencies: Lattice, BoundedLattice, Complement,
    DistributiveLattice, HoTT Basics, Types.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.OrderTheory Require Import
  Lattice BoundedLattice Complement DistributiveLattice.

Local Open Scope lattice_scope.

(** * 1. The Boolean property *)

Definition is_boolean (L : BoundedLattice) : Type :=
  { _ : is_distributive L & complemented_structure L }.

Global Instance ishprop_is_boolean `{Funext} (L : BoundedLattice)
  : IsHProp (is_boolean L).
Proof.
  snapply istrunc_sigma.
  - exact _.
  - intro distr.
    pose proof (ishprop_complement L distr) as Hc.
    exact _.
Qed.

Definition Build_is_boolean {L : BoundedLattice}
    (distr : is_distributive L) (c : complemented_structure L)
  : is_boolean L := (distr; c).

Record BooleanAlgebra := {
  boolean_algebra :> BoundedLattice ;
  boolean_algebra_is_boolean : is_boolean boolean_algebra
}.

(** * 2. Accessors *)

Section BooleanAlgebraAccessors.

  Context (B : BooleanAlgebra).

  Definition ba_distributive : is_distributive B :=
    (boolean_algebra_is_boolean B).1.

  Definition ba_distributive_lattice : DistributiveLattice :=
    Build_DistributiveLattice B ba_distributive.

  Definition ba_complement (x : B) : complement x :=
    (boolean_algebra_is_boolean B).2 x.

  (** The complement operation. *)
  Definition ba_not (x : B) : B := complement_element (ba_complement x).

  Lemma ba_join_not : forall x : B, x ⊔ ba_not x = ⊤.
  Proof.
    intro x. exact (complement_top (ba_complement x)).
  Qed.

  Lemma ba_meet_not : forall x : B, x ⊓ ba_not x = ⊥.
  Proof.
    intro x. exact (complement_bottom (ba_complement x)).
  Qed.

  (** * 3. Double complement *)

  Lemma ba_not_not : forall x : B, ba_not (ba_not x) = x.
  Proof.
    intro x.
    apply (is_complement_unique B ba_distributive (ba_not x)).
    - exact (ba_complement (ba_not x)).2.
    - apply is_complement_symm. exact (ba_complement x).2.
  Qed.

End BooleanAlgebraAccessors.

(** * 4. Bool as a Boolean algebra *)

Definition bool_boolean_algebra : BooleanAlgebra :=
  Build_BooleanAlgebra bool_bounded_lattice
    (Build_is_boolean (L := bool_bounded_lattice)
       bool_distributive bool_complemented).

Example bool_not_true : ba_not bool_boolean_algebra true = false := idpath.
