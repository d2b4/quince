(** Complements in a bounded lattice: y is a complement of x when
    x ⊔ y = ⊤ and x ⊓ y = ⊥.

    Translated from UniMath.OrderTheory.Lattice.Complement
    (Catherine Lelay, 2016) into the Coq-HoTT foundation.

    Complements need not be unique in a general bounded lattice, so
    [complement x] is a type, not a proposition; uniqueness under
    distributivity is proved in DistributiveLattice.v.

    Contents:
    1. Complements [is_complement], [complement]
    2. Complemented lattices [complemented_structure]
    3. Negation complements Bool

    Layer: OrderTheory.
    Dependencies: Lattice, BoundedLattice, HoTT Basics, Types.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.OrderTheory Require Import Lattice BoundedLattice.

Local Open Scope lattice_scope.

(** * 1. Complements *)

Section Complement.

  Context (L : BoundedLattice).

  Definition is_complement (x y : L) : Type :=
    (x ⊔ y = ⊤) * (x ⊓ y = ⊥).

  Global Instance ishprop_is_complement (x y : L)
    : IsHProp (is_complement x y).
  Proof.
    unfold is_complement. exact _.
  Qed.

  Lemma is_complement_symm (x y : L)
    : is_complement x y -> is_complement y x.
  Proof.
    intros [Ht Hb].
    exact (join_comm L y x @ Ht, meet_comm L y x @ Hb).
  Qed.

  (** The type of complements of x. *)
  Definition complement (x : L) : Type := { y : L & is_complement x y }.

  Definition complement_element {x : L} (y : complement x) : L := y.1.

  Definition complement_top {x : L} (y : complement x)
    : x ⊔ complement_element y = ⊤ := fst y.2.

  Definition complement_bottom {x : L} (y : complement x)
    : x ⊓ complement_element y = ⊥ := snd y.2.

  (** * 2. Complemented lattices *)

  (** A choice of complement for every element.  This is not a
      proposition in general. *)
  Definition complemented_structure : Type := forall x : L, complement x.

End Complement.

Arguments is_complement {L} x y.
Arguments complement {L} x.
Arguments complement_element {L x} y.
Arguments complement_top {L x} y.
Arguments complement_bottom {L x} y.

(** * 3. Negation complements Bool *)

Definition bool_complement (b : Bool)
  : complement (L := bool_bounded_lattice) b.
Proof.
  exists (negb b). destruct b; split; reflexivity.
Defined.

Example bool_complement_true
  : complement_element (bool_complement true) = false := idpath.

Definition bool_complemented : complemented_structure bool_bounded_lattice
  := bool_complement.
