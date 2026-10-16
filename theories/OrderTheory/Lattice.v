(** Lattices: sets with meet and join satisfying associativity,
    commutativity, and absorption laws.

    Translated from UniMath.OrderTheory.Lattice.Lattice
    (Catherine Lelay, 2016) into the Coq-HoTT foundation.

    A lattice is an hSet with two binary operations (meet, join) that
    are each associative and commutative, and satisfy the two
    absorption laws: meet x (join x y) = x and join x (meet x y) = x.

    From these axioms we derive a partial order: x <= y iff meet x y = x.

    Contents:
    1. Lattice definition [Lattice]
    2. Accessor lemmas (idempotence, etc.)
    3. Derived partial order [lattice_le]
    4. Meet/join interaction with the order
    5. The dual lattice

    Layer: OrderTheory.
    Dependencies: HoTT Basics, Types.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.

(** * 1. Lattice definition *)

Record Lattice := {
  lattice_carrier :> Type ;
  lattice_isset : IsHSet lattice_carrier ;
  lattice_meet : lattice_carrier -> lattice_carrier -> lattice_carrier ;
  lattice_join : lattice_carrier -> lattice_carrier -> lattice_carrier ;
  meet_assoc : forall x y z, lattice_meet x (lattice_meet y z) =
                              lattice_meet (lattice_meet x y) z ;
  meet_comm : forall x y, lattice_meet x y = lattice_meet y x ;
  join_assoc : forall x y z, lattice_join x (lattice_join y z) =
                              lattice_join (lattice_join x y) z ;
  join_comm : forall x y, lattice_join x y = lattice_join y x ;
  meet_absorb : forall x y, lattice_meet x (lattice_join x y) = x ;
  join_absorb : forall x y, lattice_join x (lattice_meet x y) = x
}.

Existing Instance lattice_isset.

Arguments lattice_meet {_} _ _.
Arguments lattice_join {_} _ _.

Notation "x ⊓ y" := (lattice_meet x y).
Notation "x ⊔ y" := (lattice_join x y).

(** * 2. Accessor lemmas *)

Section LatticeProperties.

  Context (L : Lattice).

  Lemma meet_id : forall x : L, x ⊓ x = x.
  Proof.
    intro x.
    exact (ap (lattice_meet x) (join_absorb L x x)^
           @ meet_absorb L x (x ⊓ x)).
  Defined.

  Lemma join_id : forall x : L, x ⊔ x = x.
  Proof.
    intro x.
    exact (ap (lattice_join x) (meet_absorb L x x)^
           @ join_absorb L x (x ⊔ x)).
  Defined.

End LatticeProperties.

(** * 3. Derived partial order *)

Section LatticeOrder.

  Context (L : Lattice).

  (** x <= y iff meet x y = x. *)
  Definition lattice_le (x y : L) : Type := x ⊓ y = x.

  Global Instance ishprop_lattice_le (x y : L) : IsHProp (lattice_le x y).
  Proof.
    unfold lattice_le. exact _.
  Qed.

  Global Instance reflexive_lattice_le : Reflexive lattice_le.
  Proof.
    intro x. unfold lattice_le. apply meet_id.
  Defined.

  Lemma antisymm_lattice_le :
    forall x y : L, lattice_le x y -> lattice_le y x -> x = y.
  Proof.
    intros x y Hxy Hyx.
    exact (Hxy^ @ meet_comm L x y @ Hyx).
  Defined.

  Global Instance transitive_lattice_le : Transitive lattice_le.
  Proof.
    intros x y z Hxy Hyz.
    unfold lattice_le in *.
    exact (ap (fun w => w ⊓ z) Hxy^
           @ (meet_assoc L x y z)^
           @ ap (lattice_meet x) Hyz
           @ Hxy).
  Defined.

  Global Instance preorder_lattice_le : PreOrder lattice_le.
  Proof.
    constructor; exact _.
  Defined.

End LatticeOrder.

Arguments lattice_le {_} _ _.

(** * 4. Meet/join interaction with the order *)

Section LatticeOrderProperties.

  Context (L : Lattice).

  Lemma meet_le_l : forall x y : L, lattice_le (x ⊓ y) x.
  Proof.
    intros x y. unfold lattice_le.
    exact (meet_comm L (x ⊓ y) x
           @ meet_assoc L x x y
           @ ap (fun w => w ⊓ y) (meet_id L x)).
  Defined.

  Lemma meet_le_r : forall x y : L, lattice_le (x ⊓ y) y.
  Proof.
    intros x y. unfold lattice_le.
    exact (ap (fun w => w ⊓ y) (meet_comm L x y)
           @ (meet_assoc L y x y)^
           @ ap (lattice_meet y) (meet_comm L x y)
           @ meet_assoc L y y x
           @ ap (fun w => w ⊓ x) (meet_id L y)
           @ meet_comm L y x).
  Defined.

  Lemma meet_le_case :
    forall x y z : L,
      lattice_le z x -> lattice_le z y -> lattice_le z (x ⊓ y).
  Proof.
    intros x y z Hzx Hzy.
    unfold lattice_le in *.
    exact (meet_assoc L z x y
           @ ap (fun w => w ⊓ y) Hzx
           @ Hzy).
  Defined.

  Lemma join_le_l : forall x y : L, lattice_le x (x ⊔ y).
  Proof.
    intros x y. unfold lattice_le.
    apply meet_absorb.
  Defined.

  Lemma join_le_r : forall x y : L, lattice_le y (x ⊔ y).
  Proof.
    intros x y. unfold lattice_le.
    exact (ap (lattice_meet y) (join_comm L x y)
           @ meet_absorb L y x).
  Defined.

  Lemma join_le_case :
    forall x y z : L,
      lattice_le x z -> lattice_le y z -> lattice_le (x ⊔ y) z.
  Proof.
    intros x y z Hxz Hyz.
    unfold lattice_le in *.
    (** From x ⊓ z = x and y ⊓ z = y, derive x ⊔ z = z and y ⊔ z = z,
        then (x ⊔ y) ⊔ z = z, and finish by absorption. *)
    assert (Hxz' : x ⊔ z = z).
    { exact (ap (fun w => w ⊔ z) Hxz^
             @ join_comm L (x ⊓ z) z
             @ ap (lattice_join z) (meet_comm L x z)
             @ join_absorb L z x). }
    assert (Hyz' : y ⊔ z = z).
    { exact (ap (fun w => w ⊔ z) Hyz^
             @ join_comm L (y ⊓ z) z
             @ ap (lattice_join z) (meet_comm L y z)
             @ join_absorb L z y). }
    exact (ap (lattice_meet (x ⊔ y))
              ((join_assoc L x y z)^ @ ap (lattice_join x) Hyz' @ Hxz')^
           @ meet_absorb L (x ⊔ y) z).
  Defined.

  (** Equivalent characterizations of the order. *)

  Lemma meet_le_eq_l :
    forall x y : L, lattice_le x y -> x ⊓ y = x.
  Proof. intros x y H. exact H. Defined.

  Lemma meet_le_eq_r :
    forall x y : L, lattice_le y x -> x ⊓ y = y.
  Proof.
    intros x y H.
    exact (meet_comm L x y @ H).
  Defined.

  Lemma join_le_eq_l :
    forall x y : L, lattice_le y x -> x ⊔ y = x.
  Proof.
    intros x y H. unfold lattice_le in H.
    exact (ap (lattice_join x) H^
           @ ap (lattice_join x) (meet_comm L y x)
           @ join_absorb L x y).
  Defined.

  Lemma join_le_eq_r :
    forall x y : L, lattice_le x y -> x ⊔ y = y.
  Proof.
    intros x y H.
    exact (join_comm L x y @ join_le_eq_l y x H).
  Defined.

End LatticeOrderProperties.

(** * 5. The dual lattice *)

(** Swapping meet and join gives a lattice again. *)
Definition dual_lattice (L : Lattice) : Lattice :=
  Build_Lattice L _ lattice_join lattice_meet
    (join_assoc L) (join_comm L) (meet_assoc L) (meet_comm L)
    (join_absorb L) (meet_absorb L).
