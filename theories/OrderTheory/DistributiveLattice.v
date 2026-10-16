(** Distributive lattices: meet distributes over join, and
    consequently join distributes over meet.

    Translated from UniMath.OrderTheory.Lattice.Distributive
    (Catherine Lelay, 2016) into the Coq-HoTT foundation.

    Contents:
    1. Distributivity [is_distributive], [DistributiveLattice]
    2. The four distributive laws and the dual lattice
    3. Complements are unique in a distributive bounded lattice

    Layer: OrderTheory.
    Dependencies: Lattice, BoundedLattice, Complement, HoTT Basics,
    Types.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.OrderTheory Require Import Lattice BoundedLattice Complement.

Local Open Scope lattice_scope.

(** * 1. Distributivity *)

Definition is_distributive (L : Lattice) : Type :=
  forall x y z : L, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z).

Global Instance ishprop_is_distributive `{Funext} (L : Lattice)
  : IsHProp (is_distributive L).
Proof.
  unfold is_distributive. exact _.
Qed.

Record DistributiveLattice := {
  distributive_lattice :> Lattice ;
  lattice_distributive : is_distributive distributive_lattice
}.

(** * 2. The four distributive laws and the dual lattice *)

Section DistributiveLaws.

  Context (L : DistributiveLattice).

  Lemma meet_join_distr_l : forall x y z : L,
    x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z).
  Proof.
    exact (lattice_distributive L).
  Qed.

  Lemma meet_join_distr_r : forall x y z : L,
    (x ⊔ y) ⊓ z = (x ⊓ z) ⊔ (y ⊓ z).
  Proof.
    intros x y z.
    rewrite (meet_comm L (x ⊔ y) z), meet_join_distr_l.
    rewrite (meet_comm L z x), (meet_comm L z y).
    reflexivity.
  Qed.

  Lemma join_meet_distr_l : forall x y z : L,
    x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ (x ⊔ z).
  Proof.
    intros x y z.
    symmetry.
    rewrite meet_join_distr_l.
    rewrite (meet_comm L (x ⊔ y) x), meet_absorb.
    rewrite meet_join_distr_r.
    rewrite join_assoc, join_absorb.
    reflexivity.
  Qed.

  Lemma join_meet_distr_r : forall x y z : L,
    (x ⊓ y) ⊔ z = (x ⊔ z) ⊓ (y ⊔ z).
  Proof.
    intros x y z.
    rewrite (join_comm L (x ⊓ y) z), join_meet_distr_l.
    rewrite (join_comm L z x), (join_comm L z y).
    reflexivity.
  Qed.

  (** The dual of a distributive lattice is distributive. *)
  Definition dual_distributive_lattice : DistributiveLattice :=
    Build_DistributiveLattice (dual_lattice L) join_meet_distr_l.

End DistributiveLaws.

(** * 3. Complements are unique in a distributive bounded lattice *)

Section ComplementsUnique.

  Context (L : BoundedLattice) (distr : is_distributive L).

  (** If y and z are both complements of x then y = y ⊓ z. *)
  Lemma meet_complements (x y z : L)
    : is_complement x y -> is_complement x z -> y ⊓ z = y.
  Proof.
    intros [Hy1 Hy2] [Hz1 Hz2].
    exact ((meet_top_r L y)^
           @ ap (lattice_meet y) Hz1^
           @ distr y x z
           @ ap (fun w => w ⊔ (y ⊓ z)) (meet_comm L y x @ Hy2)
           @ join_bot_l L (y ⊓ z))^.
  Qed.

  Lemma is_complement_unique (x y z : L)
    : is_complement x y -> is_complement x z -> y = z.
  Proof.
    intros Hy Hz.
    exact ((meet_complements x y z Hy Hz)^
           @ meet_comm L y z
           @ meet_complements x z y Hz Hy).
  Qed.

  Global Instance ishprop_complement (x : L) : IsHProp (complement x).
  Proof.
    apply ishprop_sigma_disjoint.
    intros y z Hy Hz. exact (is_complement_unique x y z Hy Hz).
  Qed.

End ComplementsUnique.

(** Bool is distributive. *)
Lemma bool_distributive : is_distributive bool_lattice.
Proof.
  intros x y z; destruct x, y, z; reflexivity.
Qed.

Definition bool_distributive_lattice : DistributiveLattice :=
  Build_DistributiveLattice bool_lattice bool_distributive.
