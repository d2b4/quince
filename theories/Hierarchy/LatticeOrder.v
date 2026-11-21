(** The order of a lattice, x ≤ y when x ⊓ y = x: a partial order, and
    the lemmas that relate meet and join to it.

    Translated from UniMath.OrderTheory.Lattice.Lattice (Catherine
    Lelay, 2016), the sections on [Lle], into the Coq-HoTT foundation;
    split from Lattice.v on 2026-10-17 when the lattice became a class.
    The order is an instance of [Le] for every carrier with a meet, at
    low priority so a carrier with an order of its own keeps it.

    Contents:
    1. The derived order [lattice_le] and its [Le] instance
    2. Reflexivity, antisymmetry, transitivity, propositionality:
       the order is an [IsPartialOrder]
    3. Meet and join against the order
    4. Equivalent characterisations of the order

    Layer: Hierarchy.

    Provenance: UniMath; module UniMath.OrderTheory.Lattice.Lattice (the `Lle`
    sections); commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 1612 upstream
    lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Orders Lattice.
Local Open Scope hierarchy_scope.

(** * 1. The derived order *)

Definition lattice_le {A : Type} `{Meet A} (x y : A) : Type := x ⊓ y = x.

Global Instance le_lattice {A : Type} `{Meet A} : Le A | 10 := lattice_le.

Example le_lattice_bool : false ≤ true := idpath.

(** * 2. A partial order *)

Section LatticeOrder.

  Context {A : Type} `{IsMeetSemiLattice A}.

  Global Instance ishprop_lattice_le (x y : A) : IsHProp (x ≤ y).
  Proof.
    unfold le, le_lattice, lattice_le. exact _.
  Qed.

  Global Instance reflexive_lattice_le : Reflexive (A := A) le.
  Proof.
    intro x. exact (meet_idem x).
  Qed.

  Lemma antisymm_lattice_le (x y : A) : x ≤ y -> y ≤ x -> x = y.
  Proof.
    intros Hxy Hyx. unfold le, le_lattice, lattice_le in *.
    exact (Hxy^ @ meet_comm x y @ Hyx).
  Qed.

  Global Instance transitive_lattice_le : Transitive (A := A) le.
  Proof.
    intros x y z Hxy Hyz. unfold le, le_lattice, lattice_le in *.
    exact (ap (fun w => w ⊓ z) Hxy^
           @ (meet_assoc x y z)^
           @ ap (meet x) Hyz
           @ Hxy).
  Qed.

  Global Instance preorder_lattice_le : PreOrder (A := A) le.
  Proof.
    constructor; exact _.
  Qed.

  Global Instance ispartialorder_lattice : IsPartialOrder A.
  Proof.
    constructor.
    - constructor; exact _.
    - exact antisymm_lattice_le.
  Qed.

End LatticeOrder.

(** * 3. Meet and join against the order *)

Section LatticeOrderProperties.

  Context {A : Type} `{IsLattice A}.

  Lemma meet_le_l (x y : A) : x ⊓ y ≤ x.
  Proof.
    unfold le, le_lattice, lattice_le.
    exact (meet_comm (x ⊓ y) x
           @ meet_assoc x x y
           @ ap (fun w => w ⊓ y) (meet_idem x)).
  Qed.

  Lemma meet_le_r (x y : A) : x ⊓ y ≤ y.
  Proof.
    unfold le, le_lattice, lattice_le.
    exact (ap (fun w => w ⊓ y) (meet_comm x y)
           @ (meet_assoc y x y)^
           @ ap (meet y) (meet_comm x y)
           @ meet_assoc y y x
           @ ap (fun w => w ⊓ x) (meet_idem y)
           @ meet_comm y x).
  Qed.

  Lemma meet_le_case (x y z : A) : z ≤ x -> z ≤ y -> z ≤ x ⊓ y.
  Proof.
    intros Hzx Hzy. unfold le, le_lattice, lattice_le in *.
    exact (meet_assoc z x y
           @ ap (fun w => w ⊓ y) Hzx
           @ Hzy).
  Qed.

  Lemma join_le_l (x y : A) : x ≤ x ⊔ y.
  Proof.
    exact (meet_absorb x y).
  Qed.

  Lemma join_le_r (x y : A) : y ≤ x ⊔ y.
  Proof.
    unfold le, le_lattice, lattice_le.
    exact (ap (meet y) (join_comm x y) @ meet_absorb y x).
  Qed.

  Lemma join_le_case (x y z : A) : x ≤ z -> y ≤ z -> x ⊔ y ≤ z.
  Proof.
    intros Hxz Hyz. unfold le, le_lattice, lattice_le in *.
    (** From x ⊓ z = x and y ⊓ z = y, derive x ⊔ z = z and y ⊔ z = z,
        then (x ⊔ y) ⊔ z = z, and finish by absorption. *)
    assert (Hxz' : x ⊔ z = z).
    { exact (ap (fun w => w ⊔ z) Hxz^
             @ join_comm (x ⊓ z) z
             @ ap (join z) (meet_comm x z)
             @ join_absorb z x). }
    assert (Hyz' : y ⊔ z = z).
    { exact (ap (fun w => w ⊔ z) Hyz^
             @ join_comm (y ⊓ z) z
             @ ap (join z) (meet_comm y z)
             @ join_absorb z y). }
    exact (ap (meet (x ⊔ y))
              ((join_assoc x y z)^ @ ap (join x) Hyz' @ Hxz')^
           @ meet_absorb (x ⊔ y) z).
  Qed.

  (** * 4. Equivalent characterisations of the order *)

  Lemma meet_le_eq_l (x y : A) : x ≤ y -> x ⊓ y = x.
  Proof.
    intro H'. exact H'.
  Qed.

  Lemma meet_le_eq_r (x y : A) : y ≤ x -> x ⊓ y = y.
  Proof.
    intro H'. exact (meet_comm x y @ H').
  Qed.

  Lemma join_le_eq_l (x y : A) : y ≤ x -> x ⊔ y = x.
  Proof.
    intro H'. unfold le, le_lattice, lattice_le in H'.
    exact (ap (join x) H'^
           @ ap (join x) (meet_comm y x)
           @ join_absorb x y).
  Qed.

  Lemma join_le_eq_r (x y : A) : x ≤ y -> x ⊔ y = y.
  Proof.
    intro H'. exact (join_comm x y @ join_le_eq_l y x H').
  Qed.

End LatticeOrderProperties.
