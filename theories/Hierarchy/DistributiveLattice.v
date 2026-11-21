(** Distributive lattices: meet distributes over join, and
    consequently join distributes over meet.

    Translated from UniMath.OrderTheory.Lattice.Distributive (Langston
    Barrett, 2019, over Catherine Lelay's lattices of 2016) into the
    Coq-HoTT foundation; refounded on 2026-10-17 as an [IsX] class
    over an explicit carrier per
    docs/standards/hierarchy.md.

    Contents:
    1. The class [IsDistributiveLattice], a proposition
    2. The four distributive laws and duality
    3. Complements are unique in a distributive bounded lattice
    4. Bool is distributive

    Layer: Hierarchy.

    Provenance: UniMath; module UniMath.OrderTheory.Lattice.Distributive;
    commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 109 upstream lines;
    reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import
  Operations Notations Lattice BoundedLattice Complement.
Local Open Scope hierarchy_scope.

(** * 1. The class *)

Class IsDistributiveLattice (A : Type) `{Meet A, Join A} := {
  distributive_lattice_lattice :: IsLattice A ;
  meet_join_distr_l : forall x y z : A, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z) }.

Definition issig_isdistributivelattice {A : Type} `{Meet A, Join A}
  : { _ : IsLattice A & forall x y z : A, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z) }
    <~> IsDistributiveLattice A := ltac:(issig).

Global Instance ishprop_isdistributivelattice `{Funext} {A : Type}
  `{Meet A, Join A}
  : IsHProp (IsDistributiveLattice A).
Proof.
  exact (istrunc_equiv_istrunc _ issig_isdistributivelattice).
Qed.

(** * 2. The four distributive laws and duality *)

Section DistributiveLaws.

  Context {A : Type} `{IsDistributiveLattice A}.

  Lemma meet_join_distr_r (x y z : A)
    : (x ⊔ y) ⊓ z = (x ⊓ z) ⊔ (y ⊓ z).
  Proof.
    rewrite (meet_comm (x ⊔ y) z), meet_join_distr_l.
    rewrite (meet_comm z x), (meet_comm z y).
    reflexivity.
  Qed.

  Lemma join_meet_distr_l (x y z : A)
    : x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ (x ⊔ z).
  Proof.
    symmetry.
    rewrite meet_join_distr_l.
    rewrite (meet_comm (x ⊔ y) x), meet_absorb.
    rewrite meet_join_distr_r.
    rewrite join_assoc, join_absorb.
    reflexivity.
  Qed.

  Lemma join_meet_distr_r (x y z : A)
    : (x ⊓ y) ⊔ z = (x ⊔ z) ⊓ (y ⊔ z).
  Proof.
    rewrite (join_comm (x ⊓ y) z), join_meet_distr_l.
    rewrite (join_comm z x), (join_comm z y).
    reflexivity.
  Qed.

  (** The dual of a distributive lattice is distributive; a named
      instance, as [islattice_dual]. *)
  Definition isdistributivelattice_dual
    : @IsDistributiveLattice A join meet :=
    {| distributive_lattice_lattice := islattice_dual ;
       meet_join_distr_l := join_meet_distr_l |}.

End DistributiveLaws.

(** * 3. Complements are unique in a distributive bounded lattice *)

Section ComplementsUnique.

  Context {A : Type} `{IsBoundedLattice A} `{!IsDistributiveLattice A}.

  (** If y and z are both complements of x then y = y ⊓ z. *)
  Lemma meet_complements (x y z : A)
    : is_complement x y -> is_complement x z -> y ⊓ z = y.
  Proof.
    intros [Hy1 Hy2] [Hz1 Hz2].
    exact ((meet_top_r y)^
           @ ap (meet y) Hz1^
           @ meet_join_distr_l y x z
           @ ap (fun w => w ⊔ (y ⊓ z)) (meet_comm y x @ Hy2)
           @ join_bot_l (y ⊓ z))^.
  Qed.

  Lemma is_complement_unique (x y z : A)
    : is_complement x y -> is_complement x z -> y = z.
  Proof.
    intros Hy Hz.
    exact ((meet_complements x y z Hy Hz)^
           @ meet_comm y z
           @ meet_complements x z y Hz Hy).
  Qed.

  Global Instance ishprop_complement (x : A) : IsHProp (complement x).
  Proof.
    apply ishprop_sigma_disjoint.
    intros y z Hy Hz. exact (is_complement_unique x y z Hy Hz).
  Qed.

End ComplementsUnique.

(** * 4. Bool is distributive *)

(** [Defined]: [isdistributivelattice_bool_computes] reduces through it. *)
Global Instance isdistributivelattice_bool : IsDistributiveLattice Bool.
Proof.
  constructor.
  - exact _.
  - intros x y z; destruct x, y, z; reflexivity.
Defined. (* data: an instance whose fields are computed with *)

Example isdistributivelattice_bool_computes
  : meet_join_distr_l (A := Bool) true false true = idpath := idpath.
