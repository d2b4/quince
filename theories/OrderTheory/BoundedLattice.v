(** Bounded lattices: lattices with a bottom and a top element.

    Translated from UniMath.OrderTheory.Lattice.Bounded
    (Catherine Lelay, 2016) into the Coq-HoTT foundation.  The
    upstream file's hProp instance lives in HPropLattice.v.

    A bounded lattice is a lattice with elements ⊥ and ⊤ that are
    left units for join and meet respectively.  From the units we
    derive the right unit laws, that ⊥ absorbs meet and ⊤ absorbs
    join, and that ⊥ and ⊤ are the least and greatest elements.

    Contents:
    1. Bounded lattice definition [BoundedLattice]
    2. Unit and absorption laws for the bounds
    3. Bool as a bounded lattice

    Layer: OrderTheory.
    Dependencies: Lattice, HoTT Basics, Types.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.OrderTheory Require Import Lattice.

(** * 1. Bounded lattice definition *)

Record BoundedLattice := {
  bounded_lattice :> Lattice ;
  lattice_bot : bounded_lattice ;
  lattice_top : bounded_lattice ;
  join_bot_l : forall x : bounded_lattice, lattice_bot ⊔ x = x ;
  meet_top_l : forall x : bounded_lattice, lattice_top ⊓ x = x
}.

Arguments lattice_bot {_}.
Arguments lattice_top {_}.

Declare Scope lattice_scope.
Notation "⊥" := lattice_bot : lattice_scope.
Notation "⊤" := lattice_top : lattice_scope.
Local Open Scope lattice_scope.

(** * 2. Unit and absorption laws for the bounds *)

Section BoundedLatticeProperties.

  Context (L : BoundedLattice).

  Lemma join_bot_r : forall x : L, x ⊔ ⊥ = x.
  Proof.
    intro x. exact (join_comm L x ⊥ @ join_bot_l L x).
  Qed.

  Lemma meet_top_r : forall x : L, x ⊓ ⊤ = x.
  Proof.
    intro x. exact (meet_comm L x ⊤ @ meet_top_l L x).
  Qed.

  Lemma meet_bot_l : forall x : L, ⊥ ⊓ x = ⊥.
  Proof.
    intro x.
    exact (ap (lattice_meet ⊥) (join_bot_l L x)^ @ meet_absorb L ⊥ x).
  Qed.

  Lemma meet_bot_r : forall x : L, x ⊓ ⊥ = ⊥.
  Proof.
    intro x. exact (meet_comm L x ⊥ @ meet_bot_l x).
  Qed.

  Lemma join_top_l : forall x : L, ⊤ ⊔ x = ⊤.
  Proof.
    intro x.
    exact (ap (lattice_join ⊤) (meet_top_l L x)^ @ join_absorb L ⊤ x).
  Qed.

  Lemma join_top_r : forall x : L, x ⊔ ⊤ = ⊤.
  Proof.
    intro x. exact (join_comm L x ⊤ @ join_top_l x).
  Qed.

  (** ⊥ is the least and ⊤ the greatest element. *)

  Lemma bot_le : forall x : L, lattice_le ⊥ x.
  Proof.
    intro x. exact (meet_bot_l x).
  Qed.

  Lemma le_top : forall x : L, lattice_le x ⊤.
  Proof.
    intro x. exact (meet_top_r x).
  Qed.

End BoundedLatticeProperties.

(** * 3. Bool as a bounded lattice *)

(** Conjunction and disjunction make [Bool] a lattice with
    [false] at the bottom and [true] at the top. *)
Definition bool_lattice : Lattice.
Proof.
  refine (Build_Lattice Bool _ andb orb _ _ _ _ _ _);
    repeat (let b := fresh "b" in intro b; destruct b); reflexivity.
Defined.

Definition bool_bounded_lattice : BoundedLattice :=
  Build_BoundedLattice bool_lattice false true
    (fun b => idpath) (fun b => idpath).

Example bool_meet_bot : (⊥ : bool_bounded_lattice) ⊓ true = false
  := idpath.

Example bool_join_top : (⊤ : bool_bounded_lattice) ⊔ false = true
  := idpath.
