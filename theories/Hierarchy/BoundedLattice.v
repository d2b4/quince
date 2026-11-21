(** Bounded lattices: lattices with a bottom and a top element, as a
    property class over [Meet], [Join], [Top] and [Bot].

    Translated from UniMath.OrderTheory.Lattice.Bounded (Catherine
    Lelay, 2016) into the Coq-HoTT foundation; refounded on 2026-10-17
    as an [IsX] class over an explicit carrier per
    docs/standards/hierarchy.md. The upstream file's hProp instance
    lives in HPropLattice.v.

    A bounded lattice is a lattice in which ⊥ and ⊤ are left units for
    join and meet respectively. From the units we derive the right unit
    laws, that ⊥ absorbs meet and ⊤ absorbs join, and that ⊥ and ⊤ are
    the least and greatest elements.

    Contents:
    1. The class [IsBoundedLattice], a proposition
    2. Unit and absorption laws for the bounds
    3. Bool is a bounded lattice

    Layer: Hierarchy.

    Provenance: UniMath; module UniMath.OrderTheory.Lattice.Bounded; commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 55 upstream lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Lattice LatticeOrder.
Local Open Scope hierarchy_scope.

(** * 1. The class *)

Class IsBoundedLattice (A : Type) `{Meet A, Join A, Top A, Bot A} := {
  bounded_lattice_lattice :: IsLattice A ;
  join_bot_l : forall x : A, ⊥ ⊔ x = x ;
  meet_top_l : forall x : A, ⊤ ⊓ x = x }.

Definition issig_isboundedlattice {A : Type} `{Meet A, Join A, Top A, Bot A}
  : { _ : IsLattice A &
      { _ : forall x : A, ⊥ ⊔ x = x & forall x : A, ⊤ ⊓ x = x } }
    <~> IsBoundedLattice A := ltac:(issig).

Global Instance ishprop_isboundedlattice `{Funext} {A : Type}
  `{Meet A, Join A, Top A, Bot A}
  : IsHProp (IsBoundedLattice A).
Proof.
  exact (istrunc_equiv_istrunc _ issig_isboundedlattice).
Qed.

(** * 2. Unit and absorption laws for the bounds *)

Section BoundedLatticeProperties.

  Context {A : Type} `{IsBoundedLattice A}.

  Lemma join_bot_r (x : A) : x ⊔ ⊥ = x.
  Proof.
    exact (join_comm x ⊥ @ join_bot_l x).
  Qed.

  Lemma meet_top_r (x : A) : x ⊓ ⊤ = x.
  Proof.
    exact (meet_comm x ⊤ @ meet_top_l x).
  Qed.

  Lemma meet_bot_l (x : A) : ⊥ ⊓ x = ⊥.
  Proof.
    exact (ap (meet ⊥) (join_bot_l x)^ @ meet_absorb ⊥ x).
  Qed.

  Lemma meet_bot_r (x : A) : x ⊓ ⊥ = ⊥.
  Proof.
    exact (meet_comm x ⊥ @ meet_bot_l x).
  Qed.

  Lemma join_top_l (x : A) : ⊤ ⊔ x = ⊤.
  Proof.
    exact (ap (join ⊤) (meet_top_l x)^ @ join_absorb ⊤ x).
  Qed.

  Lemma join_top_r (x : A) : x ⊔ ⊤ = ⊤.
  Proof.
    exact (join_comm x ⊤ @ join_top_l x).
  Qed.

  (** ⊥ is the least and ⊤ the greatest element. *)

  Lemma bot_le (x : A) : ⊥ ≤ x.
  Proof.
    exact (meet_bot_l x).
  Qed.

  Lemma le_top (x : A) : x ≤ ⊤.
  Proof.
    exact (meet_top_r x).
  Qed.

End BoundedLatticeProperties.

(** * 3. Bool is a bounded lattice *)

Global Instance isboundedlattice_bool : IsBoundedLattice Bool :=
  {| bounded_lattice_lattice := islattice_bool ;
     join_bot_l := fun b => idpath ;
     meet_top_l := fun b => idpath |}.

Example bool_meet_bot : ⊥ ⊓ true = false := idpath.

Example bool_join_top : ⊤ ⊔ false = true := idpath.
