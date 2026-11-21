(** Semilattices and lattices as property classes over the [Meet] and
    [Join] operation classes: associativity, commutativity, idempotence
    and the two absorption laws.

    Translated from UniMath.OrderTheory.Lattice.Lattice (Catherine
    Lelay, 2016) into the Coq-HoTT foundation; refounded on 2026-10-17
    as [IsX] classes over an explicit carrier per
    docs/standards/hierarchy.md, in the shape of Coq-HoTT
    Classes.interfaces.abstract_algebra. Upstream's lattice omits
    idempotence and derives it from absorption; [islattice_of_absorb]
    keeps that construction for instances.

    Contents:
    1. Semilattices [IsMeetSemiLattice], [IsJoinSemiLattice]
    2. Lattices [IsLattice] and the absorption-only constructor
    3. The classes are propositions
    4. Duality: swapping meet and join
    5. Bool is a lattice; its meet [andb] is [true] when both sides are,
       and its join [orb] when one side is [orb_case]

    Layer: Hierarchy.

    Provenance: UniMath; module UniMath.OrderTheory.Lattice.Lattice (lattice
    axioms); commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 1612 upstream
    lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
Local Open Scope hierarchy_scope.

(** * 1. Semilattices *)

Class IsMeetSemiLattice (A : Type) `{Meet A} := {
  meet_set :: IsHSet A ;
  meet_assoc : forall x y z : A, x ⊓ (y ⊓ z) = (x ⊓ y) ⊓ z ;
  meet_comm : forall x y : A, x ⊓ y = y ⊓ x ;
  meet_idem : forall x : A, x ⊓ x = x }.

Class IsJoinSemiLattice (A : Type) `{Join A} := {
  join_set :: IsHSet A ;
  join_assoc : forall x y z : A, x ⊔ (y ⊔ z) = (x ⊔ y) ⊔ z ;
  join_comm : forall x y : A, x ⊔ y = y ⊔ x ;
  join_idem : forall x : A, x ⊔ x = x }.

(** * 2. Lattices *)

Class IsLattice (A : Type) `{Meet A, Join A} := {
  lattice_meet_semilattice :: IsMeetSemiLattice A ;
  lattice_join_semilattice :: IsJoinSemiLattice A ;
  meet_absorb : forall x y : A, x ⊓ (x ⊔ y) = x ;
  join_absorb : forall x y : A, x ⊔ (x ⊓ y) = x }.

(** Upstream's axioms: idempotence follows from absorption. *)
Section AbsorbConstructor.

  Context {A : Type} `{Meet A} `{Join A} `{hs : IsHSet A}
    (massoc : forall x y z : A, x ⊓ (y ⊓ z) = (x ⊓ y) ⊓ z)
    (mcomm : forall x y : A, x ⊓ y = y ⊓ x)
    (jassoc : forall x y z : A, x ⊔ (y ⊔ z) = (x ⊔ y) ⊔ z)
    (jcomm : forall x y : A, x ⊔ y = y ⊔ x)
    (mabsorb : forall x y : A, x ⊓ (x ⊔ y) = x)
    (jabsorb : forall x y : A, x ⊔ (x ⊓ y) = x).

  (** [Defined], with the two below: [islattice_bool_computes]
      reduces the idempotence of Bool's lattice through them. *)
  Lemma meet_idem_of_absorb (x : A) : x ⊓ x = x.
  Proof.
    exact (ap (meet x) (jabsorb x x)^ @ mabsorb x (x ⊓ x)).
  Defined. (* computes: islattice_bool_computes reduces through it *)

  Lemma join_idem_of_absorb (x : A) : x ⊔ x = x.
  Proof.
    exact (ap (join x) (mabsorb x x)^ @ jabsorb x (x ⊔ x)).
  Defined. (* computes: as meet_idem_of_absorb, for join *)

  Definition islattice_of_absorb : IsLattice A :=
    {| lattice_meet_semilattice :=
         {| meet_set := hs ; meet_assoc := massoc ; meet_comm := mcomm ;
            meet_idem := meet_idem_of_absorb |} ;
       lattice_join_semilattice :=
         {| join_set := hs ; join_assoc := jassoc ; join_comm := jcomm ;
            join_idem := join_idem_of_absorb |} ;
       meet_absorb := mabsorb ;
       join_absorb := jabsorb |}.

End AbsorbConstructor.

(** * 3. The classes are propositions *)

Definition issig_ismeetsemilattice {A : Type} `{Meet A}
  : { _ : IsHSet A &
      { _ : forall x y z : A, x ⊓ (y ⊓ z) = (x ⊓ y) ⊓ z &
        { _ : forall x y : A, x ⊓ y = y ⊓ x & forall x : A, x ⊓ x = x } } }
    <~> IsMeetSemiLattice A := ltac:(issig).

Global Instance ishprop_ismeetsemilattice `{Funext} {A : Type} `{Meet A}
  : IsHProp (IsMeetSemiLattice A).
Proof.
  exact (istrunc_equiv_istrunc _ issig_ismeetsemilattice).
Qed.

Definition issig_isjoinsemilattice {A : Type} `{Join A}
  : { _ : IsHSet A &
      { _ : forall x y z : A, x ⊔ (y ⊔ z) = (x ⊔ y) ⊔ z &
        { _ : forall x y : A, x ⊔ y = y ⊔ x & forall x : A, x ⊔ x = x } } }
    <~> IsJoinSemiLattice A := ltac:(issig).

Global Instance ishprop_isjoinsemilattice `{Funext} {A : Type} `{Join A}
  : IsHProp (IsJoinSemiLattice A).
Proof.
  exact (istrunc_equiv_istrunc _ issig_isjoinsemilattice).
Qed.

Definition issig_islattice {A : Type} `{Meet A, Join A}
  : { _ : IsMeetSemiLattice A &
      { _ : IsJoinSemiLattice A &
        { _ : forall x y : A, x ⊓ (x ⊔ y) = x &
          forall x y : A, x ⊔ (x ⊓ y) = x } } }
    <~> IsLattice A := ltac:(issig).

Global Instance ishprop_islattice `{Funext} {A : Type} `{Meet A, Join A}
  : IsHProp (IsLattice A).
Proof.
  exact (istrunc_equiv_istrunc _ issig_islattice).
Qed.

(** * 4. Duality *)

Section Dual.

  Context {A : Type} `{IsLattice A}.

  (** Swapping meet and join gives a lattice on the same carrier. A
      named instance, since the carrier keeps its own. *)
  Definition islattice_dual : @IsLattice A join meet :=
    {| lattice_meet_semilattice :=
         {| meet_set := join_set ; meet_assoc := join_assoc ;
            meet_comm := join_comm ; meet_idem := join_idem |} ;
       lattice_join_semilattice :=
         {| join_set := meet_set ; join_assoc := meet_assoc ;
            join_comm := meet_comm ; join_idem := meet_idem |} ;
       meet_absorb := join_absorb ;
       join_absorb := meet_absorb |}.

End Dual.

(** * 5. Bool is a lattice *)

Global Instance islattice_bool : IsLattice Bool.
Proof.
  apply islattice_of_absorb;
    repeat (let b := fresh "b" in intro b; destruct b); reflexivity.
Defined. (* computes: islattice_bool_computes reduces through it *)

Example islattice_bool_computes : meet_idem (A := Bool) true = idpath
  := idpath.

Example islattice_dual_bool_computes
  : @meet_absorb Bool join meet islattice_dual true false = idpath
  := idpath.

(** The meet of two Booleans is [true] exactly when both are. *)
Lemma andb_true (a b : Bool) (e : andb a b = true) : (a = true) * (b = true).
Proof. destruct a; [exact (idpath, e) | elim (false_ne_true e)]. Qed.

Lemma andb_true_iff (a b : Bool) : andb a b = true <-> (a = true) * (b = true).
Proof.
  split; [exact (andb_true a b) |].
  intros [p q]. exact (ap011 andb p q).
Qed.

(** The join of two Booleans is [true] when one side is: the first side
    when it holds, else the second. *)
Definition orb_case (b b' : Bool) : orb b b' = true -> (b = true) + (b' = true)
  := match b as b0 return (orb b0 b' = true -> (b0 = true) + (b' = true)) with
     | true => fun _ => inl idpath
     | false => fun h => inr h
     end.

Example orb_case_true (b' : Bool) (h : orb true b' = true)
  : orb_case true b' h = inl idpath
  := idpath.
