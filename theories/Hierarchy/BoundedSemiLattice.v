(** Bounded semilattices: commutative monoids whose operation is
    idempotent, as a property class over an explicit operation and unit.
    A carrier is one twice when it is a bounded lattice, under join with
    ⊥ and under meet with ⊤, so the class takes the operation as an
    argument, as [IsMonoid] does.

    Re-proved from Coq-HoTT at fd312335, Classes/interfaces/abstract_algebra.v
    ([IsBoundedSemiLattice], line 104; [IsBoundedJoinSemiLattice] and
    [IsBoundedMeetSemiLattice], lines 210-219) and Classes/theory/lattices.v
    ([bounded_join_sl_is_join_sl] and its meet form, lines 12-20;
    [projected_bounded_sl], lines 141-156), onto the Quince tower.
    Differences: the operation and unit are explicit arguments where
    upstream has the SgOp and MonUnit classes, and idempotency is a law
    of the class where upstream has a BinaryIdempotent class; upstream's
    bounded join and meet semilattices are classes over this one, while
    Quince keeps [IsJoinSemiLattice] and [IsMeetSemiLattice] of
    Lattice.v without a unit and proves here that each, with a unit for
    ⊥ or ⊤, is the same as a bounded semilattice; the transport along an
    injection asks the injection's codomain to be the bounded semilattice
    and its domain a set, as upstream does.

    Contents:
    1. The class [IsBoundedSemiLattice], a proposition
    2. Laws: right idempotent absorption [bsl_absorb_l], [bsl_absorb_r]
    3. Agreement with [IsJoinSemiLattice] and a bottom
       ([isboundedsemilattice_join_iff]) and with [IsMeetSemiLattice] and
       a top ([isboundedsemilattice_meet_iff])
    4. A bounded lattice is a bounded semilattice twice
    5. Transport along an injection [isboundedsemilattice_injective]
    6. Examples on [Bool]

    Layer: Hierarchy.

    Provenance: Coq-HoTT; module HoTT.Classes.interfaces.abstract_algebra
    (`IsBoundedSemiLattice`, `IsBoundedJoinSemiLattice`,
    `IsBoundedMeetSemiLattice`) and Classes.theory.lattices
    (`bounded_join_sl_is_join_sl`, `bounded_meet_sl_is_meet_sl`,
    `projected_bounded_sl`); commit fd312335d7949eb2b29aa33ad8552d5f49018a32;
    34 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Monoid Lattice
  BoundedLattice.
Local Open Scope hierarchy_scope.

(** * 1. The class *)

Class IsBoundedSemiLattice {A : Type} (op : A -> A -> A) (unit : A) := {
  bsl_commonoid :: IsCommutativeMonoid op unit ;
  bsl_idem : forall x : A, op x x = x }.

Definition issig_isboundedsemilattice {A : Type} (op : A -> A -> A) (unit : A)
  : { _ : IsCommutativeMonoid op unit & forall x : A, op x x = x }
    <~> IsBoundedSemiLattice op unit := ltac:(issig).

Global Instance ishprop_isboundedsemilattice `{Funext} {A : Type}
  (op : A -> A -> A) (unit : A)
  : IsHProp (IsBoundedSemiLattice op unit).
Proof.
  exact (istrunc_equiv_istrunc _ (issig_isboundedsemilattice op unit)).
Qed.

(** * 2. Laws *)

Section Laws.

  Context {A : Type} {op : A -> A -> A} {unit : A}
    `{!IsBoundedSemiLattice op unit}.

  Lemma bsl_absorb_l (x y : A) : op x (op x y) = op x y.
  Proof.
    refine (sg_assoc x x y @ _).
    exact (ap (fun z => op z y) (bsl_idem x)).
  Qed.

  Lemma bsl_absorb_r (x y : A) : op (op x y) y = op x y.
  Proof.
    refine ((sg_assoc x y y)^ @ _).
    exact (ap (op x) (bsl_idem y)).
  Qed.

End Laws.

(** * 3. Agreement with the semilattices of Lattice.v *)

(** A bounded semilattice under join with ⊥ is a join-semilattice with
    ⊥ a left unit, and conversely; the converse is a definition, not an
    instance, so that instance search does not loop between the two. *)

Section Join.

  Context {A : Type} `{Join A, Bot A}.

  Definition isjoinsemilattice_isboundedsemilattice
    `{!IsBoundedSemiLattice join ⊥} : IsJoinSemiLattice A
    := {| join_set := _ ;
          join_assoc := sg_assoc ;
          join_comm := commonoid_comm ;
          join_idem := bsl_idem |}.

  Definition isboundedsemilattice_isjoinsemilattice `{!IsJoinSemiLattice A}
    (bot_l : forall x : A, ⊥ ⊔ x = x)
    : IsBoundedSemiLattice join ⊥
    := {| bsl_commonoid :=
            {| commonoid_monoid :=
                 {| monoid_semigroup :=
                      {| sg_set := join_set ; sg_assoc := join_assoc |} ;
                    monoid_unit_l := bot_l ;
                    monoid_unit_r := fun x => join_comm x ⊥ @ bot_l x |} ;
               commonoid_comm := join_comm |} ;
          bsl_idem := join_idem |}.

  Theorem isboundedsemilattice_join_iff
    : IsBoundedSemiLattice join ⊥
      <-> IsJoinSemiLattice A * (forall x : A, ⊥ ⊔ x = x).
  Proof.
    split.
    - intros b. exact (isjoinsemilattice_isboundedsemilattice, monoid_unit_l).
    - intros [j l]. exact (isboundedsemilattice_isjoinsemilattice l).
  Qed.

End Join.

Section Meet.

  Context {A : Type} `{Meet A, Top A}.

  Definition ismeetsemilattice_isboundedsemilattice
    `{!IsBoundedSemiLattice meet ⊤} : IsMeetSemiLattice A
    := {| meet_set := _ ;
          meet_assoc := sg_assoc ;
          meet_comm := commonoid_comm ;
          meet_idem := bsl_idem |}.

  Definition isboundedsemilattice_ismeetsemilattice `{!IsMeetSemiLattice A}
    (top_l : forall x : A, ⊤ ⊓ x = x)
    : IsBoundedSemiLattice meet ⊤
    := {| bsl_commonoid :=
            {| commonoid_monoid :=
                 {| monoid_semigroup :=
                      {| sg_set := meet_set ; sg_assoc := meet_assoc |} ;
                    monoid_unit_l := top_l ;
                    monoid_unit_r := fun x => meet_comm x ⊤ @ top_l x |} ;
               commonoid_comm := meet_comm |} ;
          bsl_idem := meet_idem |}.

  Theorem isboundedsemilattice_meet_iff
    : IsBoundedSemiLattice meet ⊤
      <-> IsMeetSemiLattice A * (forall x : A, ⊤ ⊓ x = x).
  Proof.
    split.
    - intros b. exact (ismeetsemilattice_isboundedsemilattice, monoid_unit_l).
    - intros [m l]. exact (isboundedsemilattice_ismeetsemilattice l).
  Qed.

End Meet.

(** * 4. A bounded lattice is a bounded semilattice twice *)

Global Instance isboundedsemilattice_join_bot {A : Type}
  `{Meet A, Join A, Top A, Bot A} `{!IsBoundedLattice A}
  : IsBoundedSemiLattice join ⊥
  := isboundedsemilattice_isjoinsemilattice join_bot_l.

Global Instance isboundedsemilattice_meet_top {A : Type}
  `{Meet A, Join A, Top A, Bot A} `{!IsBoundedLattice A}
  : IsBoundedSemiLattice meet ⊤
  := isboundedsemilattice_ismeetsemilattice meet_top_l.

(** * 5. Transport along an injection *)

(** An injection [f : B -> A] into a bounded semilattice that sends
    [opB] to [opA] and [unitB] to [unitA] makes [B], a set, a bounded
    semilattice. *)

Theorem isboundedsemilattice_injective {A B : Type}
  {opA : A -> A -> A} {unitA : A} `{!IsBoundedSemiLattice opA unitA}
  (opB : B -> B -> B) (unitB : B) `{IsHSet B}
  (f : B -> A) (inj : IsInjective f)
  (op_correct : forall x y : B, f (opB x y) = opA (f x) (f y))
  (unit_correct : f unitB = unitA)
  : IsBoundedSemiLattice opB unitB.
Proof.
  repeat split.
  - exact _.
  - intros x y z. apply inj.
    rewrite !op_correct. exact (sg_assoc _ _ _).
  - intros x. apply inj.
    rewrite op_correct, unit_correct. exact (monoid_unit_l _).
  - intros x. apply inj.
    rewrite op_correct, unit_correct. exact (monoid_unit_r _).
  - intros x y. apply inj.
    rewrite !op_correct. exact (commonoid_comm _ _).
  - intros x. apply inj.
    rewrite op_correct. exact (bsl_idem _).
Qed.

(** * 6. Examples on Bool *)

(** Bool is a bounded semilattice under disjunction with [false] and
    under conjunction with [true], both from its bounded lattice. *)

Definition isboundedsemilattice_orb : IsBoundedSemiLattice orb false
  := isboundedsemilattice_join_bot (A := Bool).

Definition isboundedsemilattice_andb : IsBoundedSemiLattice andb true
  := isboundedsemilattice_meet_top (A := Bool).

Example bsl_orb_idem : orb true true = true := idpath.

Example bsl_andb_absorb : andb false (andb false true) = false := idpath.

(** The transport along an injection, at the identity of Bool. *)

Example isboundedsemilattice_orb_id : IsBoundedSemiLattice orb false
  := @isboundedsemilattice_injective Bool Bool orb false
       isboundedsemilattice_orb orb false _ idmap
       (fun x y p => p) (fun x y => idpath) idpath.

(** The agreement of section 3, from Bool's bounded semilattice under
    join back to its join-semilattice, and the absorption law at a
    value. *)

Example isjoinsemilattice_bool_bsl : IsJoinSemiLattice Bool
  := isjoinsemilattice_isboundedsemilattice.

Example bsl_absorb_orb : orb false (orb false true) = orb false true
  := @bsl_absorb_l Bool orb false isboundedsemilattice_orb false true.
