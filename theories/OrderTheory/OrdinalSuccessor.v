(** The successor of an ordinal: the carrier with one new element on
    top; it is an ordinal, and under Univalence every ordinal is below
    its successor.

    Re-proved from Coq-HoTT Sets.Ordinals (successor, lt_successor),
    which is above the kernel line of docs/standards/kernel.md;
    upstream's [PropResizing] is not assumed (see OrdinalOfOrdinals).
    Statements follow HoTT Book section 10.3 (the successor before
    theorem 10.3.20).

    Contents:
    1. The successor
    2. An ordinal is below its successor, under Univalence
    3. Examples

    Layer: OrderTheory.
    Dependencies: WellFounded, Ordinal, Simulation, InitialSegment,
    OrdinalOfOrdinals, Hierarchy Operations, Notations, Orders, HoTT
    Basics, Types, Truncations.

    License: BSD 2-clause, derived from Coq-HoTT; notice in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.OrderTheory Require Import WellFounded Ordinal Simulation
  InitialSegment OrdinalOfOrdinals.
Local Open Scope hierarchy_scope.

(** * 1. The successor *)

Section Successor.
  Context {A : Type} `{IsOrdinal A}.

  (** The order on [A + Unit]: as in [A] on the left, and everything
      of [A] below the new point. *)
  Global Instance lt_succ : Lt (A + Unit)
    := fun x y => match x, y with
                  | inl a, inl b => a < b
                  | inl _, inr _ => Unit
                  | inr _, _ => Empty
                  end.

  Lemma accessible_succ_inl (a : A) : Accessible (A := A + Unit) lt (inl a).
  Proof.
    induction (well_founded a) as [a _ IH].
    constructor. intros [b|[]] r.
    - exact (IH b r).
    - destruct r.
  Defined.

  Global Instance isordinal_succ : IsOrdinal (A + Unit).
  Proof.
    constructor.
    - exact _.
    - intros [a|[]] [b|[]]; cbn; exact _.
    - intros [a|[]] [b|[]] h.
      + apply ap, extensional. intros c. exact (h (inl c)).
      + destruct (irreflexivity a (snd (h (inl a)) tt)).
      + destruct (irreflexivity b (fst (h (inl b)) tt)).
      + reflexivity.
    - intros [a|[]].
      + apply accessible_succ_inl.
      + constructor. intros [b|[]] r.
        * apply accessible_succ_inl.
        * destruct r.
    - intros [a|[]] [b|[]] [c|[]]; cbn; intros r s.
      + exact (ordinal_transitive a b c r s).
      + exact tt.
      + destruct s.
      + exact tt.
      + destruct r.
      + destruct r.
      + destruct r.
      + destruct r.
  Defined.
End Successor.

Definition successor (A : Ordinal) : Ordinal
  := Build_Ordinal (A + Unit) _ _.

(** * 2. An ordinal is below its successor, under Univalence *)

Section Below.
  Context `{Univalence}.

  Lemma lt_successor (A : Ordinal) : A < successor A.
  Proof.
    exists (inr tt).
    srapply path_ordinal.
    - srapply equiv_adjointify.
      + intros a. exact (seg_in (A := successor A) (inl a) tt).
      + intros [[a|[]] r].
        * exact a.
        * destruct r.
      + intros [[a|[]] r].
        * apply path_sigma_hprop. reflexivity.
        * destruct r.
      + intros a. reflexivity.
    - intros a a'. cbn. reflexivity.
  Qed.
End Below.

(** * 3. Examples *)

Section Examples.
  (** In the successor of the ordinal [Unit], the old point is below
      the new one and the new one is below nothing. *)
  Example succ_unit_lt : lt (A := successor ordinal_unit) (inl tt) (inr tt) := tt.
  Example succ_unit_top : lt (A := successor ordinal_unit) (inr tt) (inl tt) -> Empty
    := idmap.
End Examples.
