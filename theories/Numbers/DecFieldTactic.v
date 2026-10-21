(** Rocq's ring and field tactics for any commutative ring or decidable
    field with decidable paths: a Prop-valued equality [deq], its
    bridges to paths, setoid instances for the operations, and the
    theories [decring_theory] and [decfield_theory] that a section
    registers with [Add Ring] or [Add Field] over its own carrier. Then
    [dec_ring] and [dec_field] close a path between ring or field
    expressions over that carrier.

    The pattern is Numbers/IntRing.v and Reals/Ring.v, made generic in
    the carrier. A registration names the section's universe, so a
    section that uses it unsets universe polymorphism locally; the
    lemmas proved there are monomorphic.

    Contents:
    1. The Prop-valued equality and its bridges
    2. Setoid and morphism instances
    3. The ring and field theories; the tactics
    4. Examples

    Layer: Numbers.
    Dependencies: Int (for the example), Hierarchy Operations,
    Notations, Monoid, Ring, Field, DecField, HoTT Basics, Types, Spaces.Int;
    Stdlib Setoid, Morphisms, Ring_theory, Field_theory, Ring, Field.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Field DecField.
From Quince.Numbers Require Import Int.
From Stdlib Require Import Setoid Morphisms.
From Stdlib Require Import Ring_theory Field_theory Ring Field.
Local Open Scope hierarchy_scope.

(** * 1. The Prop-valued equality *)

Section DecEq.

  Context {A : Type} `{DecidablePaths A}.

  Definition deq (x y : A) : Prop :=
    match dec (x = y) with
    | inl _ => Logic.True
    | inr _ => Logic.False
    end.

  Lemma deq_refl (x : A) : deq x x.
  Proof.
    unfold deq. destruct (dec (x = x)) as [_ | n].
    - exact Logic.I.
    - exact (Empty_rec (n idpath)).
  Qed.

  Definition paths_deq {x y : A} (p : x = y) : deq x y
    := match p with idpath => deq_refl x end.

  Definition deq_paths {x y : A} : deq x y -> x = y.
  Proof.
    unfold deq. destruct (dec (x = y)) as [p | n].
    - exact (fun _ => p).
    - exact (fun f => match f with end).
  Qed.

  (** * 2. Setoid and morphism instances *)

  #[export] Instance deq_Equivalence : Equivalence deq.
  Proof.
    constructor.
    - exact deq_refl.
    - intros x y e. exact (paths_deq (deq_paths e)^).
    - intros x y z e e'. exact (paths_deq (deq_paths e @ deq_paths e')).
  Defined. (* data: an instance whose fields are computed with *)

  #[export] Instance deq_plus_Proper `{Plus A} : Proper (deq ==> deq ==> deq) (plus (A := A)).
  Proof.
    intros ? ? e ? ? e'. apply paths_deq. exact (ap011 plus (deq_paths e) (deq_paths e')).
  Qed.

  #[export] Instance deq_mult_Proper `{Mult A} : Proper (deq ==> deq ==> deq) (mult (A := A)).
  Proof.
    intros ? ? e ? ? e'. apply paths_deq. exact (ap011 mult (deq_paths e) (deq_paths e')).
  Qed.

  #[export] Instance deq_neg_Proper `{Neg A} : Proper (deq ==> deq) (neg (A := A)).
  Proof. intros ? ? e. apply paths_deq. exact (ap neg (deq_paths e)). Qed.

  #[export] Instance deq_inv_Proper `{Inv A} : Proper (deq ==> deq) (inv (A := A)).
  Proof. intros ? ? e. apply paths_deq. exact (ap inv (deq_paths e)). Qed.

End DecEq.

(** * 3. The ring and field theories *)

Definition decring_theory (A : Type) `{IsCommutativeRing A} `{DecidablePaths A}
  : ring_theory 0 1 plus mult (fun x y => x - y) neg (@deq A _).
Proof.
  constructor; intros; apply paths_deq.
  - exact (monoid_unit_l _).
  - exact (abgroup_comm _ _).
  - exact (sg_assoc _ _ _).
  - exact (monoid_unit_l _).
  - exact (cring_mult_comm _ _).
  - exact (sg_assoc _ _ _).
  - exact (ring_distr_r _ _ _).
  - reflexivity.
  - exact (group_inv_r _).
Defined. (* data: its value is computed with *)

Definition decfield_theory (A : Type) `{IsDecField A} `{DecidablePaths A}
  : field_theory 0 1 plus mult (fun x y => x - y) neg (fun x y => x / y) inv (@deq A _).
Proof.
  constructor.
  - exact (decring_theory A).
  - intro e. exact (Empty_rec (decfield_nontrivial (deq_paths e))).
  - intros; apply deq_refl.
  - intros x ne. apply paths_deq.
    refine (decfield_inv_l x _).
    exact (fun e => match ne (paths_deq e) with end).
Defined. (* data: its value is computed with *)

(** Close a path between ring or field expressions over a carrier whose
    theory the current section registered. *)
Ltac dec_ring := apply deq_paths; ring.
Ltac dec_field := apply deq_paths; field.

(** * 4. Examples *)

Example deq_int_two : deq (A := Int) (1 + 1) 2 := Logic.I.

Section Example.

  Local Unset Universe Polymorphism.

  Context {A : Type} `{IsDecField A} `{DecidablePaths A}.

  Add Field example_field : (decfield_theory A).

  Example dec_ring_square (x y : A)
    : (x + y) * (x + y) = x * x + 2 * (x * y) + y * y.
  Proof. dec_ring. Qed.

  Example dec_field_half (x : A) (two_ne : (2 : A) <> 0) : x / 2 + x / 2 = x.
  Proof. dec_field. intro e. exact (match two_ne (deq_paths e) with end). Qed.

End Example.
