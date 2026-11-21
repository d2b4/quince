(** Two, its inverse, and the density of the order on the rationals:
    the midpoint of two rationals lies strictly between them.

    Until 2026-11-17 this file also registered [Q] with Rocq Stdlib's
    [ring] and [field] through a Prop-valued equality [Qeq], with the
    tactics [q_ring] and [q_field]; [cring_paths] and [cfield_paths]
    ([Hierarchy/CRingTactic], [Hierarchy/CFieldTactic]) replace them, and
    the file keeps its name so that its importers need not change.

    Contents:
    1. Two, its inverse, and density

    Layer: Numbers.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing CFieldTactic.
From Quince.Numbers Require Import Rationals RationalsRing RationalsField
 RationalsOrderedField.
Local Open Scope hierarchy_scope.
Local Set Universe Minimization ToSet.

(** * 1. Two, its inverse, and density *)

Definition Q_two : Q := 1 + 1.

Lemma Q_two_pos : 0 < Q_two.
Proof. reflexivity. Qed.

Lemma Q_half_pos : 0 < / Q_two.
Proof. reflexivity. Qed.

Lemma Q_two_neq : Q_two <> 0.
Proof. intro e. exact (Q_lt_irrefl 0 (transport (lt 0) e Q_two_pos)). Qed.

Example Q_half_value : / Q_two + / Q_two = 1.
Proof. unfold Q_two. cfield_paths. exact Q_two_neq. Qed.

Definition Q_mid (x y : Q) : Q := (x + y) / Q_two.

Lemma Q_mid_lt_l (x y : Q) : x < y -> x < Q_mid x y.
Proof.
  intro p.
  refine (transport (fun w => w < Q_mid x y) (_ : (x + x) / Q_two = x) _).
  - unfold Q_two. cfield_paths. exact Q_two_neq.
  - exact (Q_mult_lt_r _ _ _ Q_half_pos (strict_ordered_ring_plus_lt_l x x y p)).
Qed.

Lemma Q_mid_lt_r (x y : Q) : x < y -> Q_mid x y < y.
Proof.
  intro p.
  refine (transport (fun w => Q_mid x y < w) (_ : (y + y) / Q_two = y) _).
  - unfold Q_two. cfield_paths. exact Q_two_neq.
  - exact (Q_mult_lt_r _ _ _ Q_half_pos (strict_ordered_ring_plus_lt_r x y y p)).
Qed.
