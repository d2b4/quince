(** Order reasoning utilities for the axiomatic reals.

    Now that Rle is defined transparently as (Rlt x y) + (x = y),
    all order lemmas are proved from the core axioms in Axioms.v.
    No additional axioms needed.

    This file provides:
    - Non-zero from strict inequality, and path disequalities as
      [Req] disequalities (field side conditions); a path as an
      inequality ([Rle_of_eq])
    - Decidable paths, by trichotomy (since 2026-10-20)
    - Convenience tactics (lra_ring, solve_nonzero, field_lra)

    Layer: Reals.
    Dependencies: Hierarchy Operations, Notations, OrderedField; Reals
        Axioms, Derived, Ring; HoTT Basics, Types; Stdlib Setoid, Morphisms,
        Ring, Field.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Hierarchy Require OrderedField.
From Quince.Reals Require Import Axioms Derived Ring.
From Stdlib Require Import Setoid Morphisms Ring Field.
Local Open Scope hierarchy_scope.

(** * Non-zero from ordering *)

Definition Rlt_neq (x : R) (Hlt : 0 < x) : x <> 0 := fun e => OrderedField.ne_of_lt (H6 := R_strict_ordered_ring) 0 x Hlt e^.

Lemma Rlt_Req_neq' : forall x : R, 0 < x -> Logic.not (Req x 0).
Proof.
  intros x Hlt Heq. exact (Empty_False (Rlt_neq x Hlt (Req_paths _ _ Heq))).
Qed.

Definition Rlt_neq_neg (x : R) : x < 0 -> x <> 0 := OrderedField.ne_of_lt (H6 := R_strict_ordered_ring) x 0.

(** A path as an inequality, for [linarith], which reads [≤] hypotheses
    but not paths between compound terms. *)
Lemma Rle_of_eq (a b : R) (e : a = b) : a ≤ b.
Proof. destruct e. exact (Rle_refl a). Qed.

(** A path disequality as the [Req] side condition [field] asks for. *)
Lemma neq_not_Req (x y : R) : x <> y -> Logic.not (Req x y).
Proof. intros h q. exact (Empty_False (h (Req_paths _ _ q))). Qed.

(** Paths in [R] are decidable, by trichotomy: the decision of every
    ordered field. Not an instance, so that no proof over [R] picks up a
    decision it does not ask for. *)
Definition R_decpaths : DecidablePaths R
  := OrderedField.ordered_field_decidable_paths (H7 := R_ordered_field).

Example R_decpaths_refl : match R_decpaths R0 R0 with inl _ => Unit | inr _ => Empty end.
Proof. destruct (R_decpaths R0 R0) as [_ | n]; [exact tt | exact (n idpath)]. Qed.

(** Rle-based non-equality: if x ≤ y and y < z, then x ≠ z is sometimes
    useful but the primary use case is 0 < x -> x ≠ 0 (above). *)

(** * Linear equation solver *)

(** Solve a paths goal that follows from hypotheses by trying
    each hypothesis as a rewrite source, then ring. *)
Ltac lra_ring :=
  apply Req_paths;
  first [
    ring |
    match goal with
    | H : @paths R _ _ |- _ =>
        apply paths_Req in H; rewrite H; ring
    | H : @paths R _ _ |- _ =>
        apply paths_Req in H; rewrite <- H; ring
    end
  ].

(** * Field + order convenience *)

(** Automatically discharge non-zero Req side conditions from
    positivity hypotheses in context. *)
Ltac solve_nonzero :=
  repeat first [
    assumption |
    split |
    apply Rlt_Req_neq'; assumption |
    apply Rlt_Req_neq'; eassumption
  ].

(** field_lra: solve a field equality + discharge non-zero conditions. *)
Ltac field_lra := field_paths; solve_nonzero.
