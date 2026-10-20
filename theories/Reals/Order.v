(** Order reasoning utilities for the axiomatic reals.

    Now that Rle is defined transparently as (Rlt x y) + (x = y),
    all order lemmas are proved from the core axioms in Axioms.v.
    No additional axioms needed.

    This file provides:
    - Non-zero from strict inequality (field side conditions)
    - Decidable paths, by trichotomy (since 2026-10-20)
    - Convenience tactics (lra_ring, solve_nonzero, field_lra)

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring.
From Stdlib Require Import Setoid Morphisms Ring Field.
Local Open Scope hierarchy_scope.

(** * Non-zero from ordering *)

Lemma Rlt_neq : forall x : R, 0 < x -> x <> 0.
Proof.
  intros x Hlt Heq. destruct Heq. exact (Rlt_irrefl 0 Hlt).
Defined.

Lemma Rlt_Req_neq' : forall x : R, 0 < x -> Logic.not (Req x 0).
Proof.
  intros x Hlt Heq. exact (Empty_False (Rlt_neq x Hlt (Req_paths _ _ Heq))).
Defined.

Lemma Rlt_neq_neg : forall x : R, x < 0 -> x <> 0.
Proof.
  intros x Hlt Heq. destruct Heq. exact (Rlt_irrefl 0 Hlt).
Defined.

(** Paths in [R] are decidable, by trichotomy. Not an instance, so
    that no proof over [R] picks up a decision it does not ask for. *)
Definition R_decpaths : DecidablePaths R.
Proof.
  intros x y. destruct (Rlt_trichotomy x y) as [[Hlt | Heq] | Hgt].
  - right. intro p. destruct p. exact (Rlt_irrefl x Hlt).
  - left. exact Heq.
  - right. intro p. destruct p. exact (Rlt_irrefl x Hgt).
Defined.

Example R_decpaths_refl : match R_decpaths R0 R0 with inl _ => Unit | inr _ => Empty end.
Proof. destruct (R_decpaths R0 R0) as [_ | n]; [exact tt | exact (n idpath)]. Defined.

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
