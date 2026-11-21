(** Order reasoning utilities for the reals.

    [Rle] is defined transparently as (Rlt x y) + (x = y), so every
    order lemma here is proved from the laws Axioms.v re-exports from
    Reals/Laws.

    This file provides:
    - Non-zero from strict inequality; a path as an inequality
      ([Rle_of_eq])
    - Decidable paths, by trichotomy (since 2026-10-20)

    Until 2026-11-17 it also had the Prop-valued disequalities
    [Rlt_Req_neq'] and [neq_not_Req] and the tactics [lra_ring],
    [solve_nonzero] and [field_lra] over [Reals/Ring]'s [Req];
    [cring_hyp] and [cfield_lra] ([Hierarchy/CRingTactic],
    [Hierarchy/CFieldTactic]) replace the tactics.

    Layer: Reals.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Hierarchy Require OrderedField.
From Quince.Reals Require Import Axioms Derived.
Local Open Scope hierarchy_scope.

(** * Non-zero from ordering *)

Definition Rlt_neq `{ua : Univalence}
  (x : R) (Hlt : 0 < x) : x <> 0 := fun e => OrderedField.ne_of_lt (H6 := R_strict_ordered_ring) 0 x Hlt e^.

Definition Rlt_neq_neg `{ua : Univalence}
  (x : R) : x < 0 -> x <> 0 := OrderedField.ne_of_lt (H6 := R_strict_ordered_ring) x 0.

(** A path as an inequality, for [linarith], which reads [≤] hypotheses
    but not paths between compound terms. *)
Lemma Rle_of_eq (a b : R) (e : a = b) : a ≤ b.
Proof. destruct e. exact (Rle_refl a). Qed.

(** Paths in [R] are decidable, by trichotomy: the decision of every
    ordered field. Not an instance, so that no proof over [R] picks up a
    decision it does not ask for. *)
Definition R_decpaths `{lem : ExcludedMiddle} `{ua : Univalence} : DecidablePaths R
  := OrderedField.ordered_field_decidable_paths (H7 := R_ordered_field).

Example R_decpaths_refl `{lem : ExcludedMiddle} `{ua : Univalence}
  : match R_decpaths R0 R0 with inl _ => Unit | inr _ => Empty end.
Proof. destruct (R_decpaths R0 R0) as [_ | n]; [exact tt | exact (n idpath)]. Qed.
