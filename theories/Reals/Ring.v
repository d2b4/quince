(** Three facts about the axiomatic reals that the files proved with
    [cring_paths] and [cfield_paths] still name: paths in [R] are
    decidable, multiplication distributes on the right, and a non-zero
    real's inverse is a left inverse.

    Until 2026-11-17 this file registered [R] with Rocq Stdlib's [ring]
    and [field] through a Prop-valued equality [Req], with the tactics
    [ring_paths] and [field_paths]; [cring_paths] and [cfield_paths]
    ([Hierarchy/CRingTactic], [Hierarchy/CFieldTactic]) replace them, and
    the file keeps its name so that its importers need not change.

    Layer: Reals.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Derived.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** Paths in [R] are decidable, by trichotomy. *)
Definition R_decidable_paths (x y : R) : Decidable (x = y).
Proof.
  destruct (Rlt_trichotomy x y) as [[l | e] | g].
  - right. intro e. exact (Rlt_irrefl x (transport (fun w => x < w) e^ l)).
  - left. exact e.
  - right. intro e. exact (Rlt_irrefl y (transport (fun w => y < w) e g)).
Defined. (* data: its value is computed with *)

Lemma Rmult_plus_distr_r : forall x y z : R, (x + y) * z = x * z + y * z.
Proof.
  intros. exact (Rmult_comm _ z @ Rmult_plus_distr_l z x y @
                 ap (fun w => w + _) (Rmult_comm z x) @
                 ap (fun w => _ + w) (Rmult_comm z y)).
Qed.

Lemma Rinv_l_left : forall x : R, x <> 0 -> (/ x) * x = 1.
Proof. intros x H. exact (Rmult_comm (/ x) x @ Rinv_l x H). Qed.

Example Rinv_l_left_one : (/ 1) * 1 = 1 := Rinv_l_left 1 R1_neq_R0.

End Classical.
