(** The difference of positive numbers [binint_pos_sub] on the binary
    integers, against successors and predecessors: subtracting from a
    successor or a successor, the doublings of a difference, the
    cancellation of successors, and the predecessor and negation of a
    difference.

    Re-proved from Coq-HoTT Spaces.BinInt.Spec (lines 163–275) onto the
    Quince tower, with upstream's names and proofs, over Numbers/BinInt's
    constructors [Zneg], [Z0], [Zpos].

    Layer: Numbers.

    Provenance: Coq-HoTT; module HoTT.Spaces.BinInt.Spec (lines 163–275);
    commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 105 upstream lines;
    mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Numbers Require Import Pos PosLaws BinInt BinIntOps.

Local Set Universe Minimization ToSet.
Local Open Scope binint_scope.

(** ** Subtracting 1 from a successor gives the positive integer. *)
Lemma binint_pos_sub_succ_l a
  : binint_pos_sub (pos_succ a) 1%pos = Zpos a.
Proof.
  destruct a; trivial.
  cbn; apply ap, pos_pred_double_succ.
Qed.

(** ** Subtracting a successor from 1 gives minus the integer. *)
Lemma binint_pos_sub_succ_r a
  : binint_pos_sub 1%pos (pos_succ a) = Zneg a.
Proof.
  destruct a; trivial.
  cbn; apply ap, pos_pred_double_succ.
Qed.

(** ** Interaction of doubling functions and subtraction *)

Lemma binint_succ_double_binint_pos_sub a b
  : binint_succ_double (binint_pos_sub a (pos_succ b))
    = binint_pred_double (binint_pos_sub a b).
Proof.
  revert a b.
  induction a; induction b; trivial.
  + cbn; apply ap.
    by rewrite pos_pred_double_succ.
  + destruct a; trivial.
  + cbn; destruct (binint_pos_sub a b); trivial.
  + cbn.
    rewrite <- IHa.
    destruct (binint_pos_sub a (pos_succ b)); trivial.
  + destruct a; trivial.
  + cbn; destruct (binint_pos_sub a b); trivial.
  + cbn.
    rewrite IHa.
    cbn; destruct (binint_pos_sub a b); trivial.
Qed.

Lemma binint_pred_double_binint_pos_sub a b
  : binint_pred_double (binint_pos_sub (pos_succ a) b)
    = binint_succ_double (binint_pos_sub a b).
Proof.
  revert a b.
  induction a; induction b; trivial.
  + by destruct b.
  + by destruct b.
  + cbn; by destruct (binint_pos_sub a b).
  + cbn; by destruct (binint_pos_sub a b).
  + cbn; apply ap.
    by rewrite pos_pred_double_succ.
  + cbn.
    rewrite <- IHa.
    by destruct (binint_pos_sub (pos_succ a) b).
  + cbn.
    rewrite IHa.
    by destruct (binint_pos_sub a b).
Qed.

(** ** Subtractions cancel successors. *)
Lemma binint_pos_sub_succ_succ a b
  : binint_pos_sub (pos_succ a) (pos_succ b) = binint_pos_sub a b.
Proof.
  rewrite <- 2 pos_add_1_r.
  revert a b.
  induction a; induction b; trivial.
  1: destruct b; trivial.
  { destruct b; trivial.
    cbn; apply ap.
    by rewrite pos_pred_double_succ. }
  1: destruct a; trivial.
  1: apply binint_succ_double_binint_pos_sub.
  { destruct a; trivial.
    cbn; apply ap, ap, pos_pred_double_succ. }
  1: apply binint_pred_double_binint_pos_sub.
  cbn; apply ap.
  rewrite <- 2 pos_add_1_r.
  apply IHa.
Qed.

(** ** Predecessor of a subtraction is the subtraction of a successor. *)
Lemma binint_pred_pos_sub_r a b
  : binint_pred (binint_pos_sub a b) = binint_pos_sub a (pos_succ b).
Proof.
  revert a.
  induction b as [|b bH] using pos_peano_ind.
  1: destruct a; trivial; destruct a; trivial.
  intro a.
  revert b bH.
  induction a as [|a aH] using pos_peano_ind.
  { intros b bH.
    rewrite <- bH.
    destruct b; trivial.
    cbn; apply ap.
    rewrite 2 pos_add_1_r.
    rewrite pos_succ_pred_double.
    rewrite pos_pred_double_succ.
    trivial. }
  intros b bH.
  rewrite 2 binint_pos_sub_succ_succ.
  apply bH.
Qed.

(** ** Negation of the predecessor is an involution. *)
Lemma binint_negation_pred_negation_red x
  : - binint_pred (- binint_pred x) = x.
Proof.
  destruct x as [x| |x]; trivial;
  destruct x; trivial; cbn; apply ap.
  1: apply pos_pred_double_succ.
  rewrite pos_add_1_r.
  apply pos_succ_pred_double.
Qed.
