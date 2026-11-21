(** The first laws of the binary integers: addition commutative with
    unit [0], multiplication with zero [0] and unit [1], [-n] inverse to
    [n]; negation injective (its involutivity is BinIntOps'
    [binint_negation_negation]), distributing over addition and
    commuting with the doublings and with the difference of positive
    numbers; the successor an equivalence with inverse the predecessor.

    Re-proved from Coq-HoTT Spaces.BinInt.Spec (lines 1–162) onto the
    Quince tower, with upstream's names and proofs, over Numbers/BinInt's
    constructors [Zneg], [Z0], [Zpos]. How the difference of positive
    numbers meets successors and predecessors is Numbers/BinIntPosSub;
    associativity and distributivity are Numbers/BinIntAssoc.

    Contents:
    1. Units and inverses
    2. Negation, successor and predecessor

    Layer: Numbers.

    Provenance: Coq-HoTT; module HoTT.Spaces.BinInt.Spec (lines 1–162); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 132 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Numbers Require Import Pos PosLaws PosMult BinInt BinIntOps.

Local Set Universe Minimization ToSet.
Local Open Scope binint_scope.

(** * 1. Units and inverses *)

(** ** Addition is commutative *)

Lemma binint_add_comm n m : n + m = m + n.
Proof.
  destruct n, m; trivial. all: cbn.
  all: apply ap, pos_add_comm.
Qed.

(** ** Zero is the additive identity. *)

Definition binint_add_0_l n : 0 + n = n
  := 1.

Lemma binint_add_0_r n : n + 0 = n.
Proof.
  by destruct n.
Qed.

(** ** Multiplication by zero is zero *)

Definition binint_mul_0_l n : 0 * n = 0
  := 1.

Lemma binint_mul_0_r n : n * 0 = 0.
Proof.
  by destruct n.
Qed.

(** ** One is the multiplicative identity *)

Lemma binint_mul_1_l n : 1 * n = n.
Proof.
  by destruct n.
Qed.

Lemma binint_mul_1_r n : n * 1 = n.
Proof.
  destruct n; trivial; cbn; apply ap, pos_mul_1_r.
Qed.

(** ** Inverse laws *)

Lemma binint_pos_sub_diag n : binint_pos_sub n n = 0.
Proof.
  induction n; trivial; cbn.
  all: exact (ap binint_double IHn).
Qed.

Lemma binint_add_negation_l n : (-n) + n = 0.
Proof.
  destruct n; trivial; cbn; apply binint_pos_sub_diag.
Qed.

Lemma binint_add_negation_r n : n + (-n) = 0.
Proof.
  destruct n; trivial; cbn; apply binint_pos_sub_diag.
Qed.

(** * 2. Negation, successor and predecessor *)

(** ** Permutation of [neg] and [pos_succ] *)
Lemma binint_neg_pos_succ p : Zneg (pos_succ p) = binint_pred (Zneg p).
Proof.
  by destruct p.
Qed.

(** ** Permutation of [pos] and [pos_succ] *)
Lemma binint_pos_pos_succ p : Zpos (pos_succ p) = binint_succ (Zpos p).
Proof.
  by destruct p.
Qed.

(** ** Negation of a doubled positive integer *)
Lemma binint_negation_double a : - (binint_double a) = binint_double (- a).
Proof.
  by destruct a.
Qed.

(** Negation of the predecessor of a doubled positive integer. *)
Lemma binint_negation_pred_double a
  : - (binint_pred_double a) = binint_succ_double (- a).
Proof.
  by destruct a.
Qed.

(** Negation of the doubling of the successor of an positive. *)
Lemma binint_negation_succ_double a
  : - (binint_succ_double a) = binint_pred_double (- a).
Proof.
  by destruct a.
Qed.

(** Negation of subtraction of positive integers *)
Lemma binint_pos_sub_negation a b
  : - (binint_pos_sub a b) = binint_pos_sub b a.
Proof.
  revert a b.
  induction a as [|a ah|a ah];
  destruct b;
  cbn; trivial.
  all: rewrite ?binint_negation_double,
    ?binint_negation_succ_double,
    ?binint_negation_pred_double.
  all: apply ap, ah.
Qed.

(** ** [binint_succ] is a retract of [binint_pred] *)
Definition binint_succ_pred : binint_succ o binint_pred == idmap.
Proof.
  intros [n | | n]; [|trivial|].
  all: destruct n; trivial.
  1,2: cbn; apply ap.
  1: apply pos_pred_double_succ.
  rewrite pos_add_1_r.
  apply pos_succ_pred_double.
Qed.

(** ** [binint_pred] is a retract of [binint_succ] *)
Definition binint_pred_succ : binint_pred o binint_succ == idmap.
Proof.
  intros [n | | n]; [|trivial|].
  all: destruct n; trivial.
  1,2: cbn; apply ap.
  1: rewrite pos_add_1_r.
  1: apply pos_succ_pred_double.
  apply pos_pred_double_succ.
Qed.

(** ** The successor auto-equivalence. *)
Global Instance isequiv_binint_succ : IsEquiv binint_succ | 0
  := isequiv_adjointify binint_succ _ binint_succ_pred binint_pred_succ.

Definition equiv_binint_succ : BinInt <~> BinInt
  := Build_Equiv _ _ _ isequiv_binint_succ.

Example equiv_binint_succ_inverse_zero : equiv_binint_succ^-1 0 = -1
  := idpath.

(** ** Negation distributes over addition *)
Lemma binint_negation_add_distr n m : - (n + m) = - n + - m.
Proof.
 destruct n, m; simpl; trivial using binint_pos_sub_negation.
Qed.

(** ** Negation is injective *)
Lemma binint_negation_inj n m : -n = -m -> n = m.
Proof.
  destruct n, m; simpl; intro H.
  1: apply pos_inj in H.
  2: apply pos_neq_zero in H.
  3: apply pos_neq_neg in H.
  4: apply  zero_neq_pos in H.
  6: apply  zero_neq_neg in H.
  7: apply  neg_neq_pos in H.
  8: apply  neg_neq_zero in H.
  9: apply  neg_inj in H.
  all: by destruct H.
Qed.
