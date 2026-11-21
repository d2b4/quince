(** Associativity of the binary integers' addition and
    multiplication, addition with the successor and the predecessor,
    commutativity of multiplication, and its distributivity over
    addition.

    Re-proved from Coq-HoTT Spaces.BinInt.Spec (lines 276–458) onto the
    Quince tower, with upstream's names and proofs, over Numbers/BinInt's
    constructors [Zneg], [Z0], [Zpos]. The commutative ring
    these laws make is Numbers/BinIntRing.

    Contents:
    1. Addition
    2. Multiplication

    Layer: Numbers.

    Provenance: Coq-HoTT; module HoTT.Spaces.BinInt.Spec (lines 276–458);
    commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 169 upstream lines;
    mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Numbers Require Import Pos PosOps PosLaws PosMult BinInt BinIntOps
  BinIntLaws BinIntPosSub.

Local Set Universe Minimization ToSet.
Local Open Scope binint_scope.

(** * 1. Addition *)

(** ** Predecessor of a sum is the sum with a predecessor *)
Lemma binint_pred_add_r a b
  : binint_pred (a + b) = a + binint_pred b.
Proof.
  revert a b.
  intros [a| |a] [b| |b]; trivial.
  + cbn; apply ap.
    by rewrite pos_add_assoc.
  + revert a.
    induction b as [|b bH] using pos_peano_ind.
    - intro a; exact (binint_pred_succ (Zneg a)).
    - intro a.
      rewrite <- pos_add_1_r.
      rewrite (binint_pred_succ (Zpos b)).
      rewrite binint_add_comm.
      cbn.
      rewrite pos_add_1_r.
      rewrite <- binint_pos_sub_negation.
      rewrite <- binint_pred_pos_sub_r.
      apply binint_negation_inj.
      rewrite binint_pos_sub_negation.
      apply binint_negation_pred_negation_red.
  + cbn.
    rewrite pos_add_1_r.
    apply binint_pred_pos_sub_r.
  + revert a.
    induction b as [|b bH] using pos_peano_ind.
    - intro a; exact (binint_pred_succ (Zpos a)).
    - intro a.
      rewrite <- pos_add_1_r.
      rewrite (binint_pred_succ (Zpos b)).
      cbn; rewrite pos_add_assoc.
      change (binint_pred (binint_succ (Zpos (a + b)%pos)) = Zpos a + Zpos b).
      apply binint_pred_succ.
Qed.

(** ** Subtraction from a sum is the sum of a subtraction *)
Lemma binint_pos_sub_add (a b c : Pos)
  : binint_pos_sub (a + b)%pos c = Zpos a + binint_pos_sub b c.
Proof.
  revert c b a.
  induction c as [|c ch] using pos_peano_ind.
  { intros b a.
    change (binint_pred (Zpos a + Zpos b) = Zpos a + (binint_pred (Zpos b))).
    apply binint_pred_add_r. }
  intros b a.
  rewrite <- binint_pred_pos_sub_r.
  rewrite ch.
  rewrite <- binint_pred_pos_sub_r.
  apply binint_pred_add_r.
Qed.

(** An auxiliary lemma used to prove associativity. *)
Lemma binint_add_assoc_pos p n m : Zpos p + (n + m) = Zpos p + n + m.
Proof.
  destruct n as [n| |n], m as [m| |m]; trivial.
  - cbn; apply binint_negation_inj.
    rewrite !binint_negation_add_distr, !binint_pos_sub_negation.
    rewrite binint_add_comm, pos_add_comm.
    apply binint_pos_sub_add.
  - symmetry.
    apply binint_add_0_r.
  - by rewrite <- binint_pos_sub_add, binint_add_comm,
      <- binint_pos_sub_add, pos_add_comm.
  - symmetry.
    apply binint_pos_sub_add.
  - cbn; apply ap, pos_add_assoc.
Qed.

(** ** Associativity of addition *)
Lemma binint_add_assoc n m p : n + (m + p) = n + m + p.
Proof.
  destruct n.
  - apply binint_negation_inj.
    rewrite !binint_negation_add_distr.
    apply binint_add_assoc_pos.
  - trivial.
  - apply binint_add_assoc_pos.
Qed.

(** ** Relationship between [int_succ], [int_pred] and addition. *)
Lemma binint_add_succ_l a b : binint_succ a + b = binint_succ (a + b).
Proof.
  rewrite <- binint_add_assoc, (binint_add_comm 1 b).
  apply binint_add_assoc.
Qed.

Lemma binint_add_succ_r a b : a + binint_succ b = binint_succ (a + b).
Proof.
  apply binint_add_assoc.
Qed.

Lemma binint_add_pred_l a b : binint_pred a + b = binint_pred (a + b).
Proof.
  rewrite <- binint_add_assoc, (binint_add_comm (-1) b).
  apply binint_add_assoc.
Qed.

Lemma binint_add_pred_r a b : a + binint_pred b = binint_pred (a + b).
Proof.
  apply binint_add_assoc.
Qed.

(** * 2. Multiplication *)

(** ** Commutativity of multiplication *)
Lemma binint_mul_comm n m : n * m = m * n.
Proof.
  destruct n, m; cbn; try reflexivity;
  apply ap; apply pos_mul_comm.
Qed.

(** Distributivity of multiplication over addition *)

Lemma binint_pos_sub_mul_pos n m p
  : binint_pos_sub n m * Zpos p = binint_pos_sub (n * p)%pos (m * p)%pos.
Proof.
  rewrite binint_mul_comm.
  rewrite 2 (pos_mul_comm _ p).
  induction p.
  { rewrite 2 pos_mul_1_l.
    apply binint_mul_1_l. }
  { cbn.
    rewrite <- IHp.
    set (binint_pos_sub n m) as k.
    by destruct k. }
  cbn.
  rewrite binint_pos_sub_add.
  rewrite <- (binint_pos_sub_negation _ (x0 _)).
  rewrite binint_pos_sub_add.
  rewrite binint_negation_add_distr.
  rewrite binint_pos_sub_negation.
  rewrite binint_add_assoc.
  cbn.
  rewrite <- IHp.
  set (binint_pos_sub n m) as k.
  by destruct k.
Qed.

Lemma binint_pos_sub_mul_neg n m p
  : binint_pos_sub m n  * Zneg p = binint_pos_sub (n * p)%pos (m * p)%pos.
Proof.
  rewrite binint_mul_comm.
  rewrite 2 (pos_mul_comm _ p).
  induction p.
  { rewrite 2 pos_mul_1_l.
    rewrite <- binint_pos_sub_negation.
    by destruct (binint_pos_sub n m). }
  { cbn.
    rewrite <- IHp.
    rewrite <- binint_pos_sub_negation.
    set (binint_pos_sub n m) as k.
    by destruct k. }
  cbn.
  rewrite binint_pos_sub_add.
  rewrite <- (binint_pos_sub_negation _ (x0 _)).
  rewrite binint_pos_sub_add.
  rewrite binint_negation_add_distr.
  rewrite binint_pos_sub_negation.
  rewrite binint_add_assoc.
  cbn.
  rewrite <- IHp.
  rewrite <- (binint_pos_sub_negation m).
  set (binint_pos_sub m n) as k.
  by destruct k.
Qed.

Lemma binint_mul_add_distr_r n m p : (n + m) * p = n * p + m * p.
Proof.
  induction p; destruct n, m; cbn; trivial; try f_ap;
  try apply pos_mul_add_distr_r;
  try apply binint_pos_sub_mul_neg;
  try apply binint_pos_sub_mul_pos;
  apply binint_mul_0_r.
Qed.

Lemma binint_mul_add_distr_l n m p : n * (m + p) = n * m + n * p.
Proof.
  rewrite 3 (binint_mul_comm n); apply binint_mul_add_distr_r.
Qed.

Lemma binint_mul_assoc n m p : n * (m * p) = n * m * p.
Proof.
  destruct n, m, p; cbn; trivial; f_ap; apply pos_mul_assoc.
Qed.
