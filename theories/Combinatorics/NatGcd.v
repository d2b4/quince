(** The greatest common divisor of natural numbers: its values at [0]
    and [1], its divisibility characterisation and uniqueness,
    commutativity and associativity, positivity, and its invariance
    under adding a multiple or subtracting.

    Re-proved from Coq-HoTT (commit fd312335), module
    Spaces.Nat.Division, lines 678–856; the Coq-HoTT contributors. The
    module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md); its proofs are upstream's, over the
    kernel's Spaces.Nat.Core. Combinatorics/NatDivision re-exports the
    whole module.

    Contents:
    1. Greatest Common Divisor
    2. Examples

    Layer: Combinatorics.

    Provenance: Coq-HoTT; module HoTT.Spaces.Nat.Division (lines 678–856:
    nat_gcd_zero_l to nat_gcd_r_sub); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 155 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Spaces.Nat.Core.
From Quince.Combinatorics Require Import NatDivides NatDivMod NatDivModLaws.

Local Set Universe Minimization ToSet.

Local Open Scope nat_scope.

(** * 1. Greatest Common Divisor *)

(** The greatest common divisor of [0] and a number is the number itself. *)
Definition nat_gcd_zero_l n : nat_gcd 0 n = n := idpath.

(** The greatest common divisor of a number and [0] is the number itself. *)
Definition nat_gcd_zero_r n : nat_gcd n 0 = n.
Proof.
  induction n; simpl; only 1: reflexivity.
  by rewrite nat_sub_cancel.
Qed.

(** The greatest common divisor of [1] and any number is [1]. *)
Definition nat_gcd_one_l n : nat_gcd 1 n = 1 := idpath.

(** The greatest common divisor of any number and [1] is [1]. *)
Definition nat_gcd_one_r n : nat_gcd n 1 = 1.
Proof.
  destruct n; trivial.
  simpl.
  destruct n; trivial.
  rewrite nat_sub_succ_l; only 2: exact _.
  by rewrite nat_sub_cancel.
Qed.

(** Idempotency. *)
Definition nat_gcd_idem n : nat_gcd n n = n.
Proof.
  induction n.
  1: reflexivity.
  unfold nat_gcd; fold nat_gcd.
  by rewrite nat_mod_cancel.
Defined. (* computes: NumberTheory/IntBezout's Example reduces nat_bezout through it *)

(** We can prove that the greatest common divisor of [n] and [m] divides
    both [n] and [m]. This proof requires strong induction. *)
Definition nat_divides_l_gcd n m : (nat_gcd n m | n) /\ (nat_gcd n m | m).
Proof.
  revert n m; snapply nat_ind_strong; intros n IHn m.
  destruct n.
  1: split; exact _.
  destruct (IHn (m mod n.+1) _ n.+1) as [H1 H2].
  unfold nat_gcd; fold nat_gcd.
  set (n' := n.+1) in *.
  split; only 1: exact H2.
  set (r := m mod n'); rewrite (nat_div_mod_spec m n'); unfold r; clear r.
  exact _.
Defined. (* data: a divisibility carries its quotient *)

(** The greatest common divisor of [n] and [m] divides [n]. *)
Instance nat_divides_l_gcd_l n m : (nat_gcd n m | n)
  := fst (nat_divides_l_gcd n m).

(** The greatest common divisor of [n] and [m] divides [m]. *)
Instance divides_l_nat_gcd_r n m : (nat_gcd n m | m)
  := snd (nat_divides_l_gcd n m).

(** We can prove that any common divisor of [n] and [m] divides the
    greatest common divisor of [n] and [m]. It is in that sense the
    greatest. *)
Instance nat_divides_r_gcd n m p : (p | n) -> (p | m) -> (p | nat_gcd n m).
Proof.
  revert n m p; snapply nat_ind_strong; intros n IHn m p H1 H2.
  destruct n; only 1: exact _.
  unfold nat_gcd; fold nat_gcd.
  apply IHn; only 1,3: exact _.
  rewrite (nat_div_mod_spec m n.+1) in H2.
  apply nat_divides_add_r in H2; exact _.
Defined. (* data: a divisibility carries its quotient *)

Definition nat_divides_r_iff_divides_r_gcd n m p
  : (p | n) * (p | m) <-> (p | nat_gcd n m).
Proof.
  split; [intros [H1 H2] | intros H; split]; exact _.
Defined. (* data: a divisibility carries its quotient *)

(** If [p] is divisible by all common divisors of [n] and [m], and [p]
    is also a common divisor, then it must necessarily be equal to the
    greatest common divisor. *)
Definition nat_gcd_unique n m p
  (H : forall q, (q | n) -> (q | m) -> (q | p))
  : (p | n) -> (p | m) -> nat_gcd n m = p.
Proof.
  intros H1 H2.
  rapply nat_divides_antisym.
Defined. (* computes: NumberTheory/IntBezout's Example reduces nat_bezout through it *)

(** As a corollary of uniqueness, we get that the greatest common
    divisor operation is commutative. *)
Definition nat_gcd_comm n m : nat_gcd n m = nat_gcd m n.
Proof.
  rapply nat_gcd_unique.
Defined. (* computes: NumberTheory/IntBezout's Example reduces nat_bezout through it *)

(** [nat_gcd] is associative. *)
Definition nat_gcd_assoc n m k : nat_gcd n (nat_gcd m k) = nat_gcd (nat_gcd n m) k.
Proof.
  rapply nat_gcd_unique.
  - rapply (nat_divides_trans (nat_divides_l_gcd_l _ _)).
  - apply nat_divides_r_gcd; rapply nat_divides_trans.
Qed.

(** If [nat_gcd n m] is [0], then [n] must also be [0]. *)
Definition nat_gcd_is_zero_l n m : nat_gcd n m = 0 -> n = 0.
Proof.
  intros H.
  generalize (nat_divides_l_gcd_l n m).
  rewrite H.
  intros [x p].
  exact (p^ @ nat_mul_zero_r _).
Qed.

(** If [nat_gcd n m] is [0], then [m] must also be [0]. *)
Definition nat_gcd_is_zero_r n m : nat_gcd n m = 0 -> m = 0.
Proof.
  rewrite nat_gcd_comm.
  apply nat_gcd_is_zero_l.
Qed.

(** [nat_gcd n m] is [0] if and only if both [n] and [m] are [0]. *)
Definition nat_gcd_zero_iff_zero n m : nat_gcd n m = 0 <-> n = 0 /\ m = 0.
Proof.
  split.
  - split.
    + by apply (nat_gcd_is_zero_l _ m).
    + by apply (nat_gcd_is_zero_r n).
  - intros [-> ->].
    reflexivity.
Qed.

(** [nat_gcd] is positive for positive inputs. *)
Instance nat_gcd_pos n m : 0 < n -> 0 < m -> 0 < nat_gcd n m.
Proof.
  intros H1 H2.
  apply lt_iff_not_geq.
  intros H3; hnf in H3.
  apply path_zero_leq_zero_r in H3.
  apply nat_gcd_zero_iff_zero in H3.
  destruct H3 as [->].
  contradiction (not_lt_zero_r _ H1).
Qed.

Definition nat_gcd_l_add_r_mul n m k : nat_gcd (n + k * m) m = nat_gcd n m.
Proof.
  rapply nat_gcd_unique.
  intros q H1 H2.
  rapply nat_divides_r_gcd.
  rapply (nat_divides_add_l _ _ (k * m)).
Qed.

Definition nat_gcd_r_add_r_mul n m k : nat_gcd n (m + k * n) = nat_gcd n m.
Proof.
  lhs napply nat_gcd_comm.
  rhs napply nat_gcd_comm.
  napply nat_gcd_l_add_r_mul.
Qed.

Definition nat_gcd_l_add_r n m : nat_gcd (n + m) m = nat_gcd n m.
Proof.
  rhs_V exact (nat_gcd_l_add_r_mul n m 1).
  by rewrite nat_mul_one_l.
Qed.

Definition nat_gcd_r_add_r n m : nat_gcd n (m + n) = nat_gcd n m.
Proof.
  lhs napply nat_gcd_comm.
  rhs napply nat_gcd_comm.
  napply nat_gcd_l_add_r.
Qed.

Definition nat_gcd_l_sub n m : m <= n -> nat_gcd (n - m) m = nat_gcd n m.
Proof.
  intros H.
  lhs_V napply nat_gcd_l_add_r.
  by rewrite (nat_add_sub_l_cancel H).
Qed.

Definition nat_gcd_r_sub n m : n <= m -> nat_gcd n (m - n) = nat_gcd n m.
Proof.
  intros H.
  lhs napply nat_gcd_comm.
  rhs napply nat_gcd_comm.
  rapply nat_gcd_l_sub.
Qed.

(** * 2. Examples *)

Example nat_gcd_twelve_eighteen : nat_gcd 12 18 = 6 := idpath.

Example nat_gcd_comm_example : nat_gcd 12 18 = nat_gcd 18 12 := idpath.
