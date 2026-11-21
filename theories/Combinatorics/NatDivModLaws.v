(** Laws of division of natural numbers: cancelling an added multiple on
    the right, injectivity of multiplication by a positive number,
    division distributing over a sum of multiples, monotonicity, the
    remainder by [0] and [1], a quotient by [b ≥ 2] below a positive
    dividend, [n < b (n / b + 1)], and divisibility as a zero remainder,
    which makes divisibility decidable.

    Re-proved from Coq-HoTT (commit fd312335), module
    Spaces.Nat.Division, lines 343–505; the Coq-HoTT contributors. The
    module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md); its proofs are upstream's, over the
    kernel's Spaces.Nat.Core, except [nat_div_lt_self] and
    [nat_lt_mul_div_succ], which are original. Combinatorics/NatDivision re-exports the whole module.

    Contents:
    1. Distribution, monotonicity and remainders
    2. Examples

    Layer: Combinatorics.

    Provenance: Coq-HoTT; module HoTT.Spaces.Nat.Division (lines 343–505:
    nat_div_mul_add_cancel_r to nat_divides_sub_mod); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 144 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Spaces.Nat.Core.
From Quince.Combinatorics Require Import NatDivides NatDivMod.

Local Set Universe Minimization ToSet.

Local Open Scope nat_scope.

(** * 1. Distribution, monotonicity and remainders *)


Definition nat_div_mul_add_cancel_r n m k : 0 < m -> (n * m + k) / m = n + k / m.
Proof.
  rewrite nat_mul_comm.
  apply nat_div_mul_add_cancel_l.
Qed.

(** If [k] is positive, then multiplication on the left is injective;
    that is, if [k * m = k * n], then [m = n]. *)
Definition isinj_nat_mul_l k : 0 < k -> IsInjective (nat_mul k).
Proof.
  intros kp m n p.
  lhs_V rapply (nat_div_mul_cancel_l k).
  rhs_V rapply (nat_div_mul_cancel_l k).
  exact (ap (fun x => x / k) p).
Qed.

(** If [k] is positive, then multiplication on the right is injective;
    that is, if [m * k = n * k], then [m = n]. *)
Definition isinj_nat_mul_r k : 0 < k -> IsInjective (fun n => nat_mul n k).
Proof.
  intros kp m n p.
  lhs_V rapply (nat_div_mul_cancel_r _ k).
  rhs_V rapply (nat_div_mul_cancel_r _ k).
  exact (ap (fun x => x / k) p).
Qed.

(** When [d] divides one of the summands, division distributes over
    addition. *)
Definition nat_div_dist n m d
  : (d | n) -> (n + m) / d = n / d + m / d.
Proof.
  destruct d.
  1: reflexivity.
  intros [x []].
  rewrite nat_div_mul_cancel_r. 2: exact _.
  rapply nat_div_mul_add_cancel_r.
Qed.

Definition nat_div_dist' n m d
  : (d | m) -> (n + m) / d = n / d + m / d.
Proof.
  intros H.
  rewrite (nat_add_comm n m).
  rhs_V napply nat_add_comm.
  rapply nat_div_dist.
Qed.

(** In general, [n * (m / n)] is less than or equal to [m]. *)
Definition nat_leq_mul_div_l n m
  : n * (m / n) <= m.
Proof.
  set (tmp := n * (m / n));
    rewrite (nat_div_mod_spec m n);
    unfold tmp; clear tmp.
  exact _.
Qed.

(** When [n] divides [m], they are equal. *)
Definition nat_mul_div_cancel_r n m
  : (n | m) -> (m / n) * n = m.
Proof.
  destruct n.
  { intros [k []]. cbn. symmetry; apply nat_mul_zero_r. }
  intros [k []].
  f_ap.
  rapply nat_div_mul_cancel_r.
Qed.

Definition nat_mul_div_cancel_l n m
  : (n | m) -> n * (m / n) = m.
Proof.
  rewrite nat_mul_comm.
  apply nat_mul_div_cancel_r.
Qed.

(** Division by non-zero [k] is strictly monotone if [k] divides the
    larger number. *)
Definition nat_div_strictly_monotone_r {n m l} k
  : l < k -> n < m -> (k | m) -> n / k < m / k.
Proof.
  intros lk nm km.
  apply gt_iff_not_leq.
  intro mknk.
  apply (@gt_iff_not_leq m n); only 1: exact nm.
  rewrite <- (nat_mul_div_cancel_l k m km).
  napply (leq_trans (y:=k * (n / k))).
  - rapply nat_mul_l_monotone.
  - apply nat_leq_mul_div_l.
Qed.

(** [n / b < n] for [n ≥ 1] and [b ≥ 2]. Original, not from upstream. *)
Lemma nat_div_lt_self (b n : nat) (hb : 2 <= b) (hn : 0 < n) : n / b < n.
Proof.
  destruct (leq_dichotomy n (n / b)) as [l | l]; [| exact l].
  pose proof (leq_trans (nat_mul_monotone hb l) (nat_leq_mul_div_l b n)) as h.
  (* [2 n ≤ n] with [n ≥ 1]. *)
  cbn in h. rewrite nat_add_zero_r in h.
  pose proof (nat_add_l_strictly_monotone n hn) as h2. rewrite nat_add_zero_r in h2.
  contradiction (lt_irrefl _ (lt_leq_lt_trans h h2)).
Qed.

(** [n < b (n / b + 1)] for [b ≥ 1]. Original, not from upstream. *)
Lemma nat_lt_mul_div_succ (b n : nat) (hb : 0 < b) : n < b * (n / b + 1).
Proof.
  rewrite nat_dist_l, nat_mul_one_r.
  refine (transport (fun x => x < b * (n / b) + b) (nat_div_mod_spec n b)^ _).
  exact (nat_add_l_strictly_monotone _ (nat_mod_lt_r n b hb)).
Qed.

(** [0] modulo [n] is [0]. *)
Definition nat_mod_zero_l n : 0 mod n = 0.
Proof.
  induction n; trivial.
  apply nat_sub_cancel.
Qed.

(** [n] modulo [0] is [n]. *)
Definition nat_mod_zero_r n : n mod 0 = n := idpath.

Definition nat_mod_lt n k : k < n -> k mod n = k.
Proof.
  intros H.
  lhs_V napply nat_div_mod_spec'.
  rewrite nat_div_lt.
  - rewrite nat_mul_zero_r.
    apply nat_sub_zero_r.
  - exact H.
Qed.

(** [n] modulo [1] is [0]. *)
Definition nat_mod_one_r n : n mod 1 = 0.
Proof.
  by induction n.
Qed.

(** If [m] divides [n], then [n mod m = 0]. *)
Definition nat_mod_divides n m : (m | n) -> n mod m = 0.
Proof.
  intros [x p].
  destruct p.
  destruct m.
  { simpl. apply nat_mul_zero_r. }
  lhs_V napply nat_div_mod_spec'.
  rewrite nat_div_mul_cancel_r; only 2: exact _.
  apply nat_moveR_nV, nat_mul_comm.
Qed.

(** [n mod m = 0] iff [m] divides [n]. *)
Definition nat_mod_iff_divides n m : n mod m = 0 <-> (m | n) .
Proof.
  split.
  2: exact (nat_mod_divides _ _).
  intros p.
  exists (n / m).
  rewrite nat_mul_comm.
  lhs_V napply nat_add_zero_r.
  rewrite <- p.
  symmetry.
  napply nat_div_mod_spec.
Defined. (* data: a divisibility carries its quotient *)

(** Divisibility is therefore decidable. *)
Instance decidable_nat_divides n m : Decidable (n | m).
Proof.
  napply decidable_iff.
  1: apply nat_mod_iff_divides.
  exact _.
Defined. (* computes: a decision procedure *)

(** [n] modulo [n] is [0]. *)
Definition nat_mod_cancel n : n mod n = 0.
Proof.
  destruct n; trivial.
  snapply (nat_mod_unique _ _ 1); only 1: exact _.
  lhs napply nat_add_zero_r.
  napply nat_mul_one_r.
Defined. (* computes: NumberTheory/IntBezout's Example reduces nat_bezout through it *)

(** A number can be corrected so that it is divisible by subtracting the
    modulo. *)
Instance nat_divides_sub_mod n m : (n | m - m mod n).
Proof.
  rewrite nat_div_mod_spec''.
  exact _.
Defined. (* data: a divisibility carries its quotient *)

(** * 2. Examples *)

Example nat_div_dist_example : (12 + 18) / 6 = 12 / 6 + 18 / 6 := idpath.

Example decidable_nat_divides_example : (3 | 12)
  := match dec (3 | 12) with inl d => d | inr _ => (4; idpath) end.
