(** Further laws of division and remainder of natural numbers:
    cancelling a common factor, dividing a product, iterated division,
    the remainder of a product, moving a divisor across a path, and
    divisibility of quotients.

    Re-proved from Coq-HoTT (commit fd312335), module
    Spaces.Nat.Division, lines 506–677; the Coq-HoTT contributors. The
    module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md); its proofs are upstream's, over the
    kernel's Spaces.Nat.Core. Combinatorics/NatDivision re-exports the
    whole module.

    Contents:
    1. Further properties of division and modulo
    2. Examples

    Layer: Combinatorics.

    Provenance: Coq-HoTT; module HoTT.Spaces.Nat.Division (lines 506–677:
    nat_div_cancel_mul_l to nat_divides_l_mul); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 156 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Spaces.Nat.Core.
From Quince.Combinatorics Require Import NatDivides NatDivMod NatDivModLaws.

Local Set Universe Minimization ToSet.

Local Open Scope nat_scope.

(** * 1. Further properties of division and modulo *)

(** We can cancel common factors on the left in a division. *)
Definition nat_div_cancel_mul_l n m k
  : 0 < k -> (k * n) / (k * m) = n / m.
Proof.
  intro kp.
  destruct (nat_zero_or_gt_zero m) as [[] | mp].
  1: by rewrite nat_mul_zero_r.
  napply (nat_div_unique _ _ _ (k * (n mod m))).
  1: rapply nat_mul_l_strictly_monotone.
  rewrite <- nat_mul_assoc.
  rewrite <- nat_dist_l.
  apply ap.
  symmetry; apply nat_div_mod_spec.
Qed.

(** We can cancel common factors on the right in a division. *)
Definition nat_div_cancel_mul_r n m k
  : 0 < k -> (n * k) / (m * k) = n / m.
Proof.
  rewrite 2 (nat_mul_comm _ k).
  napply nat_div_cancel_mul_l.
Qed.

(** We can swap the order of division and multiplication on the left
    under certain conditions. *)
Definition nat_div_mul_l n m k : (m | n) -> k * (n / m) = (k * n) / m.
Proof.
  intros H.
  destruct (nat_zero_or_gt_zero m) as [[] | mp].
  1: snapply nat_mul_zero_r.
  rapply (nat_div_unique _ _ _ 0 _ _)^.
  lhs napply nat_add_zero_r.
  lhs napply nat_mul_assoc.
  lhs napply (ap (fun x => x * _)).
  1: napply nat_mul_comm.
  lhs_V napply nat_mul_assoc.
  snapply ap.
  lhs_V napply nat_add_zero_r.
  rhs napply (nat_div_mod_spec n m).
  snapply ap.
  symmetry.
  rapply nat_mod_divides.
Qed.

(** We can swap the order of division and multiplication on the right
    under certain conditions. *)
Definition nat_div_mul_r n m k : (m | n) -> (n / m) * k = (n * k) / m.
Proof.
  rewrite 2 (nat_mul_comm _ k).
  snapply nat_div_mul_l.
Qed.

Definition nat_div_sub_mod n m : n / m = (n - n mod m) / m.
Proof.
  destruct (nat_zero_or_gt_zero m) as [[] | mp].
  1: reflexivity.
  symmetry.
  rewrite nat_div_mod_spec''.
  rapply nat_div_mul_cancel_l.
Qed.

(** Dividing a quotient is the same as dividing by the product of the
    divisors. *)
Definition nat_div_div_l n m k : (n / m) / k = n / (m * k).
Proof.
  destruct (nat_zero_or_gt_zero k) as [[] | kp].
  1: by rewrite nat_mul_zero_r.
  destruct (nat_zero_or_gt_zero m) as [[] | mp].
  1: snapply nat_div_zero_l.
  apply nat_div_unique with (r := (n mod (m * k)) / m).
  { apply (lt_lt_leq_trans (m:=(m * k)/m)).
    - rapply nat_div_strictly_monotone_r.
      napply (nat_mod_lt_r' _ _ 0 _).
      exact (nat_mul_strictly_monotone mp kp).
    - by rewrite nat_div_mul_cancel_l. }
  transitivity ((m * (k * (n / (m * k)))) / m + (n mod (m * k)) / m).
  - f_ap.
    symmetry; rapply nat_div_mul_cancel_l.
  - rewrite nat_mul_assoc.
    lhs_V napply nat_div_dist.
    1: exact _.
    apply (ap (fun x => x / m)).
    symmetry; apply nat_div_mod_spec.
Qed.

(** Dividing a number by a quotient is the same as dividing the product
    of the number with the denominator of the quotient by the numerator
    of the quotient. *)
Definition nat_div_div_r n m k : (k | m) -> n / (m / k) = (n * k) / m.
Proof.
  intros [d r].
  destruct (nat_zero_or_gt_zero k) as [[] | kp].
  1: by rewrite nat_mul_zero_r, nat_div_zero_l.
  destruct r.
  rhs napply nat_div_cancel_mul_r.
  2: exact _.
  apply ap.
  rapply nat_div_mul_cancel_r.
Qed.

(** A variant of [nat_div_div_r] without the divisibility assumption, by
    modifying [m] to become divisible. *)
Definition nat_div_div_r' n m k : n / (m / k) = (n * k) / (m - m mod k).
Proof.
  rewrite (nat_div_sub_mod m k).
  rapply nat_div_div_r.
Qed.

(** We can cancel common factors on the left in a modulo. *)
Definition nat_mod_mul_l n m k
  : (k * n) mod (k * m) = k * (n mod m).
Proof.
  destruct (nat_zero_or_gt_zero k) as [[] | kp].
  1: reflexivity.
  destruct (nat_zero_or_gt_zero m) as [[] | mp].
  1: by rewrite nat_mul_zero_r.
  apply (nat_mod_unique _ _ (n / m)).
  1: rapply nat_mul_l_strictly_monotone.
  rewrite <- nat_mul_assoc.
  rewrite <- nat_dist_l.
  apply ap.
  symmetry; apply nat_div_mod_spec.
Qed.

(** We can cancel common factors on the right in a modulo. *)
Definition nat_mod_mul_r n m k
  : (n * k) mod (m * k) = (n mod m) * k.
Proof.
  rewrite 3 (nat_mul_comm _ k).
  napply nat_mod_mul_l.
Qed.

(** We can move a divisor from the right to become a factor on the left
    of an equation. *)
Definition nat_div_moveL_nV n m k : 0 < k -> n * k = m -> n = m / k.
Proof.
  intros H p.
  destruct p.
  symmetry; rapply nat_div_mul_cancel_r.
Qed.

Definition nat_div_moveR_nV n m k : 0 < k -> n = m * k -> n / k = m.
Proof.
  intros H p.
  destruct p^.
  rapply nat_div_mul_cancel_r.
Qed.

Definition nat_divides_l_div n m l
  : 0 < m -> (m | n) -> (n | l * m) -> (n / m | l).
Proof.
  intros H1 H2 [y q].
  exists y.
  rewrite nat_div_mul_l; only 2: exact _.
  by rapply nat_div_moveR_nV.
Defined. (* data: a divisibility carries its quotient *)

Definition nat_divides_r_div n m l
  : (n * l | m) -> (n | m / l).
Proof.
  destruct l; only 1: exact _.
  intros [k p].
  exists k.
  rapply nat_div_moveL_nV.
  by lhs_V napply nat_mul_assoc.
Defined. (* data: a divisibility carries its quotient *)

Definition nat_divides_l_mul n m l
  : (l | m) -> (n | m / l) -> (n * l | m).
Proof.
  intros H [k p].
  exists k.
  rewrite nat_mul_assoc.
  rewrite p.
  rapply nat_mul_div_cancel_r.
Defined. (* data: a divisibility carries its quotient *)

(** * 2. Examples *)

Example nat_div_div_example : 100 / 5 / 4 = 100 / (5 * 4) := idpath.

Example nat_mod_mul_example : (7 * 3) mod 3 = 0 := idpath.
