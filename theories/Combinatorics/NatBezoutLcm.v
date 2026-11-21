(** Bezout's identity for natural numbers ([NatBezout]: the gcd as a
    difference of multiples) and the least common multiple [nat_lcm],
    its values at [0] and [1], its divisibility characterisation
    and uniqueness.

    Re-proved from Coq-HoTT (commit fd312335), module
    Spaces.Nat.Division, lines 857–1043; the Coq-HoTT contributors. The
    module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md); its proofs are upstream's, over the
    kernel's Spaces.Nat.Core. Combinatorics/NatDivision re-exports the
    whole module.

    Contents:
    1. Bezout's Identity
    2. Least common multiple
    3. Examples

    Layer: Combinatorics.

    Provenance: Coq-HoTT; module HoTT.Spaces.Nat.Division (lines 857–1043:
    NatBezout to nat_lcm_unique); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 166 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Spaces.Nat.Core.
From Quince.Combinatorics Require Import NatDivides NatDivMod NatDivModLaws
  NatDivModCancel NatGcd.

Local Set Universe Minimization ToSet.

Local Open Scope nat_scope.

(** * 1. Bezout's Identity *)

(** Bezout's identity states that for any two numbers [n] and [m], their
    greatest common divisor can be written as a linear combination of
    [n] and [m]. This is easy to state for the integers, however since
    we are working with the natural numbers, we need to be more careful.
    This is why we write the linear combination as [a * n = d + b * m]
    rather than the usual [a * n + b * m = d]. *)

(** We define a predicate for triples of integers satisfying Bezout's
    identity. *)
Definition NatBezout n m d : Type0
  := exists a b, a * n = d + b * m.
Existing Class NatBezout.

Instance nat_bezout_refl_l n k : NatBezout n k n.
Proof.
  by exists 1, 0.
Defined. (* data: Bezout coefficients *)

(** If [a * n = 1 + b * m], then the gcd of [n] and [m] is [1]. *)
Definition nat_bezout_coprime n m : NatBezout n m 1 -> nat_gcd n m = 1.
Proof.
  intros [a [b p]].
  rapply nat_gcd_unique.
  intros q H1 H2.
  rapply (nat_divides_add_l _ _ (b * m)).
  destruct p; exact _.
Qed.

Definition nat_bezout_comm n m d
  : 0 < m -> NatBezout n m d -> NatBezout m n d.
Proof.
  intros H [a [b p]].
  destruct (@equiv_leq_lt_or_eq 0 a _) as [|q].
  - exists (n * a.+1 * b.+1 - b), (m * a.+1 * b.+1 - a).
    rewrite 2 nat_dist_sub_r.
    apply nat_moveR_nV.
    rewrite <- nat_add_comm, nat_add_assoc, <- (nat_add_comm d).
    rewrite <- nat_sub_l_add_r.
    2: { apply nat_mul_r_monotone.
      rewrite 2 nat_mul_succ_r.
      napply (leq_trans _ (leq_add_l _ _)).
      exact (leq_trans _ (leq_add_r _ _)). }
    apply nat_moveL_nV.
    rewrite nat_add_comm.
    snapply (ap011 nat_add p).
    lhs napply nat_mul_comm.
    rhs_V napply nat_mul_assoc.
    rhs_V napply nat_mul_assoc.
    snapply ap.
    lhs_V napply nat_mul_assoc.
    rhs napply nat_mul_assoc.
    apply nat_mul_comm.
  - destruct q.
    exists 0, 0.
    rewrite 2 nat_mul_zero_l, nat_add_zero_r in *.
    symmetry in p; symmetry.
    apply equiv_nat_add_zero in p.
    by destruct p.
Defined. (* data: Bezout coefficients *)
Hint Immediate nat_bezout_comm : typeclass_instances.

Instance nat_bezout_pos_l n m : 0 < n -> NatBezout n m (nat_gcd n m).
Proof.
  pose (k := n + m); assert (p : n + m = k) by reflexivity; clearbody k.
  revert k n m p; snapply nat_ind_strong; hnf; intros k IHk n m q H.
  (** Given a sum [n + m], we can always find another pair [n' + m']
      equal to that sum such that [n' < m']. This extra hypothesis
      lets us prove the statement more directly. *)
  assert (H' : forall n' m', n + m = n' + m' -> 0 < n' -> n' < m'
    -> NatBezout n' m' (nat_gcd n' m')).
  { intros n' m' p H1 H2; destruct q.
    assert (m' < n + m) by (rewrite p; change (0 + m' < n' + m'); exact _).
    destruct (IHk m' _ n' (m' - n') (nat_add_sub_r_cancel _) _) as [a [b r]].
    exists (a + b), b.
    rewrite nat_dist_r, r, nat_dist_sub_l, <- nat_add_assoc.
    rewrite nat_add_sub_l_cancel; only 2: rapply nat_mul_l_monotone.
    snapply (ap (fun x => x + _)).
    rapply nat_gcd_r_sub. }
  destruct (nat_trichotomy n m) as [[l | p] | r].
  - by apply H'.
  - destruct p.
    rewrite nat_gcd_idem; exact _.
  - destruct (@equiv_leq_lt_or_eq 0 m _).
    + rewrite nat_gcd_comm.
      rapply nat_bezout_comm.
      rapply H'.
      apply nat_add_comm.
    + destruct p.
      rewrite nat_gcd_zero_r; exact _.
Defined. (* data: Bezout coefficients *)

(** For strictly positive numbers, we have Bezout's identity in both
    directions. *)
Definition nat_bezout_pos n m
  : 0 < n -> 0 < m
  -> NatBezout n m (nat_gcd n m) /\ NatBezout m n (nat_gcd n m).
Proof.
  intros H1 H2; split; [| apply nat_bezout_comm]; exact _.
Defined. (* data: Bezout coefficients *)

(** For arbitrary natural numbers, we have Bezout's identity in at least
    one direction. *)
Definition nat_bezout n m
  : NatBezout n m (nat_gcd n m) + NatBezout m n (nat_gcd n m).
Proof.
  destruct n; [ right | left ]; exact _.
Defined. (* data: Bezout coefficients *)

(** * 2. Least common multiple *)

(** The least common multiple [nat_lcm n m] is the smallest natural
    number divisibile by both [n] and [m]. *)
Definition nat_lcm (n m : nat) : nat := n * (m / nat_gcd n m).

(** The least common multiple of [0] and [n] is [0]. *)
Definition nat_lcm_zero_l n : nat_lcm 0 n = 0 := idpath.

(** The least common multiple of [n] and [0] is [0]. *)
Definition nat_lcm_zero_r n : nat_lcm n 0 = 0.
Proof.
  unfold nat_lcm.
  by rewrite nat_div_zero_l, nat_mul_zero_r.
Qed.

(** The least common multiple of [1] and [n] is [n]. *)
Definition nat_lcm_one_l n : nat_lcm 1 n = n.
Proof.
  unfold nat_lcm.
  by rewrite nat_gcd_one_l, nat_div_one_r, nat_mul_one_l.
Qed.

(** The least common multiple of [n] and [1] is [n]. *)
Definition nat_lcm_one_r n : nat_lcm n 1 = n.
Proof.
  unfold nat_lcm.
  by rewrite nat_gcd_one_r, nat_div_one_r, nat_mul_one_r.
Qed.

(** Idempotency. *)
Definition nat_lcm_idem n : nat_lcm n n = n.
Proof.
  unfold nat_lcm.
  by rewrite nat_gcd_idem, nat_mul_div_cancel_l.
Qed.

(** [n] divides the least common multiple of [n] and [m]. *)
Instance nat_divides_r_lcm_l n m : (n | nat_lcm n m) := _.

(** [m] divides the least common multiple of [n] and [m]. *)
Instance nat_divides_r_lcm_r n m : (m | nat_lcm n m).
Proof.
  unfold nat_lcm.
  rewrite nat_div_mul_l; only 2: exact _.
  rewrite <- nat_div_mul_r; exact _.
Defined. (* data: a divisibility carries its quotient *)

(** The least common multiple of [n] and [m] divides any multiple of [n]
    and [m]. *)
Instance nat_divides_l_lcm n m k : (n | k) -> (m | k) -> (nat_lcm n m | k).
Proof.
  intros H1 H2.
  destruct (equiv_leq_lt_or_eq (n:=0) (m:=n) _) as [lt_n | p];
    only 2: by destruct p.
  destruct (equiv_leq_lt_or_eq (n:=0) (m:=m) _) as [lt_m | q];
    only 2: (destruct q; by rewrite nat_lcm_zero_r).
  unfold nat_lcm.
  destruct (nat_bezout_pos_l n m _) as [a [b p]].
  apply nat_moveR_nV in p.
  rewrite nat_div_mul_l.
  2: exact _.
  rapply nat_divides_l_div.
  destruct p.
  rewrite nat_dist_sub_l.
  napply nat_divides_sub.
  1: rewrite nat_mul_comm.
  1,2: exact _.
Defined. (* data: a divisibility carries its quotient *)

Definition nat_divides_l_iff_divides_l_lcm n m k
  : (n | k) * (m | k) <-> (nat_lcm n m | k).
Proof.
  split.
  - intros [H1 H2]; exact _.
  - intros H; split.
    + rapply (nat_divides_trans _ H).
    + exact _.
Defined. (* data: a divisibility carries its quotient *)

(** If [k] divides all common multiples of [n] and [m], and [k] is also
    a common multiple, then it must necessarily be equal to the least
    common multiple. *)
Definition nat_lcm_unique n m k
  (H : forall q, (n | q) -> (m | q) -> (k | q))
  : (n | k) -> (m | k) -> nat_lcm n m = k.
Proof.
  intros H1 H2.
  rapply nat_divides_antisym.
Qed.

(** * 3. Examples *)

Example nat_lcm_four_six : nat_lcm 4 6 = 12 := idpath.

Example nat_bezout_four_six : NatBezout 4 6 (nat_gcd 4 6)
  := (2; (1; idpath)).
