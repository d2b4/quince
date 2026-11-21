(** The least common multiple commutative and associative, and prime
    natural numbers: the class [IsPrime], a proposition and
    decidable, the small primes, the type [Prime], positivity, and the
    coprimality of a prime with the numbers it does not divide.

    Re-proved from Coq-HoTT (commit fd312335), module
    Spaces.Nat.Division, lines 1044–1205; the Coq-HoTT contributors. The
    module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md); its proofs are upstream's, over the
    kernel's Spaces.Nat.Core. Combinatorics/NatDivision re-exports the
    whole module.

    Contents:
    1. The least common multiple, commutative and associative
    2. Prime Numbers
    3. Examples

    Layer: Combinatorics.

    Provenance: Coq-HoTT; module HoTT.Spaces.Nat.Division (lines 1044–1205:
    nat_lcm_comm, nat_lcm_assoc, IsPrime to nat_divides_prime_l); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 146 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import List ListTheory.
From Quince.Combinatorics Require Import NatDivides NatDivModLaws
  NatGcd NatBezoutLcm.

Local Set Universe Minimization ToSet.

Local Open Scope nat_scope.

(** * 1. The least common multiple, commutative and associative *)

(** As a corollary of uniqueness, we get that the least common multiple
    operation is commutative. *)
Definition nat_lcm_comm n m : nat_lcm n m = nat_lcm m n.
Proof.
  rapply nat_lcm_unique.
Qed.

(** [nat_lcm] is associative. *)
Definition nat_lcm_assoc n m k : nat_lcm n (nat_lcm m k) = nat_lcm (nat_lcm n m) k.
Proof.
  rapply nat_lcm_unique.
  intros q H1 H2.
  rapply nat_divides_l_lcm.
  rapply nat_divides_l_lcm.
  rapply (nat_divides_trans _ H2).
Qed.

(** * 2. Prime Numbers *)

(** A prime number is a number greater than [1] that is only divisible
    by [1] and itself. *)
Class IsPrime (n : nat) : Type0 := {
  gt_one_isprime :: 1 < n;
  isprime : forall m, (m | n) -> (m = 1) + (m = n);
}.

Definition issig_IsPrime n : _ <~> IsPrime n := ltac:(issig).

Instance ishprop_isprime `{Funext} n : IsHProp (IsPrime n).
Proof.
  napply istrunc_equiv_istrunc.
  1: apply issig_IsPrime.
  rapply istrunc_sigma.
  intros H1.
  snapply istrunc_forall.
  intros m.
  snapply istrunc_forall.
  intros d.
  rapply ishprop_sum.
  intros p q.
  napply (snd neq_iff_lt_or_gt _ (p^ @ q)).
  by left.
Qed.

(** [0] is not a prime number. *)
Definition not_isprime_zero : ~ IsPrime 0.
Proof.
  intros H.
  rapply not_lt_zero_r.
Qed.

(** [1] is not a prime number. *)
Definition not_isprime_one : ~ IsPrime 1.
Proof.
  intros H.
  rapply (lt_irrefl 1).
Qed.

(** Being prime is a decidable property. We give an inefficient
    procedure for determining primality. More efficient procedures can
    be given, but for proofs this suffices. *)
Instance decidable_isprime@{} n : Decidable (IsPrime n).
Proof.
  (** First we begin by discarding the [n = 0] case as we can easily
      prove that [0] is not prime. *)
  destruct n.
  1: right; exact not_isprime_zero.
  (** Next, we rewrite [IsPrime n.+1] as the equivalent sigma type. *)
  napply decidable_equiv'.
  1: napply issig_IsPrime.
  (** The condition in the first component in [IsPrime] is clearly
      decidable, so we can proceed to the second component. *)
  napply decidable_equiv'.
  1: exact (equiv_sigma_prod0 _ _)^-1%equiv.
  snapply decidable_prod.
  1: exact _.
  (** In order to show that this [forall] is decidable, we will
      exhibit it as a [for_all] statement over a given list. The
      predicate will be the conclusion we wish to reach here, and the
      list will consist of all numbers with a condition equivalent to
      the divisibility condition. *)
  pose (P := fun m => ((m = 1) + (m = n.+1))%type : Type0).
  pose (l := list_filter (seq n.+2) (fun x => (x | n.+1)) _).
  rapply (decidable_iff (A := for_all P l)).
  split.
  - intros Pl x d.
    apply inlist_for_all with l x in Pl.
    1: exact Pl.
    apply inlist_filter.
    split; only 2: assumption.
    apply inlist_seq.
    apply leq_divides in d.
    1,2: exact _.
  - intros H.
    apply for_all_inlist.
    intros x H'.
    apply inlist_filter in H'.
    destruct H' as [p H'].
    apply inlist_seq in p.
    rapply H.
Defined. (* computes: a decision procedure *)

(** We can show that the first 8 primes are prime as expected. *)
Instance isprime_2 : IsPrime 2 := ltac:(decide).
Instance isprime_3 : IsPrime 3 := ltac:(decide).
Instance isprime_5 : IsPrime 5 := ltac:(decide).
Instance isprime_7 : IsPrime 7 := ltac:(decide).
Instance isprime_11 : IsPrime 11 := ltac:(decide).
Instance isprime_13 : IsPrime 13 := ltac:(decide).
Instance isprime_17 : IsPrime 17 := ltac:(decide).
Instance isprime_19 : IsPrime 19 := ltac:(decide).

(** Similarly, we can see that other natural numbers are not prime. *)
Definition not_isprime_0 : not (IsPrime 0) := ltac:(decide).
Definition not_isprime_1 : not (IsPrime 1) := ltac:(decide).
Definition not_isprime_4 : not (IsPrime 4) := ltac:(decide).

(** We can define the type of prime numbers as a subtype of natural
    numbers. *)
Definition Prime : Type0 := {n : nat & IsPrime n}.

Coercion nat_of_prime (p : Prime) : nat := p.1.
Instance isprime_prime (p : Prime) : IsPrime p := p.2.

Instance lt_zero_prime (p : Prime) : 0 < p
  := lt_trans _ gt_one_isprime.

(** A prime [p] is coprime to a natural number [n] iff [p] does not
    divide [n]. *)
Definition nat_coprime_iff_not_divides (p : Prime) n
  : nat_gcd p n = 1 <-> ~ (p | n).
Proof.
  split.
  - intros q [d r].
    destruct r.
    rewrite (nat_gcd_r_add_r_mul p 0) in q.
    rewrite nat_gcd_zero_r in q.
    apply (@neq_iff_lt_or_gt p 1).
    1: right; exact _.
    exact q.
  - intros nd.
    rapply nat_gcd_unique.
    intros q H1 H2.
    apply isprime in H1.
    destruct H1 as [H1|H1].
    + destruct H1; exact _.
    + destruct H1; contradiction.
Qed.

(** When a prime number divides a multiple, then the prime must divide
    one of the factors. *)
Definition nat_divides_prime_l (p : Prime) n m
  : (p | n * m) -> (p | n) + (p | m).
Proof.
  intros d.
  destruct (dec (p | n)) as [H|H].
  1: by left.
  right.
  apply nat_coprime_iff_not_divides in H.
  destruct (nat_bezout_pos_l p n _) as [x [y q]].
  destruct H^; clear H.
  destruct d as [d r].
  exists (x * m - y * d).
  lhs napply nat_dist_sub_r.
  rewrite <- 2 nat_mul_assoc.
  rewrite <- (nat_mul_comm p).
  destruct r^; clear r.
  rewrite 2 nat_mul_assoc.
  lhs_V napply nat_dist_sub_r.
  rhs_V napply nat_mul_one_l.
  apply (ap (fun x => nat_mul x m)).
  apply nat_moveR_nV.
  exact q.
Defined. (* data: a divisibility carries its quotient *)

(** * 3. Examples *)

Example isprime_twenty_three : IsPrime 23 := ltac:(decide).

Example prime_seven : Prime := (7; isprime_7).
