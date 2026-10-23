(** There are infinitely many primes: above every natural [n] there is
    a prime, namely a prime divisor of [n! + 1]. A prime [p ≤ n] divides
    [n!], so it would divide [1]. The prime is computed: the kernel finds
    prime divisors by a decidable search.

    Original (Euclid, Elements IX.20, in the factorial form), with Rocq
    Stdlib ZArith.Znumtheory ([prime]) for the vocabulary only, over the
    kernel's Spaces.Nat.Division ([exists_prime_divisor]), imported and
    not re-proved, and Combinatorics/Factorial
    ([nat_divides_factorial_factor]).

    Contents:
    1. A prime above every natural
    2. No bound on the primes

    Layer: NumberTheory.
    Dependencies: PrimeDivides; Combinatorics Factorial; HoTT Basics, Types, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Nat.Division.
From Quince.Combinatorics Require Import Factorial.
From Quince.NumberTheory Require Import PrimeDivides.

Local Open Scope nat_scope.

(** * 1. A prime above every natural *)

Lemma one_lt_factorial_add_one (n : nat) : 1 < factorial n + 1.
Proof.
  rewrite nat_add_comm. change (1 < (factorial n).+1). exact _.
Qed.

Definition prime_gt (n : nat) : {p : Prime & n < p}.
Proof.
  destruct (exists_prime_divisor (factorial n + 1) (one_lt_factorial_add_one n)) as [p d].
  exists p. destruct (dec (n < p)) as [l | nl]; [exact l |].
  apply Empty_rec, (prime_not_divides_one p).
  refine (nat_divides_add_r _ (factorial n) 1 _ d).
  exact (nat_divides_factorial_factor p n _ (fst leq_iff_not_gt nl)).
Defined. (* data: its value is computed with *)

Example prime_gt_3 : nat_of_prime (prime_gt 3).1 = 7 := idpath.

(** * 2. No bound on the primes *)

Definition primes_unbounded (n : nat) : ~ (forall p : Prime, p <= n)
  := fun h => lt_irrefl _ (lt_lt_leq_trans (prime_gt n).2 (h (prime_gt n).1)).
