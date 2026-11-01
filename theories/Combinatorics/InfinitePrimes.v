(** There are infinitely many primes: above every natural [n] there is
    a prime, namely a prime divisor of [n! + 1]. A prime [p ≤ n] divides
    [n!], so it would divide [1]. The prime is computed: the kernel finds
    prime divisors by a decidable search. Starting from [0] and taking
    the prime above the last one gives an increasing sequence of primes
    ([prime_seq]), so an injective one.

    Original (Euclid, Elements IX.20, in the factorial form), with Rocq
    Stdlib ZArith.Znumtheory ([prime]) for the vocabulary only, over
    Combinatorics/NatDivision ([exists_prime_divisor]),
    Combinatorics/PrimeDividesPrime ([prime_not_divides_one]) and
    Combinatorics/Factorial
    ([nat_divides_factorial_factor]). It sat in [NumberTheory/] until
    2026-10-31 and moved here so that [Logic/] can import it.

    Contents:
    1. A prime above every natural
    2. No bound on the primes
    3. An increasing sequence of primes

    Layer: Combinatorics.
    Dependencies: NatDivision, NatDivides, PrimeDividesPrime, Factorial; HoTT Basics, Types, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Combinatorics Require Import NatDivision NatDivides PrimeDividesPrime.
From Quince.Combinatorics Require Import Factorial.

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

(** * 3. An increasing sequence of primes *)

(** The prime above [0], then the prime above each term. *)
Fixpoint prime_seq (k : nat) : Prime
  := match k with
     | 0 => (prime_gt 0).1
     | S k => (prime_gt (prime_seq k)).1
     end.

Example prime_seq_012
  : (nat_of_prime (prime_seq 0), nat_of_prime (prime_seq 1), nat_of_prime (prime_seq 2))
    = (2, 3, 7) := idpath.

Lemma prime_seq_lt_succ (k : nat) : prime_seq k < prime_seq (S k).
Proof.
  exact (prime_gt (prime_seq k)).2.
Qed.

Lemma prime_seq_lt (k k' : nat) (l : k < k') : prime_seq k < prime_seq k'.
Proof.
  induction l as [| k' l IH].
  - exact (prime_seq_lt_succ k).
  - exact (lt_trans IH (prime_seq_lt_succ k')).
Qed.

(** Distinct indices give distinct primes. *)
Lemma prime_seq_inj (k k' : nat) (e : nat_of_prime (prime_seq k) = prime_seq k') : k = k'.
Proof.
  destruct (nat_trichotomy k k') as [[l | e'] | l]; [| exact e' |].
  - elim (lt_irrefl _ (transport (fun m => m < prime_seq k') e (prime_seq_lt k k' l))).
  - elim (lt_irrefl _ (transport (fun m => prime_seq k' < m) e (prime_seq_lt k' k l))).
Qed.
