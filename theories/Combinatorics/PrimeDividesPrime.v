(** A prime dividing a prime is that prime, and no prime divides one.
    Both sit below [Logic/] and [NumberTheory/], which use them.

    Original, with Rocq Stdlib ZArith.Znumtheory ([prime_div_prime],
    rocq-stdlib 9.1.0) as the statement list only, over
    Combinatorics/NatPrime ([IsPrime], [Prime], [not_isprime_one]) and
    Combinatorics/NatDivides ([nat_divides_antisym]). Moved here
    2026-11-01 from [NumberTheory/PrimeDivides], so that [Logic/] can
    import it.

    Contents:
    1. Primes dividing primes and one

    Layer: Combinatorics.
    Dependencies: NatDivides, NatPrime; HoTT Basics, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Spaces.Nat.Core.
From Quince.Combinatorics Require Import NatDivides NatPrime.

(** * 1. Primes dividing primes and one *)

Lemma prime_not_divides_one (p : Prime) : ~ NatDivides p 1%nat.
Proof.
  intro d. apply not_isprime_one.
  exact (transport IsPrime (nat_divides_antisym _ _ d (nat_divides_one_l _)) _).
Qed.

Lemma prime_divides_prime (p q : Prime) (d : NatDivides p q) : nat_of_prime p = q.
Proof.
  destruct (@isprime q _ p d) as [e | e]; [| exact e].
  apply Empty_rec, not_isprime_one. exact (transport IsPrime e _).
Qed.
