(** Primes and divisibility. A prime dividing a prime is that prime,
    and no prime divides one. Euclid's lemma, which the kernel proves
    for a product of two naturals, extends to a product of a list: a
    prime dividing it divides a member. On the integers, a prime
    dividing [x y] divides [x] or [y], and a prime is coprime to exactly
    the integers it does not divide.

    Original, with Rocq Stdlib ZArith.Znumtheory ([prime_mult],
    [prime_rel_prime], [rel_prime_prime], [prime_div_prime],
    rocq-stdlib 9.1.0) as the statement list only, over the kernel's
    Spaces.Nat.Division ([IsPrime], [Prime], [nat_divides_prime_l],
    [nat_coprime_iff_not_divides]), imported and not re-proved.

    Contents:
    1. Primes dividing primes and one
    2. Euclid's lemma for list products
    3. Euclid's lemma and coprimality on the integers

    Layer: NumberTheory.
    Dependencies: IntDivides, IntGcd, IntBezout; Algebra
    IdealGenerated; Combinatorics ListSum; Numbers Nat, Int, IntAbs; Hierarchy
    Operations, Notations; HoTT Basics, Types, Truncations, Spaces.Nat,
    Spaces.Int, Spaces.List.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core Spaces.Nat.Division
  Spaces.Int Spaces.List.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Combinatorics Require Import ListSum.
From Quince.Numbers Require Import Nat Int.
From Quince.Algebra Require Import IdealGenerated.
From Quince.Numbers Require Import IntAbs.
From Quince.NumberTheory Require Import IntDivides IntGcd IntBezout.

Local Open Scope list_scope.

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

(** * 2. Euclid's lemma for list products *)

Definition prime_divides_list_prod (p : Prime) (l : list nat)
  (d : NatDivides p (list_prod l)) : {x : nat & InList x l * NatDivides p x}.
Proof.
  induction l as [| x l IH].
  - exact (Empty_rec (prime_not_divides_one p d)).
  - destruct (nat_divides_prime_l p x (list_prod l) d) as [dx | dl].
    + exact (x; (inl idpath, dx)).
    + destruct (IH dl) as [y [i dy]]. exact (y; (inr i, dy)).
Defined. (* data: its value is computed with *)

Example prime_divides_list_prod_example
  : (prime_divides_list_prod (3%nat; isprime_3) (4 :: 9 :: 5 :: nil)%nat (60%nat; idpath)).1
    = 9%nat := idpath.

(** * 3. Euclid's lemma and coprimality on the integers *)

Local Open Scope hierarchy_scope.

Theorem int_prime_divides_mult (p : Prime) (x y : Int)
  (d : multiples_of (int_of_nat p) (x * y))
  : multiples_of (int_of_nat p) x + multiples_of (int_of_nat p) y.
Proof.
  pose (d' := transport (NatDivides p) (int_abs_mul x y) (fst (multiples_of_nat_iff _ _) d)).
  destruct (nat_divides_prime_l p _ _ d') as [dx | dy].
  - exact (inl (snd (multiples_of_nat_iff _ _) dx)).
  - exact (inr (snd (multiples_of_nat_iff _ _) dy)).
Qed.

Lemma int_coprime_prime (p : Prime) (x : Int)
  : int_coprime (int_of_nat p) x <-> ~ multiples_of (int_of_nat p) x.
Proof.
  pose (e := nat_coprime_iff_not_divides p (int_abs x)).
  unfold int_coprime, int_gcd. rewrite int_abs_of_nat. split.
  - intros c d. exact (fst e ((int_abs_of_nat _)^ @ ap int_abs c) (fst (multiples_of_nat_iff _ _) d)).
  - intro nd. refine (ap int_of_nat (snd e _)).
    exact (fun d => nd (snd (multiples_of_nat_iff _ _) d)).
Qed.
