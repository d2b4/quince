(** The fundamental theorem of arithmetic. Every positive natural is the
    product of a list of primes, which the kernel proves and this file
    restates over [list_prod]; and two lists of primes with the same
    product are permutations of each other, by Euclid's lemma for list
    products and cancellation of the head.

    Original, with Rocq Stdlib's statement of the theorem in
    ZArith.Znumtheory ([prime]) and Lists.Permutation for the
    vocabulary only, over Combinatorics/NatDivision
    ([prime_factorization], whose comment leaves uniqueness open).

    Contents:
    1. Existence over [list_prod]
    2. Uniqueness up to permutation

    Layer: NumberTheory.
    Dependencies: PrimeDivides; Combinatorics ListSum, Permutation,
    PermutationCons, PrimeDividesPrime; Numbers Nat; Hierarchy Operations, Notations,
    Monoid, List; HoTT Basics, Types, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Combinatorics Require Import NatDivision PrimeDividesPrime.
From Quince.Hierarchy Require Import List ListTheory Operations Notations
  Monoid.
From Quince.Combinatorics Require Import ListSum Permutation PermutationCons.
From Quince.Numbers Require Import Nat.
From Quince.NumberTheory Require Import PrimeDivides.

Local Open Scope list_scope.

(** * 1. Existence over [list_prod] *)

Lemma fold_prime_list_prod (l : list Prime)
  : fold_right (fun (p : Prime) n => nat_mul p n) 1%nat l = list_prod (list_map nat_of_prime l).
Proof. induction l as [| p l IH]; [reflexivity | exact (ap (nat_mul p) IH)]. Qed.

Lemma for_all_prime_list (l : list Prime) : for_all IsPrime (list_map nat_of_prime l).
Proof. induction l as [| p l IH]; [exact tt | exact (isprime_prime p, IH)]. Qed.

Definition prime_factorization_list (n : nat) (h : (0 < n)%nat)
  : {l : list nat & for_all IsPrime l * (n = list_prod l)}.
Proof.
  destruct (prime_factorization n h) as [l e].
  exact (list_map nat_of_prime l; (for_all_prime_list l, e @ fold_prime_list_prod l)).
Defined. (* data: its value is computed with *)

Example prime_factorization_12
  : (prime_factorization_list 12 _).1 = (2 :: 2 :: 3 :: nil)%nat := idpath.

(** * 2. Uniqueness up to permutation *)

Lemma prime_list_prod_one (l : list nat) (h : for_all IsPrime l) (e : list_prod l = 1%nat)
  : l = nil.
Proof.
  destruct l as [| q l]; [reflexivity |].
  apply Empty_rec, (prime_not_divides_one (q; fst h)).
  exact (list_prod l; nat_mul_comm _ _ @ e).
Qed.

Theorem prime_factorization_unique (l1 l2 : list nat)
  (h1 : for_all IsPrime l1) (h2 : for_all IsPrime l2) (e : list_prod l1 = list_prod l2)
  : Permutation l1 l2.
Proof.
  revert l2 h2 e. induction l1 as [| p l1 IH]; intros l2 h2 e.
  - rewrite (prime_list_prod_one l2 h2 e^). exact perm_nil.
  - destruct h1 as [hp h1].
    destruct (prime_divides_list_prod (p; hp) l2 (list_prod l1; nat_mul_comm _ _ @ e))
      as [q [i d]].
    assert (epq : p = q) by exact (prime_divides_prime (p; hp) (q; inlist_for_all l2 h2 q i) d).
    destruct epq.
    pose (s := perm_select p l2 i).
    refine (perm_trans (perm_skip p (IH h1 _ (snd (perm_for_all IsPrime s h2)) _)) (perm_sym s)).
    exact (isinj_nat_mul_l p (lt_zero_prime (p; hp)) _ _ (e @ perm_list_prod s)).
Qed.

Example prime_factorization_unique_12
  : Permutation (2 :: 3 :: 2 :: nil)%nat (prime_factorization_list 12 _).1
  := prime_factorization_unique (2 :: 3 :: 2 :: nil)%nat _ (isprime_2, (isprime_3, (isprime_2, tt)))
       (fst (prime_factorization_list 12 _).2) (snd (prime_factorization_list 12 _).2).
