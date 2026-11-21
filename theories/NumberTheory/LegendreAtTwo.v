(** The Legendre symbol at [p = 2], and the forms of Euler's criterion
    and multiplicativity that hold for every prime. Modulo [2] every
    class is [0] or [1], so each is its own square; [(a/2)] is [0] or
    [1] as [a] is even or odd, and [(a/2) ≡ a = a^(2/2)]. With
    [LegendreEuler], which covers odd primes, this gives for every prime
    [p]: Euler's criterion on [ℤ/p] (a non-zero [x] is a square exactly
    when [x^(p/2) = 1]), [(a/p) ≡ a^(p/2)], and [(ab/p) = (a/p)(b/p)].

    Original. The statements are Mathlib's [ZMod.euler_criterion],
    [legendreSym.eq_pow] and [legendreSym.mul]
    (NumberTheory.LegendreSymbol.Basic, read at [56a00585]), which hold
    for every prime; [LegendreEuler] proves the last two for odd [p];
    nothing is copied.

    Contents:
    1. Classes modulo 2
    2. Every prime

    Layer: NumberTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core Spaces.Int.
From Quince.Combinatorics Require Import FiniteTypes NatDivision.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Power.
From Quince.Numbers Require Import Int.
From Quince.Algebra Require Import EulerCriterion.
From Quince.NumberTheory Require Import IntMod IntModField IntModFinite Legendre LegendreEuler.

Local Open Scope hierarchy_scope.

(** * 1. Classes modulo 2 *)

(** For any prime, [(0/p) = 0] and [(1/p) = 1]. *)
Lemma legendre_zmod_zero (p : Prime) : legendre_zmod p 0 = 0.
Proof. exact (snd (legendre_zero_iff p 0) (tr (0; ring_mult_0_l _))). Qed.

Lemma legendre_zmod_one (p : Prime) : legendre_zmod p 1 = 1.
Proof.
  refine (snd (legendre_one_iff p 1 _) (tr (1; monoid_unit_l 1))).
  intro m. exact (zmod_nontrivial p (snd (zmod_zero_iff _ 1) m)).
Qed.

Section AtTwo.
  Context (p : Prime) (e2 : nat_of_prime p = 2%nat).

  Local Notation P := (int_of_nat (nat_of_prime p)).

  (** A class modulo [2] is [0] or [1]: its residue is below [2]. *)
  Lemma zmod_two_cases (y : zmod P) : (y = 0) + (y = 1).
  Proof.
    refine (transport (fun w => (w = 0) + (w = 1)) (zmod_of_residue p (lt_zero_prime p) y) _).
    destruct (zmod_residue p (lt_zero_prime p) y) as [k l]. unfold zmod_of_finnat; cbn.
    rewrite e2 in l. destruct k as [| [| k]].
    - exact (inl idpath).
    - exact (inr idpath).
    - elim (not_lt_zero_r _ (leq_pred' (leq_pred' l))).
  Qed.

  (** Every class modulo [2] is its own square. *)
  Lemma zmod_two_square (y : zmod P) : y * y = y.
  Proof.
    destruct (zmod_two_cases y) as [z | u].
    - rewrite z. exact (ring_mult_0_l 0).
    - rewrite u. exact (monoid_unit_l 1).
  Qed.

  Lemma half_prime_two : (nat_of_prime p / 2 = 1)%nat.
  Proof. rewrite e2. reflexivity. Qed.

  (** [(a/2) ≡ a^(2/2)] modulo [2]. *)
  Lemma legendre_euler_two (a : Int)
    : zmod_class P (legendre p a) = npow (zmod_class P a) (nat_of_prime p / 2).
  Proof.
    rewrite half_prime_two, npow_one_r. unfold legendre.
    destruct (zmod_two_cases (zmod_class P a)) as [z | u]; rewrite ?z, ?u.
    - rewrite legendre_zmod_zero. reflexivity.
    - rewrite legendre_zmod_one. reflexivity.
  Qed.

  (** [(ab/2) = (a/2)(b/2)]. *)
  Lemma legendre_mult_two (a b : Int) : legendre p (a * b) = legendre p a * legendre p b.
  Proof.
    unfold legendre. rewrite <- zmod_class_mult.
    destruct (zmod_two_cases (zmod_class P a)) as [z | u]; rewrite ?z, ?u.
    - rewrite ring_mult_0_l, legendre_zmod_zero. exact (ring_mult_0_l _)^.
    - rewrite monoid_unit_l, legendre_zmod_one. exact (monoid_unit_l _)^.
  Qed.

End AtTwo.

(** [(3/2) = 1] and [(4/2) = 0]. *)
Example legendre_mod_2
  : (legendre ((2%nat; isprime_2) : Prime) 3%int, legendre ((2%nat; isprime_2) : Prime) 4%int)
    = (1%int, 0%int) := idpath.

(** * 2. Every prime *)

Section EveryPrime.
  Context `{Funext} (p : Prime).

  Local Notation P := (int_of_nat (nat_of_prime p)).

  Local Instance finite_zmod_prime : Finite (zmod P) := finite_zmod p (lt_zero_prime p).

  (** Euler's criterion on [ℤ/p]: a non-zero [x] is a square exactly
      when [x^(p/2) = 1]. *)
  Theorem zmod_euler_criterion (x : zmod P) (nx : x <> 0)
    : merely {y : zmod P & y * y = x} <-> npow x (nat_of_prime p / 2) = 1.
  Proof.
    destruct (dec (nat_of_prime p = 2%nat)) as [e | ne].
    - destruct (zmod_two_cases p e x) as [z | u]. 1: elim (nx z).
      rewrite u, (half_prime_two p e), npow_one_r. split; intros _.
      + reflexivity.
      + exact (tr (1; monoid_unit_l 1)).
    - exact (euler_criterion (K := zmod P) (nat_of_prime p / 2) (fcard_zmod_units_two_half p ne)
               x nx).
  Qed.

  (** [(a/p) ≡ a^(p/2)] modulo [p]. *)
  Theorem legendre_euler_prime (a : Int)
    : zmod_class P (legendre p a) = npow (zmod_class P a) (nat_of_prime p / 2).
  Proof.
    destruct (dec (nat_of_prime p = 2%nat)) as [e | ne].
    - exact (legendre_euler_two p e a).
    - exact (legendre_euler p ne a).
  Qed.

  (** [(ab/p) = (a/p)(b/p)]. *)
  Theorem legendre_mult_prime (a b : Int) : legendre p (a * b) = legendre p a * legendre p b.
  Proof.
    destruct (dec (nat_of_prime p = 2%nat)) as [e | ne].
    - exact (legendre_mult_two p e a b).
    - exact (legendre_mult p ne a b).
  Qed.

End EveryPrime.
