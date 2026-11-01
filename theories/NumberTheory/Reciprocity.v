(** Quadratic reciprocity. For distinct odd primes [p] and [q],
    [(q/p)(p/q) = (−1)^((p/2)(q/2))]. By Eisenstein's lemma
    [(q/p) = (−1)^(Σ ⌊qk/p⌋)] and [(p/q) = (−1)^(Σ ⌊pj/q⌋)], and the two
    exponents add up to [(p/2)(q/2)] by the lattice-point count, as no
    [qk] with [1 ≤ k ≤ p/2] equals a [pj] with [1 ≤ j ≤ q/2]: [p] would
    divide [q] or [k].

    Original. The statement is Mathlib's
    [legendreSym.quadratic_reciprocity] and [quadratic_reciprocity']
    (NumberTheory.LegendreSymbol.QuadraticReciprocity, read at
    [56a00585]); Mathlib proves it through Gauss sums, and this proof is
    Eisenstein's, through its [ZMod.eisenstein_lemma] and
    [ZMod.sum_mul_div_add_sum_mul_div_eq_mul]
    (GaussEisensteinLemmas); nothing is copied.

    Contents:
    1. Distinct primes
    2. The law

    Layer: NumberTheory.
    Dependencies: Eisenstein, FloorSum, GaussFold, Legendre,
    LegendreEuler, IntDivides, PrimeDivides, IntMod; Algebra
    IdealGenerated, CRingTactic; Combinatorics PrimeDividesPrime;
    Numbers Nat, Int, IntAbs; Hierarchy
    Operations, Notations, Monoid, Ring, Power; HoTT Basics, Types,
    Spaces.Nat, Spaces.Int.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Int.
From Quince.Combinatorics Require Import NatDivision PrimeDividesPrime.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Power.
From Quince.Numbers Require Import Nat Int IntAbs.
From Quince.Algebra Require Import IdealGenerated CRingTactic.
From Quince.NumberTheory Require Import IntDivides PrimeDivides IntMod Legendre LegendreEuler
  GaussFold FloorSum Eisenstein.

Local Open Scope hierarchy_scope.

(** * 1. Distinct primes *)

Section Distinct.
  Context (p q : Prime) (hp : nat_of_prime p <> 2%nat)
    (hpq : nat_of_prime p <> nat_of_prime q).

  (** [p] does not divide [q]. *)
  Lemma prime_not_multiple
    : ~ multiples_of (int_of_nat (nat_of_prime p)) (int_of_nat (nat_of_prime q)).
  Proof.
    intro m. apply hpq. apply prime_divides_prime.
    exact (transport (NatDivides p) (int_abs_of_nat q)
             (fst (multiples_of_nat_iff p (int_of_nat q)) m)).
  Qed.

  (** No [qk] with [1 ≤ k ≤ p/2] is a multiple [pj]. *)
  Lemma prime_mul_ne (k j : nat) (l : (S k <= nat_of_prime p / 2)%nat)
    : (nat_of_prime q * S k <> nat_of_prime p * S j)%nat.
  Proof.
    intro e. destruct (nat_divides_prime_l p q (S k) (S j; nat_mul_comm (S j) p @ e^)) as [d | d].
    - exact (hpq (prime_divides_prime p q d)).
    - exact (lt_irrefl _ (lt_leq_lt_trans (leq_divides p (S k) _ d) (lt_half_prime p hp _ l))).
  Qed.

End Distinct.

(** * 2. The law *)

Section Law.
  Context `{Funext} (p q : Prime) (hp : nat_of_prime p <> 2%nat) (hq : nat_of_prime q <> 2%nat)
    (hpq : nat_of_prime p <> nat_of_prime q).

  (** Quadratic reciprocity: [(q/p)(p/q) = (−1)^((p/2)(q/2))]. *)
  Theorem quadratic_reciprocity
    : legendre p (int_of_nat q) * legendre q (int_of_nat p)
      = npow (- 1) (nat_of_prime p / 2 * (nat_of_prime q / 2))%nat.
  Proof.
    rewrite (eisenstein_lemma p hp q (prime_not_multiple p q hpq) (prime_succ_two_half q hq)),
      (eisenstein_lemma q hq p (prime_not_multiple q p (fun e => hpq e^))
         (prime_succ_two_half p hp)).
    refine ((npow_add _ _ _)^ @ ap (npow (- 1)) _).
    refine (lattice_count p q (prime_succ_two_half p hp) (prime_succ_two_half q hq) _).
    intros k j l _. exact (prime_mul_ne p q hp hpq k j l).
  Qed.

  (** The symbol [(p/q)] squares to [1]. *)
  Lemma legendre_square_one : legendre q (int_of_nat p) * legendre q (int_of_nat p) = 1.
  Proof.
    destruct (issign_legendre q (int_of_nat p)) as [z | [e1 | e2]].
    - elim (prime_not_multiple q p (fun e => hpq e^) (fst (legendre_zero_iff q _) z)).
    - rewrite e1. cring_paths.
    - rewrite e2. cring_paths.
  Qed.

  (** Quadratic reciprocity: [(q/p) = (−1)^((p/2)(q/2)) (p/q)]. *)
  Corollary quadratic_reciprocity'
    : legendre p (int_of_nat q)
      = npow (- 1) (nat_of_prime p / 2 * (nat_of_prime q / 2))%nat * legendre q (int_of_nat p).
  Proof.
    rewrite <- quadratic_reciprocity.
    refine ((monoid_unit_r _)^ @ ap (fun w => _ * w) legendre_square_one^ @ _). cring_paths.
  Qed.

End Law.

(** Modulo [7], [11 ≡ 2²] is a square; modulo [11], [7] is not; and
    [(7/2)(11/2) = 15] is odd. *)
Example reciprocity_7_11
  : (legendre ((7%nat; isprime_7) : Prime) 11%int, legendre ((11%nat; isprime_11) : Prime) 7%int)
    = (1%int, (- 1)%int) := idpath.
