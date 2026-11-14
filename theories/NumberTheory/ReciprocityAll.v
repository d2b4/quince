(** What [FloorSum] and [Reciprocity] leave out. Eisenstein's
    lattice-point count holds for a prime [p] and any [q] that [p] does
    not divide, of either parity: no point [(k, j)] with [1 ≤ k ≤ p/2]
    lies on the diagonal [qk = pj], since [p] would divide [q] or [k].
    Quadratic reciprocity in the form
    [(q/p) = (−1)^((p/2)(q/2)) (p/q)] holds for all odd primes, [p = q]
    included, where both sides are [0].

    Original. The statements are Mathlib's
    [ZMod.sum_mul_div_add_sum_mul_div_eq_mul]
    (NumberTheory.LegendreSymbol.GaussEisensteinLemmas) with [p ∤ q] for
    [(q : ZMod p) ≠ 0], and [legendreSym.quadratic_reciprocity']
    (NumberTheory.LegendreSymbol.QuadraticReciprocity), whose
    [legendreSym q p] is [(p/q)], here [legendre q p]; both read at
    [56a00585]. Nothing is copied.

    Contents:
    1. The lattice-point count for a prime
    2. Reciprocity for all odd primes

    Layer: NumberTheory.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Int.
From Quince.Combinatorics Require Import NatDivision.
From Quince.Hierarchy Require Import Operations Notations Power.
From Quince.Numbers Require Import Int IntAbs.
From Quince.Algebra Require Import CRingTactic.
From Quince.NumberTheory Require Import IntDivides Legendre FloorSum Reciprocity.

Local Open Scope hierarchy_scope.

(** * 1. The lattice-point count for a prime *)

(** For a prime [p ∤ q],
    [Σ_{k=1}^{p/2} ⌊qk/p⌋ + Σ_{j=1}^{q/2} ⌊pj/q⌋ = (p/2)(q/2)]. *)
Theorem lattice_count_prime (p : Prime) (q : nat) (nq : ~ (nat_of_prime p | q)%nat)
  : (floor_sum p q + floor_sum q p = (nat_of_prime p / 2) * (q / 2))%nat.
Proof.
  apply lattice_count_pos.
  - exact (lt_zero_prime p).
  - destruct q as [| q]. 2: exact _. elim (nq (0%nat; idpath)).
  - intros k j l _ e.
    destruct (nat_divides_prime_l p q (S k) (S j; nat_mul_comm (S j) p @ e^)) as [d | d].
    + exact (nq d).
    + refine (lt_irrefl _ (lt_leq_lt_trans (leq_trans (leq_divides p (S k) _ d) l) _)).
      exact (nat_div_lt_self 2 p _ (lt_zero_prime p)).
Qed.

(** With [p = 7] and the even [q = 4]: [(0 + 1 + 1) + (1 + 3) = 3 · 2]. *)
Example lattice_count_7_4
  : (floor_sum 7 4, floor_sum 4 7, floor_sum 7 4 + floor_sum 4 7)%nat = (2%nat, 4%nat, 6%nat)
  := idpath.

(** * 2. Reciprocity for all odd primes *)

(** [(q/p) = 0] when [q] is [p]. *)
Lemma legendre_prime_self (p q : Prime) (e : nat_of_prime p = nat_of_prime q)
  : legendre p (int_of_nat q) = 0.
Proof.
  apply (snd (legendre_zero_iff p _)). apply (snd (multiples_of_nat_iff p _)).
  exact (transport (NatDivides p) (int_abs_of_nat q)^ (1%nat; nat_mul_one_l _ @ e)).
Qed.

(** Quadratic reciprocity, [(q/p) = (−1)^((p/2)(q/2)) (p/q)], for any
    odd primes [p] and [q]. *)
Theorem quadratic_reciprocity_odd `{Funext} (p q : Prime) (hp : nat_of_prime p <> 2%nat)
  (hq : nat_of_prime q <> 2%nat)
  : legendre p (int_of_nat q)
    = npow (- 1) (nat_of_prime p / 2 * (nat_of_prime q / 2))%nat * legendre q (int_of_nat p).
Proof.
  destruct (dec (nat_of_prime p = nat_of_prime q)) as [e | ne].
  - rewrite (legendre_prime_self p q e), (legendre_prime_self q p e^). cring_paths.
  - exact (quadratic_reciprocity' p q hp hq ne).
Qed.

(** Modulo [7], [(7/7) = 0]. *)
Example legendre_7_7 : legendre ((7%nat; isprime_7) : Prime) 7%int = 0 := idpath.
