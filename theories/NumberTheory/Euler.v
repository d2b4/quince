(** Euler's theorem and Fermat's little theorem. The units of the
    integers modulo a positive [n] form a finite abelian group
    (RingUnits.v) with [totient n] elements, so by
    FiniteAbelianPower.v every unit raised to [totient n] is one:
    [x ^ φ(n) ≡ 1 (mod n)] for [x] coprime to [n]. For a prime [p], [φ(p) = p - 1], which gives
    [x ^ (p - 1) ≡ 1] when [p] does not divide [x], and [x ^ p ≡ x]
    for every [x].

    Original (Euler 1763; Fermat 1640), with Mathlib
    [ZMod.pow_totient], [ZMod.pow_card_sub_one_eq_one] and
    [Int.ModEq.pow_card_sub_one_eq_one] as the statement list only.

    Contents:
    1. Powers of classes
    2. Euler's theorem
    3. Fermat's little theorem

    Layer: NumberTheory.
    Dependencies: IntDivides, IntBezout, PrimeDivides, IntMod,
    IntModUnits, IntModFinite, Totient; Algebra QuotientGroup,
    IdealGenerated, QuotientRing, Divisibility, CRingTactic,
    FiniteAbelianPower, RingUnits, RingHom; Numbers Int; Hierarchy
    Operations, Notations, Monoid, Ring, Power; Combinatorics
    FiniteTypes; HoTT Basics, Types, Spaces.Nat, Spaces.Int.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Int.
From Quince.Combinatorics Require Import FiniteTypes NatDivision.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Power.
From Quince.Numbers Require Import Int.
From Quince.Algebra Require Import QuotientGroup IdealGenerated QuotientRing Divisibility
  CRingTactic FiniteAbelianPower RingUnits RingHom.
From Quince.NumberTheory Require Import IntDivides IntBezout PrimeDivides IntMod IntModUnits
  IntModFinite Totient.

Local Open Scope hierarchy_scope.

(** * 1. Powers of classes *)

Lemma zmod_class_npow (n x : Int) (k : nat) : zmod_class n (npow x k) = npow (zmod_class n x) k.
Proof. exact (ringhom_npow (zmod_class n) x k). Qed.

(** * 2. Euler's theorem *)

Theorem euler_zmod (n : nat) (hn : (0 < n)%nat) (x : Int) (c : int_coprime x (int_of_nat n))
  : npow (zmod_class (int_of_nat n) x) (totient n) = 1.
Proof.
  pose (a := (zmod_class (int_of_nat n) x; snd (zmod_unit_iff_coprime _ x) c) : zmod_units n).
  refine ((ring_units_npow_pr1 a _)^ @ _).
  refine (ap (fun k => (@npow _ units_mult units_one a k).1) (fcard_zmod_units n hn)^ @ _).
  exact (ap pr1 (@abgroup_pow_card _ _ _ _ isabgroup_ring_units (finite_zmod_units n hn) a)).
Qed.

Theorem euler (n : nat) (hn : (0 < n)%nat) (x : Int) (c : int_coprime x (int_of_nat n))
  : multiples_of (int_of_nat n) (npow x (totient n) - 1).
Proof. exact (fst (zmod_path_iff _ _ 1) (zmod_class_npow _ x _ @ euler_zmod n hn x c)). Qed.

Example euler_mod_12 : zmod_eqb 12%int (npow (zmod_class 12%int 5%int) (totient 12)) 1 = true
  := idpath.

(** * 3. Fermat's little theorem *)

Theorem fermat (p : Prime) (x : Int) (nd : ~ multiples_of (int_of_nat p) x)
  : multiples_of (int_of_nat p) (npow x (nat_pred p) - 1).
Proof.
  refine (transport (fun k => multiples_of _ (npow x k - 1)) (totient_prime p) _).
  exact (euler p (lt_zero_prime p) x (int_coprime_comm _ _ (snd (int_coprime_prime p x) nd))).
Qed.

Theorem fermat_little (p : Prime) (x : Int) : multiples_of (int_of_nat p) (npow x p - x).
Proof.
  refine (transport (fun k => multiples_of _ (npow x k - x)) (nat_succ_pred p (lt_zero_prime p)) _).
  change (multiples_of (int_of_nat p) (x * npow x (nat_pred p) - x)).
  destruct (dec (multiples_of (int_of_nat p) x)) as [d | nd].
  - exact (multiples_of_minus _ _ _ (multiples_of_mult_r _ _ _ d) d).
  - refine (transport (multiples_of _) _ (multiples_of_mult_l _ _ x (fermat p x nd))).
    cring_paths.
Qed.

Example fermat_mod_7 : zmod_eqb 7%int (npow (zmod_class 7%int 3%int) 6) 1 = true := idpath.
