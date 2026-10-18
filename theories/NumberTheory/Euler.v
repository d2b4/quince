(** Euler's theorem and Fermat's little theorem. The units of the
    integers modulo a positive [n] form a finite abelian group with
    [totient n] elements, so by FiniteAbelianPower.v every unit raised
    to [totient n] is one: [x ^ φ(n) ≡ 1 (mod n)] for [x] coprime to
    [n]. For a prime [p], [φ(p) = p - 1], which gives
    [x ^ (p - 1) ≡ 1] when [p] does not divide [x], and [x ^ p ≡ x]
    for every [x].

    Original (Euler 1763; Fermat 1640), with Mathlib
    [ZMod.pow_totient], [ZMod.pow_card_sub_one_eq_one] and
    [Int.ModEq.pow_card_sub_one_eq_one] as the statement list only.

    Contents:
    1. The group of units
    2. Euler's theorem
    3. Fermat's little theorem

    Layer: NumberTheory.
    Dependencies: IntDivides, IntBezout, PrimeDivides, IntMod, IntModUnits,
    IntModFinite, Totient; Algebra QuotientGroup, IdealGenerated,
    QuotientRing, Divisibility, CRingTactic, FiniteAbelianPower;
    Numbers Int; Hierarchy Operations, Notations, Monoid, Ring, Power;
    HoTT Basics, Types, Spaces.Nat, Spaces.Int, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Nat.Division Spaces.Int
  Spaces.Finite.Finite.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Power.
From Quince.Numbers Require Import Int.
From Quince.Algebra Require Import QuotientGroup IdealGenerated QuotientRing Divisibility
  CRingTactic FiniteAbelianPower.
From Quince.NumberTheory Require Import IntDivides IntBezout PrimeDivides IntMod IntModUnits
  IntModFinite Totient.

Local Open Scope hierarchy_scope.

(** * 1. The group of units *)

Section UnitGroup.

  Context (n : nat).

  Local Notation N := (int_of_nat n).
  Local Notation U := (zmod_units n).

  Definition unit_mult (a b : U) : U.
  Proof.
    refine (a.1 * b.1; (a.2.1 * b.2.1; _)).
    refine (_ @ ap011 mult a.2.2 b.2.2 @ monoid_unit_l (op := mult) one). cring_paths.
  Defined.

  Definition unit_one : U := (1; (1; monoid_unit_l (op := mult) one)).

  Definition unit_inv (a : U) : U := (a.2.1; (a.1; cring_mult_comm _ _ @ a.2.2)).

  Definition path_unit (a b : U) (p : a.1 = b.1) : a = b := path_sigma_hprop a b p.

  Global Instance isabgroup_units : IsAbGroup unit_mult unit_one unit_inv.
  Proof.
    repeat constructor.
    - exact _.
    - intros a b c. apply path_unit. exact (sg_assoc (op := mult) _ _ _).
    - intro a. apply path_unit. exact (monoid_unit_l (op := mult) _).
    - intro a. apply path_unit. exact (monoid_unit_r (op := mult) _).
    - intro a. apply path_unit. exact a.2.2.
    - intro a. apply path_unit. exact (cring_mult_comm _ _ @ a.2.2).
    - intros a b. apply path_unit. exact (cring_mult_comm _ _).
  Defined.

  Lemma units_npow_pr1 (a : U) (k : nat) : (@npow U unit_mult unit_one a k).1 = npow a.1 k.
  Proof. induction k as [| k IH]; [reflexivity | exact (ap (mult a.1) IH)]. Qed.

End UnitGroup.

Lemma zmod_class_npow (n x : Int) (k : nat) : zmod_class n (npow x k) = npow (zmod_class n x) k.
Proof. induction k as [| k IH]; [reflexivity | exact (ap (mult (zmod_class n x)) IH)]. Qed.

(** * 2. Euler's theorem *)

Theorem euler_zmod (n : nat) (hn : (0 < n)%nat) (x : Int) (c : int_coprime x (int_of_nat n))
  : npow (zmod_class (int_of_nat n) x) (totient n) = 1.
Proof.
  pose (a := (zmod_class (int_of_nat n) x; snd (zmod_unit_iff_coprime _ x) c) : zmod_units n).
  refine ((units_npow_pr1 n a _)^ @ _).
  refine (ap (fun k => (@npow _ (unit_mult n) (unit_one n) a k).1) (fcard_zmod_units n hn)^ @ _).
  exact (ap pr1 (@abgroup_pow_card _ _ _ _ (isabgroup_units n) (finite_zmod_units n hn) a)).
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
