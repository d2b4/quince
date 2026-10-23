(** Wilson's theorem: for a prime [p], [(p - 1)! ≡ -1 (mod p)]. The
    list of nonzero residues (WilsonResidues.v) holds each nonzero class
    of the field [zmod p] once, so by Algebra/WilsonField its product is
    [-1]; and it is the class of [(p - 1)!].

    Original (Wilson's theorem, first proved by Lagrange in 1771; the
    pairing proof is Gauss's), with Mathlib [ZMod.wilsons_lemma] and
    [Nat.prime_iff_fac_equiv_neg_one] as the statement list only.

    Contents:
    1. Wilson's theorem in [zmod p]
    2. Wilson's theorem as a divisibility

    Layer: NumberTheory.
    Dependencies: IntDivides, IntMod, IntModField, WilsonResidues;
    Combinatorics ListSum, Factorial; Algebra QuotientGroup, IdealGenerated,
    QuotientRing, Divisibility, CRingTactic, WilsonField; Numbers Int; Hierarchy Operations,
    Notations, Monoid, Ring, Field, DecField; HoTT Basics, Types,
    Spaces.Nat, Spaces.Int, Spaces.List.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core
  Spaces.Int Spaces.List.Core.
From Quince.Combinatorics Require Import NatDivision.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Field DecField.
From Quince.Combinatorics Require Import ListSum Factorial.
From Quince.Numbers Require Import Int.
From Quince.Algebra Require Import QuotientGroup IdealGenerated QuotientRing Divisibility
  CRingTactic WilsonField.
From Quince.NumberTheory Require Import IntDivides IntMod IntModField WilsonResidues.

Local Open Scope hierarchy_scope.

Section Wilson.

  Context (p : Prime).

  Local Notation P := (int_of_nat (nat_of_prime p)).

  (** * 1. Wilson's theorem in [zmod p] *)

  Theorem wilson_zmod : zmod_class P (int_of_nat (factorial (nat_pred p))) = - one.
  Proof.
    assert (hpl : (nat_pred p < p)%nat).
    { refine (transport (fun k => (nat_pred p < k)%nat) (nat_succ_pred p (lt_zero_prime p)) _).
      exact _. }
    refine ((residues_prod p _)^ @ _).
    exact (decfield_wilson (residues p (nat_pred p)) (residues_nodup p _ hpl)
             (residues_nonzero p _ hpl) (residues_full p)).
  Qed.

  (** * 2. Wilson's theorem as a divisibility *)

  Theorem wilson : multiples_of P (int_of_nat (factorial (nat_pred p)) + 1).
  Proof.
    refine (transport (multiples_of P) _ (fst (zmod_path_iff P _ (- one)) wilson_zmod)).
    cring_paths.
  Qed.

End Wilson.

Example wilson_mod_11
  : zmod_eqb 11%int (zmod_class 11%int (int_of_nat (factorial 10))) (- one) = true := idpath.
