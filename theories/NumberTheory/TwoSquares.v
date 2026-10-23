(** Fermat's two-squares theorem. An odd prime [p] with [p/2] even, that
    is [p ≡ 1 (mod 4)], is a sum of two squares. By Euler's criterion
    [−1 ≡ x²] for some [x]; Thue's lemma gives [u ≡ xv] with
    [|u|, |v| ≤ ⌊√p⌋], not both [0]. Then
    [u² + v² = (u − xv)(u + xv) + (x² + 1)v²] is a multiple of [p], and
    [0 < u² + v² < 2p], as [⌊√p⌋² < p]; so [u² + v² = p].

    Original. The statement is Mathlib's [Nat.Prime.sq_add_sq]
    (NumberTheory.SumTwoSquares, read at [56a00585]), there proved
    through the Gaussian integers; the proof by Thue's lemma is the
    classical one; nothing is copied.

    Contents:
    1. Squares of absolute values
    2. A multiple of [p] between [0] and [2p]
    3. The theorem

    Layer: NumberTheory.
    Dependencies: Thue, NatSqrt, LegendreEuler, IntDivides, IntMod;
    Algebra IdealGenerated, Divisibility, CRingTactic; Numbers Nat, Int,
    IntAbs; Hierarchy Operations, Notations, Ring; HoTT Basics, Types,
    Truncations, Spaces.Nat, Spaces.Int.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core
  Spaces.Int.
From Quince.Combinatorics Require Import NatDivision.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Numbers Require Import Nat Int IntAbs.
From Quince.Algebra Require Import IdealGenerated Divisibility CRingTactic.
From Quince.NumberTheory Require Import IntDivides IntMod LegendreEuler NatSqrt Thue.

Local Open Scope hierarchy_scope.

(** * 1. Squares of absolute values *)

Lemma int_abs_square (u : Int) : int_of_nat (int_abs u * int_abs u)%nat = u * u.
Proof.
  refine ((int_nat_mul _ _)^ @ _). change (int_of_nat (int_abs u) * int_of_nat (int_abs u) = u * u).
  rewrite <- (int_abs_unit_mul u).
  refine (_ @ ap (fun w => w * (u * u)) (int_abs_unit_square u) @ monoid_unit_l _). cring_paths.
Qed.

(** * 2. A multiple of [p] between [0] and [2p] *)

(** A positive multiple of [p] below [2p] is [p]. *)
Lemma multiple_below_double (p n : nat) (d : (p | n)%nat) (pos : (0 < n)%nat)
  (l : (n < p + p)%nat) : n = p.
Proof.
  destruct d as [[| [| k]] e]; destruct e.
  - elim (not_lt_zero_r _ pos).
  - exact (nat_add_zero_r p).
  - elim (lt_irrefl _ (lt_leq_lt_trans (nat_add_l_monotone p (leq_add_r p (k * p))) l)).
Qed.

(** * 3. The theorem *)

Section TwoSquares.
  Context `{Funext} (p : Prime) (hp : nat_of_prime p <> 2%nat).

  Local Notation P := (int_of_nat (nat_of_prime p)).
  Local Notation m := (nat_sqrt (nat_of_prime p)).

  (** Fermat's theorem: a prime [p] with [p/2] even is [a² + b²]. *)
  Theorem two_squares (h4 : (2 | nat_of_prime p / 2)%nat)
    : merely {a : nat & {b : nat & (a * a + b * b)%nat = nat_of_prime p}}.
  Proof.
    pose proof (snd (neg_one_square_iff p hp) h4) as s. strip_truncations. destruct s as [y ey].
    pose proof (zmod_class_surj P y) as c. strip_truncations. destruct c as [x ex].
    apply tr. destruct (thue_lemma p x) as [u [v [nz [bu [bv d]]]]].
    exists (int_abs u), (int_abs v).
    assert (hx : multiples_of P (x * x - - 1)).
    { apply (fst (zmod_path_iff P _ _)). exact (ap011 mult ex ex @ ey). }
    assert (d2 : multiples_of P (u * u + v * v)).
    { refine (transport (multiples_of P) _
                (multiples_of_plus _ _ _ (multiples_of_mult_r _ _ (u + x * v) d)
                   (multiples_of_mult_r _ _ (v * v) hx))).
      cring_paths. }
    assert (d3 : multiples_of P (int_of_nat (int_abs u * int_abs u + int_abs v * int_abs v)%nat)).
    { refine (transport (multiples_of P) (_ @ int_nat_add _ _) d2).
      exact (ap011 plus (int_abs_square u)^ (int_abs_square v)^). }
    apply multiple_below_double.
    - exact (transport (fun w => (p | w)%nat) (int_abs_of_nat _)
               (fst (multiples_of_nat_iff p _) d3)).
    - destruct nz as [nu | nv].
      + exact (lt_leq_lt_trans (leq_refl 0)
                 (leq_trans (nat_mul_monotone (int_abs_pos u nu) (int_abs_pos u nu))
                    (leq_add_r _ _))).
      + exact (leq_trans (nat_mul_monotone (int_abs_pos v nv) (int_abs_pos v nv))
                 (leq_add_l _ _)).
    - refine (lt_leq_lt_trans
                (nat_add_monotone (nat_mul_monotone bu bu) (nat_mul_monotone bv bv)) _).
      exact (nat_add_strictly_monotone (nat_sqrt_prime_lt p) (nat_sqrt_prime_lt p)).
  Qed.

End TwoSquares.
