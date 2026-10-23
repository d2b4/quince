(** The greatest common divisor of two integers. [int_gcd x y] is the
    kernel's [nat_gcd] of the absolute values, as a non-negative integer.
    It divides [x] and [y], every common divisor divides it, and it is
    the only non-negative integer with these two properties. It is
    commutative and associative, ignores signs, has [gcd x 0 = |x|] and
    [gcd x 1 = 1], and is zero exactly at [(0, 0)].

    Original, with Rocq Stdlib ZArith.Znumtheory ([Zis_gcd], [Z.gcd],
    [Zis_gcd_unique], [Z.gcd_comm], [Z.gcd_assoc], [Z.gcd_opp_l],
    [Z.gcd_0_r], [Z.gcd_1_r], [Z.gcd_eq_0], rocq-stdlib 9.1.0) as the
    statement list only, over the kernel's [nat_gcd] and
    Combinatorics/NatDivision ([nat_divides_l_gcd], [nat_divides_r_gcd],
    [nat_gcd_unique]).

    Contents:
    1. The gcd and its computation
    2. A common divisor divided by every common divisor
    3. Laws
    4. Uniqueness

    Layer: NumberTheory.
    Dependencies: IntDivides; Algebra IdealGenerated,
    Divisibility; Numbers Int, IntAbs, IntOrder; Hierarchy Operations,
    Notations; HoTT Basics, Types, Truncations, Spaces.Nat, Spaces.Int.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core
  Spaces.Int.
From Quince.Combinatorics Require Import NatDivision.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Numbers Require Import Int IntOrder.
From Quince.Algebra Require Import IdealGenerated Divisibility.
From Quince.Numbers Require Import IntAbs.
From Quince.NumberTheory Require Import IntDivides.

Local Open Scope hierarchy_scope.

(** * 1. The gcd and its computation *)

Definition int_gcd (x y : Int) : Int := int_of_nat (nat_gcd (int_abs x) (int_abs y)).

Example int_gcd_neg12_18 : int_gcd (- 12%int) 18%int = 6%int := idpath.
Example int_gcd_zero_neg7 : int_gcd 0 (- 7%int) = 7%int := idpath.
Example int_gcd_35_neg21 : int_gcd 35%int (- 21%int) = 7%int := idpath.

Definition int_abs_gcd (x y : Int) : int_abs (int_gcd x y) = nat_gcd (int_abs x) (int_abs y)
  := int_abs_of_nat _.

Definition int_gcd_nonneg (x y : Int) : int_nonneg (int_gcd x y) := int_nonneg_of_nat _.

(** * 2. A common divisor divided by every common divisor *)

Definition int_gcd_divides_l (x y : Int) : multiples_of (int_gcd x y) x
  := snd (multiples_of_nat_iff _ x) (nat_divides_l_gcd_l _ _).

Definition int_gcd_divides_r (x y : Int) : multiples_of (int_gcd x y) y
  := snd (multiples_of_nat_iff _ y) (divides_l_nat_gcd_r _ _).

Lemma multiples_of_gcd (d x y : Int)
  (p : multiples_of d x) (q : multiples_of d y) : multiples_of d (int_gcd x y).
Proof.
  apply (snd (multiples_of_iff_nat _ _)). rewrite int_abs_gcd.
  exact (nat_divides_r_gcd _ _ _ (nat_divides_of_multiples d x p) (nat_divides_of_multiples d y q)).
Qed.

(** * 3. Laws *)

Definition int_gcd_comm (x y : Int) : int_gcd x y = int_gcd y x
  := ap int_of_nat (nat_gcd_comm _ _).

Lemma int_gcd_assoc (x y z : Int) : int_gcd x (int_gcd y z) = int_gcd (int_gcd x y) z.
Proof. unfold int_gcd. rewrite !int_abs_of_nat. exact (ap int_of_nat (nat_gcd_assoc _ _ _)). Qed.

Lemma int_gcd_neg_l (x y : Int) : int_gcd (- x) y = int_gcd x y.
Proof. unfold int_gcd. rewrite int_abs_neg. reflexivity. Qed.

Lemma int_gcd_neg_r (x y : Int) : int_gcd x (- y) = int_gcd x y.
Proof. unfold int_gcd. rewrite int_abs_neg. reflexivity. Qed.

Definition int_gcd_zero_l (x : Int) : int_gcd 0 x = int_of_nat (int_abs x) := idpath.

Definition int_gcd_zero_r (x : Int) : int_gcd x 0 = int_of_nat (int_abs x)
  := ap int_of_nat (nat_gcd_zero_r _).

Definition int_gcd_one_r (x : Int) : int_gcd x 1 = 1 := ap int_of_nat (nat_gcd_one_r _).

Lemma int_gcd_zero_iff (x y : Int) : int_gcd x y = 0 <-> (x = 0) * (y = 0).
Proof.
  split.
  - intro e. pose (e' := (int_abs_gcd x y)^ @ ap int_abs e).
    destruct (fst (nat_gcd_zero_iff_zero _ _) e') as [ex ey].
    exact (int_abs_zero x ex, int_abs_zero y ey).
  - intros [ex ey]. rewrite ex, ey. reflexivity.
Qed.

(** * 4. Uniqueness *)

Lemma int_gcd_unique (d x y : Int) (nd : int_nonneg d)
  (H : forall e, multiples_of e x -> multiples_of e y -> multiples_of e d)
  (px : multiples_of d x) (py : multiples_of d y)
  : int_gcd x y = d.
Proof.
  refine (_ @ int_abs_nonneg d nd). apply (ap int_of_nat).
  refine (nat_gcd_unique _ _ _ _ (nat_divides_of_multiples d x px)
            (nat_divides_of_multiples d y py)).
  intros q qx qy.
  exact (fst (multiples_of_nat_iff q d)
           (H _ (snd (multiples_of_nat_iff q x) qx) (snd (multiples_of_nat_iff q y) qy))).
Qed.
