(** The natural absolute value of an integer. [int_abs x] is the natural
    number [n] with [x = n] or [x = - n]; it fixes the naturals, ignores
    sign, is zero only at zero, and is multiplicative. Every integer is
    a unit [1] or [- 1] times its absolute value, and integers with the
    same absolute value are equal up to sign.

    Original, with Rocq Stdlib ZArith ([Z.abs_nat], [Zabs2Nat.inj_mul],
    [Zabs_nat_opp], rocq-stdlib 9.1.0) as the statement list only, on
    the kernel's Spaces.Int.

    Contents:
    1. The absolute value and its sign
    2. Products

    Layer: NumberTheory.
    Dependencies: Numbers Int, IntOrder; Hierarchy Operations, Notations; HoTT
    Basics, Types, Spaces.Nat, Spaces.Int.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Numbers Require Import Int IntOrder.

Local Open Scope hierarchy_scope.

(** * 1. The absolute value and its sign *)

Definition int_abs (x : Int) : nat
  := match x with
     | negS n => S n
     | posS n => S n
     | _ => O
     end.

Example int_abs_neg_five : int_abs (- 5%int) = 5%nat := idpath.
Example int_abs_seven : int_abs 7%int = 7%nat := idpath.

Definition int_abs_of_nat (n : nat) : int_abs (int_of_nat n) = n
  := match n with O => idpath | S _ => idpath end.

Definition int_abs_neg (x : Int) : int_abs (- x) = int_abs x
  := match x with negS _ => idpath | posS _ => idpath | _ => idpath end.

(** An integer is its absolute value or the negation of it. *)
Definition int_abs_spec (x : Int)
  : (x = int_of_nat (int_abs x)) + (x = - int_of_nat (int_abs x))
  := match x with
     | negS _ => inr idpath
     | _ => inl idpath
     end.

(** A non-negative integer is its absolute value. *)
Lemma int_abs_nonneg (x : Int) (p : int_nonneg x) : int_of_nat (int_abs x) = x.
Proof. destruct x; [elim p | reflexivity | reflexivity]. Qed.

Lemma int_abs_zero (x : Int) (p : int_abs x = O) : x = 0.
Proof. destruct x; [discriminate p | reflexivity | discriminate p]. Qed.

(** A unit [s], one or minus one, with [s * x = |x|]. *)
Definition int_abs_unit (x : Int) : Int
  := match x with negS _ => negS O | _ => posS O end.

Lemma int_abs_unit_mul (x : Int) : int_abs_unit x * x = int_of_nat (int_abs x).
Proof.
  destruct x as [n | | n].
  - exact (int_mul_neg_l one (negS n) @ ap int_neg (int_mul_1_l _)).
  - reflexivity.
  - exact (int_mul_1_l _).
Qed.

Lemma int_abs_unit_square (x : Int) : int_abs_unit x * int_abs_unit x = 1.
Proof. destruct x; reflexivity. Qed.

(** Integers with the same absolute value agree up to sign. *)
Lemma int_abs_eq (x y : Int) (p : int_abs x = int_abs y) : (x = y) + (x = - y).
Proof.
  destruct (int_abs_spec x) as [ex | ex], (int_abs_spec y) as [ey | ey];
    rewrite ex, ey, p.
  - left; reflexivity.
  - right; exact (int_neg_neg _)^.
  - right; reflexivity.
  - left; reflexivity.
Qed.

(** * 2. Products *)

Lemma int_abs_mul_nat (n m : nat)
  : int_abs (int_of_nat n * int_of_nat m) = (n * m)%nat.
Proof. exact (ap int_abs (int_nat_mul n m) @ int_abs_of_nat _). Qed.

Lemma int_abs_mul (x y : Int) : int_abs (x * y) = (int_abs x * int_abs y)%nat.
Proof.
  refine (_ @ int_abs_mul_nat (int_abs x) (int_abs y)).
  destruct (int_abs_spec x) as [ex | ex], (int_abs_spec y) as [ey | ey].
  - exact (ap011 (fun a b => int_abs (a * b)) ex ey).
  - refine (ap011 (fun a b => int_abs (a * b)) ex ey @ _).
    exact (ap int_abs (int_mul_neg_r _ _) @ int_abs_neg _).
  - refine (ap011 (fun a b => int_abs (a * b)) ex ey @ _).
    exact (ap int_abs (int_mul_neg_l _ _) @ int_abs_neg _).
  - refine (ap011 (fun a b => int_abs (a * b)) ex ey @ _).
    exact (ap int_abs (int_mul_neg_neg _ _)^).
Qed.

Example int_abs_mul_example : int_abs (- 3%int * 4%int) = (3 * 4)%nat := idpath.

Lemma int_abs_pos (y : Int) (ny : y <> 0) : (0 < int_abs y)%nat.
Proof. destruct y as [n | | n]; [exact _ | elim (ny idpath) | exact _]. Qed.
