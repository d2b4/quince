(** Boolean sign tests on the integers: [int_nonneg_b] and [int_pos_b],
    the Booleans of IntOrder's [int_nonneg] and [int_pos]; each is
    related to its proposition in both directions and is invariant
    under multiplication by a positive integer, which is what descends
    the order of fractions to the rationals. Cancellation of a positive
    factor, antisymmetry and the strict-from-weak identity follow.

    Contents:
    1. The tests
    2. Relation to the propositions
    3. Invariance under a positive factor
    4. Cancellation, antisymmetry, strictness

    Layer: Numbers.
    Dependencies: Int, IntOrder, Hierarchy Operations, Notations, HoTT
    Basics, Types, Spaces.Int.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Numbers Require Import Int IntOrder.
Local Open Scope hierarchy_scope.
Local Set Universe Minimization ToSet.

(** * 1. The tests *)

Definition int_nonneg_b (x : Int) : Bool
  := match x with negS _ => false | _ => true end.

Definition int_pos_b (x : Int) : Bool
  := match x with posS _ => true | _ => false end.

Example int_nonneg_b_zero : int_nonneg_b 0 = true := idpath.
Example int_pos_b_zero : int_pos_b 0 = false := idpath.
Example int_pos_b_neg_two : int_pos_b (- (2 : Int)) = false := idpath.

(** * 2. Relation to the propositions *)

Definition int_nonneg_of_b (x : Int) : int_nonneg_b x = true -> int_nonneg x
  := match x with negS _ => fun e => false_ne_true e | _ => fun _ => tt end.

Definition int_nonneg_to_b (x : Int) : int_nonneg x -> int_nonneg_b x = true
  := match x with negS _ => fun e => Empty_rec e | _ => fun _ => idpath end.

Definition int_pos_of_b (x : Int) : int_pos_b x = true -> int_pos x
  := match x with posS _ => fun _ => tt | _ => fun e => false_ne_true e end.

Definition int_pos_to_b (x : Int) : int_pos x -> int_pos_b x = true
  := match x with posS _ => fun _ => idpath | _ => fun e => Empty_rec e end.

Definition int_nonneg_b_false (x : Int) : int_pos (- x) -> int_nonneg_b x = false
  := match x with negS _ => fun _ => idpath | _ => fun e => Empty_rec e end.

Definition int_pos_b_false (x : Int) : int_nonneg (- x) -> int_pos_b x = false
  := match x with posS _ => fun e => Empty_rec e | _ => fun _ => idpath end.

(** * 3. Invariance under a positive factor *)

Lemma int_nonneg_b_mul_pos (d x : Int) (p : int_pos d)
  : int_nonneg_b (d * x) = int_nonneg_b x.
Proof.
  destruct (int_sign_cases x) as [[px | ex] | nx].
  - exact (int_nonneg_to_b _ (int_pos_nonneg _ (int_pos_mul d x p px))
             @ (int_nonneg_to_b _ (int_pos_nonneg _ px))^).
  - exact (ap (fun w => int_nonneg_b (d * w)) ex @ ap int_nonneg_b (int_mul_0_r d)
             @ (ap int_nonneg_b ex)^).
  - exact (int_nonneg_b_false _
             (transport int_pos (int_mul_neg_r d x) (int_pos_mul d (- x) p nx))
             @ (int_nonneg_b_false x nx)^).
Qed.

Lemma int_pos_b_mul_pos (d x : Int) (p : int_pos d) : int_pos_b (d * x) = int_pos_b x.
Proof.
  destruct (int_sign_cases x) as [[px | ex] | nx].
  - exact (int_pos_to_b _ (int_pos_mul d x p px) @ (int_pos_to_b _ px)^).
  - exact (ap (fun w => int_pos_b (d * w)) ex @ ap int_pos_b (int_mul_0_r d)
             @ (ap int_pos_b ex)^).
  - exact (int_pos_b_false _ (int_pos_nonneg _
             (transport int_pos (int_mul_neg_r d x) (int_pos_mul d (- x) p nx)))
             @ (int_pos_b_false x (int_pos_nonneg _ nx))^).
Qed.

(** * 4. Cancellation, antisymmetry, strictness *)

Lemma int_nonneg_cancel_pos (d x : Int) (p : int_pos d) (q : int_nonneg (d * x))
  : int_nonneg x.
Proof.
  apply int_nonneg_of_b. exact ((int_nonneg_b_mul_pos d x p)^ @ int_nonneg_to_b _ q).
Qed.

Lemma int_pos_cancel_pos (d x : Int) (p : int_pos d) (q : int_pos (d * x)) : int_pos x.
Proof.
  apply int_pos_of_b. exact ((int_pos_b_mul_pos d x p)^ @ int_pos_to_b _ q).
Qed.

Lemma int_nonneg_antisym (x : Int) (p : int_nonneg x) (q : int_nonneg (- x)) : x = 0.
Proof. destruct x; [elim p | reflexivity | elim q]. Qed.

(** Positive is non-negative and not non-positive, as Booleans. *)
Definition int_pos_b_iff (x : Int)
  : int_pos_b x = andb (int_nonneg_b x) (negb (int_nonneg_b (- x)))
  := match x with negS _ => idpath | posS _ => idpath | _ => idpath end.
