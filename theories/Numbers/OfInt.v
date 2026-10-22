(** The integers in any ring: [of_int] by the sign, its laws (it
    preserves zero, one, addition, negation and multiplication and
    agrees with [of_nat]), the identity on [Int], and into a strictly
    ordered ring positive on positive integers, strictly monotone,
    order-reflecting and injective.

    Original. The statement list is Coq-HoTT
    Classes.interfaces.integers (IntegersToRing and its SemiRingPreserving
    instance) and Mathlib's Int.cast with [Int.cast_add],
    [Int.cast_mul], [Int.cast_strictMono]; the proofs are by the
    kernel's integer induction [Int_ind].

    Contents:
    1. [of_int]; successor and predecessor
    2. The ring-map laws
    3. Agreement with [of_nat]; the identity on [Int]
    4. Order

    Layer: Numbers.
    Dependencies: Int, IntOrder, Hierarchy Operations, Notations,
    Orders, Monoid, Ring, OrderedRing, OrderedField, HoTT Basics,
    Types, Spaces.Nat, Spaces.Int.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Group Ring.
From Quince.Hierarchy Require Import OrderedRing OrderedField.
From Quince.Numbers Require Import Int IntOrder.
Local Open Scope hierarchy_scope.

(** * 1. The integers in a ring *)

Definition of_int {A : Type} `{Plus A, Zero A, One A, Neg A} (x : Int) : A :=
  match x with
  | negS n => - of_nat (S n)
  | posS n => of_nat (S n)
  | _ => 0
  end.

Example of_int_int_neg_three : of_int (A := Int) (negS 2) = negS 2 := idpath.
Example of_int_int_two : of_int (A := Int) (posS 1) = posS 1 := idpath.

Section OfIntRing.

  Context {A : Type} `{IsRing A}.

  Local Lemma plus_neg_plus (x a : A) : x + - (x + a) = - a.
  Proof.
    refine (ap (plus x) (group_inv_op (op := plus) x a) @ _).
    refine (ap (plus x) (abgroup_comm (- a) (- x)) @ _).
    refine (sg_assoc (op := plus) _ _ _ @ _).
    refine (ap (fun w => w + - a) (group_inv_r (op := plus) (unit := zero) x) @ _).
    exact (monoid_unit_l (op := plus) (unit := zero) _).
  Qed.

  Local Lemma neg_plus_plus (x a : A) : - x + (x + a) = a.
  Proof.
    refine (sg_assoc (op := plus) _ _ _ @ _).
    refine (ap (fun w => w + a) (group_inv_l (op := plus) (unit := zero) x) @ _).
    exact (monoid_unit_l (op := plus) (unit := zero) _).
  Qed.

  Lemma of_int_succ (x : Int) : of_int (A := A) (int_succ x) = 1 + of_int x.
  Proof.
    destruct x as [[| n] | | n]; cbn.
    - exact (plus_neg_plus one zero @ group_inv_unit (op := plus))^.
    - exact (plus_neg_plus one _)^.
    - reflexivity.
    - reflexivity.
  Qed.

  Lemma of_int_pred (x : Int) : of_int (A := A) (int_pred x) = neg 1 + of_int x.
  Proof.
    destruct x as [n | | [| n]]; cbn.
    - exact (group_inv_op (op := plus) one _ @ abgroup_comm _ _).
    - exact (ap neg (monoid_unit_r (op := plus) one) @ (monoid_unit_r (op := plus) _)^).
    - exact (neg_plus_plus one zero)^.
    - exact (neg_plus_plus one _)^.
  Qed.

  (** * 2. The ring-map laws *)

  Definition of_int_zero : of_int (A := A) 0 = 0 := idpath.

  Definition of_int_one : of_int (A := A) 1 = 1 := monoid_unit_r (op := plus) 1.

  Lemma of_int_add (x y : Int) : of_int (A := A) (x + y) = of_int x + of_int y.
  Proof.
    revert y. induction x as [| n IH | n IH]; intro y.
    - exact (monoid_unit_l (op := plus) _)^.
    - refine (ap of_int (int_add_succ_l n y) @ of_int_succ _ @ _).
      refine (ap (plus one) (IH y) @ sg_assoc (op := plus) _ _ _ @ _).
      exact (ap (fun w => w + _) (of_int_succ n)^).
    - refine (ap of_int (int_add_pred_l (int_neg n) y) @ of_int_pred _ @ _).
      refine (ap (plus (neg one)) (IH y) @ sg_assoc (op := plus) _ _ _ @ _).
      exact (ap (fun w => w + _) (of_int_pred (int_neg n))^).
  Qed.

  Lemma of_int_neg (x : Int) : of_int (A := A) (- x) = - of_int x.
  Proof.
    destruct x as [n | | n]; cbn.
    - exact (group_inv_inv (op := plus) _)^.
    - exact (group_inv_unit (op := plus))^.
    - reflexivity.
  Qed.

  Lemma of_int_mul (x y : Int) : of_int (A := A) (x * y) = of_int x * of_int y.
  Proof.
    revert y. induction x as [| n IH | n IH]; intro y.
    - exact (ring_mult_0_l _)^.
    - refine (ap of_int (int_mul_succ_l n y) @ of_int_add _ _ @ _).
      refine (ap (plus _) (IH y) @ _).
      refine (_ @ ap (fun w => w * _) (of_int_succ n)^).
      refine (_ @ (ring_distr_r _ _ _)^).
      exact (ap (fun w => w + _) (monoid_unit_l (op := mult) _)^).
    - refine (ap of_int (int_mul_pred_l (int_neg n) y) @ of_int_add _ _ @ _).
      refine (ap011 plus (of_int_neg y) (IH y) @ _).
      refine (_ @ ap (fun w => w * _) (of_int_pred (int_neg n))^).
      refine (_ @ (ring_distr_r _ _ _)^).
      refine (ap (fun w => w + _) _).
      exact ((ap neg (monoid_unit_l (op := mult) _))^ @ (ring_neg_mult_l _ _)^).
  Qed.

  Lemma of_int_sub (x y : Int) : of_int (A := A) (x - y) = of_int x - of_int y.
  Proof. exact (of_int_add x (- y) @ ap (plus _) (of_int_neg y)). Qed.

  (** * 3. Agreement with [of_nat] *)

  Definition of_int_of_nat (n : nat) : of_int (A := A) (int_of_nat n) = of_nat n
    := match n with O => idpath | S _ => idpath end.

End OfIntRing.

Lemma of_int_id (x : Int) : of_int x = x.
Proof.
  destruct x as [n | | n]; cbn.
  - exact (ap int_neg (of_nat_int (S n))).
  - reflexivity.
  - exact (of_nat_int (S n)).
Qed.

(** * 4. Order *)

Section OfIntOrder.

  Context {A : Type} `{IsStrictOrderedRing A}.

  Lemma of_int_pos (x : Int) (p : int_pos x) : (0 : A) < of_int x.
  Proof.
    destruct (int_pos_to_nat x p) as [n e]. destruct e. exact (of_nat_pos n).
  Qed.

  Lemma of_int_lt (x y : Int) (p : x < y) : of_int (A := A) x < of_int y.
  Proof.
    apply lt_of_sub_pos.
    refine (transport (fun w => 0 < w) (of_int_sub y x) _).
    exact (of_int_pos (y - x) p).
  Qed.

  Lemma of_int_lt_reflect (x y : Int) (p : of_int (A := A) x < of_int y) : x < y.
  Proof.
    destruct (int_trichotomy x y) as [[l | e] | g].
    - exact l.
    - destruct e. exact (Empty_rec (irreflexivity _ p)).
    - exact (Empty_rec (irreflexivity _ (transitivity p (of_int_lt y x g)))).
  Qed.

  Lemma of_int_inj (x y : Int) (e : of_int (A := A) x = of_int y) : x = y.
  Proof.
    destruct (int_trichotomy x y) as [[l | e'] | g].
    - exact (Empty_rec (ne_of_lt _ _ (of_int_lt x y l) e)).
    - exact e'.
    - exact (Empty_rec (ne_of_lt _ _ (of_int_lt y x g) e^)).
  Qed.

End OfIntOrder.
