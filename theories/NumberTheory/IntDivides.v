(** Divisibility on the integers. Integer divisibility is the
    commutative-ring divisibility [multiples_of] of Divisibility.v; this
    file relates it to the kernel's [NatDivides]: [x] divides [y] exactly
    when [|x|] divides [|y|]. So integer divisibility is decidable, by
    computation; two integers dividing each other are equal up to sign;
    a divisor of a non-zero integer is no larger in absolute value; and
    the divisors of one are one and minus one.

    Original, with Rocq Stdlib ZArith.Znumtheory ([Zdivide_dec],
    [Zdivide_antisym], [Zdivide_bounds], [Zdivide_1], rocq-stdlib
    9.1.0) as the statement list only, over the kernel's
    Spaces.Nat.Division, whose lemmas are imported and not re-proved.

    Contents:
    1. Agreement with the kernel's divisibility of naturals
    2. Decidability
    3. Antisymmetry, bounds and units

    Layer: NumberTheory.
    Dependencies: IntAbs; Algebra IdealGenerated, Divisibility; Numbers
    Int; Hierarchy Operations, Notations, Monoid, Ring; HoTT Basics,
    Types, Truncations, Spaces.Nat, Spaces.Int.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core Spaces.Nat.Division
  Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Numbers Require Import Int.
From Quince.Algebra Require Import IdealGenerated Divisibility.
From Quince.NumberTheory Require Import IntAbs.

Local Open Scope hierarchy_scope.

(** * 1. Agreement with the kernel's divisibility of naturals *)

Definition multiples_of_nat (n m : nat)
  : NatDivides n m -> multiples_of (int_of_nat n) (int_of_nat m)
  := fun d => tr (int_of_nat d.1; int_nat_mul d.1 n @ ap int_of_nat d.2).

Definition nat_divides_of_multiples (x y : Int)
  : multiples_of x y -> NatDivides (int_abs x) (int_abs y).
Proof.
  intro p. destruct (dec (NatDivides (int_abs x) (int_abs y))) as [d | nd]; [exact d |].
  apply Empty_rec. strip_truncations. destruct p as [r p].
  exact (nd (int_abs r; (int_abs_mul r x)^ @ ap int_abs p)).
Defined. (* data: its value is computed with *)

(** [x] divides [|x|] and [|x|] divides [x]. *)
Definition multiples_of_abs_r (x : Int) : multiples_of x (int_of_nat (int_abs x))
  := tr (int_abs_unit x; int_abs_unit_mul x).

Lemma multiples_of_abs_l (x : Int) : multiples_of (int_of_nat (int_abs x)) x.
Proof.
  refine (tr (int_abs_unit x; _)). rewrite <- int_abs_unit_mul.
  rewrite (sg_assoc (op := mult)), int_abs_unit_square. exact (monoid_unit_l x).
Qed.

Lemma multiples_of_iff_nat (x y : Int)
  : multiples_of x y <-> NatDivides (int_abs x) (int_abs y).
Proof.
  split; [exact (nat_divides_of_multiples x y) |].
  intro d.
  refine (multiples_of_trans _ _ _ (multiples_of_abs_r x) _).
  refine (multiples_of_trans _ _ _ (multiples_of_nat _ _ d) (multiples_of_abs_l y)).
Qed.

(** A natural divisor, as an integer. *)
Definition multiples_of_nat_iff (n : nat) (y : Int)
  : multiples_of (int_of_nat n) y <-> NatDivides n (int_abs y)
  := transport (fun k => multiples_of (int_of_nat n) y <-> NatDivides k (int_abs y))
       (int_abs_of_nat n) (multiples_of_iff_nat (int_of_nat n) y).

(** * 2. Decidability *)

Global Instance decidable_multiples_of_int (x y : Int) : Decidable (multiples_of x y)
  := decidable_iff (snd (multiples_of_iff_nat x y), fst (multiples_of_iff_nat x y)) _.

Example multiples_of_decide_4_12
  : (if dec (multiples_of 4%int (- 12%int)) then true else false) = true := idpath.

Example multiples_of_decide_5_12
  : (if dec (multiples_of (- 5%int) 12%int) then true else false) = false := idpath.

(** * 3. Antisymmetry, bounds and units *)

Lemma multiples_of_antisym_int (x y : Int)
  : multiples_of x y -> multiples_of y x -> (x = y) + (x = - y).
Proof.
  intros p q. apply int_abs_eq.
  exact (nat_divides_antisym _ _ (nat_divides_of_multiples x y p) (nat_divides_of_multiples y x q)).
Qed.

Lemma multiples_of_int_abs_le (x y : Int) (p : multiples_of x y) (ny : y <> 0)
  : (int_abs x <= int_abs y)%nat.
Proof. exact (leq_divides _ _ (int_abs_pos y ny) (nat_divides_of_multiples x y p)). Qed.

Lemma multiples_of_one_r_int (x : Int) (p : multiples_of x 1) : (x = 1) + (x = - one).
Proof.
  apply int_abs_eq.
  exact (nat_divides_antisym _ _ (nat_divides_of_multiples x 1 p) (nat_divides_one_l _)).
Qed.
