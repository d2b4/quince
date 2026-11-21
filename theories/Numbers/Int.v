(** The integers on the hierarchy: the kernel's [Int] with its
    addition, multiplication and negation registered as operation-class
    instances; a commutative ring and an integral domain; [of_nat] into
    it is the kernel's [int_of_nat]. The order is IntOrder.v.

    Re-proved from Coq-HoTT Classes.implementations.natpair_integers
    (the ring [Z_ring] and the zero-product law [Z_zero_product]) and
    Classes.theory.integers ([int_integral_domain]) onto the Quince tower on
    the kernel's Spaces.Int, whose lemmas are the proofs. Difference:
    upstream constructs the integers as a quotient of pairs of
    naturals; the kernel line makes that a duplicate of the kernel's
    [Int], so the node lands on the kernel's type; the zero-product law
    is proved by signs, where upstream goes through the absolute value.

    Contents:
    1. Instances of the operation classes
    2. The commutative ring [iscommutativering_int]
    3. [of_nat] agrees with the kernel's coercion
    4. Signs and products; the integral domain [isintegraldomain_int]

    Layer: Numbers.

    Provenance: Coq-HoTT; module HoTT.Classes.implementations.natpair_integers
    (`Z_ring`, `Z_zero_product`) and Classes.theory.integers
    (`int_integral_domain`); commit fd312335d7949eb2b29aa33ad8552d5f49018a32;
    1299 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring OrderedRing.
From Quince.Numbers Require Import Nat.
Local Open Scope hierarchy_scope.
Local Set Universe Minimization ToSet.

(** * 1. Instances of the operation classes *)

Global Instance plus_int : Plus Int := int_add.
Global Instance mult_int : Mult Int := int_mul.
Global Instance zero_int : Zero Int := int_of_nat O.
Global Instance one_int : One Int := posS O.
Global Instance neg_int : Neg Int := int_neg.

Example int_two_minus_three : (2 : Int) - 3 = negS O := idpath.
Example int_neg_two_times_two : - (2 : Int) * 2 = negS 3 := idpath.

(** * 2. The commutative ring *)

(** In every universe, so that [Algebra/AbIntHom]'s group of integers
    is in every universe too. *)
Global Instance isabgroup_plus_int@{u} : IsAbGroup@{u} (A := Int) plus zero neg.
Proof.
  constructor.
  - constructor.
    + constructor.
      * constructor.
        { exact _. }
        { exact int_add_assoc. }
      * exact int_add_0_l.
      * exact int_add_0_r.
    + exact int_add_neg_l.
    + exact int_add_neg_r.
  - exact int_add_comm.
Qed.

Global Instance iscommutativemonoid_mult_int : IsCommutativeMonoid (A := Int) mult one.
Proof.
  constructor.
  - constructor.
    + constructor.
      * exact _.
      * exact int_mul_assoc.
    + exact int_mul_1_l.
    + exact int_mul_1_r.
  - exact int_mul_comm.
Qed.

Global Instance iscommutativering_int : IsCommutativeRing Int.
Proof.
  constructor.
  - constructor.
    + exact _.
    + exact (commonoid_monoid (IsCommutativeMonoid := iscommutativemonoid_mult_int)).
    + exact int_dist_l.
    + exact int_dist_r.
  - exact int_mul_comm.
Qed.

(** * 3. [of_nat] is the kernel's coercion *)

Lemma of_nat_int (n : nat) : of_nat n = int_of_nat n.
Proof.
  induction n as [| n IH].
  - reflexivity.
  - exact (ap int_succ IH @ int_nat_succ n).
Qed.

(** * 4. Signs, products, and the integral domain *)

Definition int_pos (x : Int) : Type0 := match x with posS _ => Unit | _ => Empty end.

Global Instance ishprop_int_pos (x : Int) : IsHProp (int_pos x).
Proof. destruct x; exact _. Qed.

Definition int_pos_to_nat (x : Int) (p : int_pos x) : { n : nat & int_of_nat (S n) = x }
  := match x return int_pos x -> _ with
     | posS n => fun _ => (n; idpath)
     | _ => fun e => Empty_rec e
     end p.

Lemma int_pos_mul (x y : Int) (p : int_pos x) (q : int_pos y) : int_pos (x * y).
Proof.
  destruct (int_pos_to_nat x p) as [n en], (int_pos_to_nat y q) as [m em].
  destruct en, em.
  exact (transport int_pos (int_nat_mul (S n) (S m))^ tt).
Qed.

Definition int_pos_ne_zero (x : Int) (p : int_pos x) : x <> 0
  := fun e => transport int_pos e p.

Definition int_neg_pos_ne_zero (x : Int) (p : int_pos (- x)) : x <> 0
  := fun e => transport (fun z => int_pos (- z)) e p.

(** Every integer is zero, positive, or the negation of a positive. *)
Definition int_sign_cases (x : Int) : (int_pos x + (x = 0)) + int_pos (- x)
  := match x with
     | negS _ => inr tt
     | posS _ => inl (inl tt)
     | _ => inl (inr idpath)
     end.

Lemma int_mul_neg_neg (x y : Int) : x * y = (- x) * (- y).
Proof.
  exact (int_mul_neg_r (- x) y @ ap int_neg (int_mul_neg_l x y) @ int_neg_neg (x * y))^.
Qed.

Lemma int_zero_product (x y : Int) (e : x * y = 0) : merely ((x = 0) + (y = 0)).
Proof.
  destruct (int_sign_cases x) as [[px | ex] | nx].
  - destruct (int_sign_cases y) as [[py | ey] | ny].
    + elim (int_pos_ne_zero _ (int_pos_mul x y px py) e).
    + exact (tr (inr ey)).
    + refine (Empty_rec (int_neg_pos_ne_zero _ _ e)).
      exact (transport int_pos (int_mul_neg_r x y) (int_pos_mul x (- y) px ny)).
  - exact (tr (inl ex)).
  - destruct (int_sign_cases y) as [[py | ey] | ny].
    + refine (Empty_rec (int_neg_pos_ne_zero _ _ e)).
      exact (transport int_pos (int_mul_neg_l x y) (int_pos_mul (- x) y nx py)).
    + exact (tr (inr ey)).
    + refine (Empty_rec (int_pos_ne_zero _ _ e)).
      exact (transport int_pos (int_mul_neg_neg x y)^ (int_pos_mul (- x) (- y) nx ny)).
Qed.

Global Instance isintegraldomain_int : IsIntegralDomain Int.
Proof.
  constructor.
  - exact _.
  - exact (int_pos_ne_zero (posS O) tt).
  - exact int_zero_product.
Qed.
