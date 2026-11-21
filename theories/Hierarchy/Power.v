(** Natural-number powers in a type with a multiplication and a one:
    [npow x n] is x multiplied n times, by recursion on the exponent.
    A map preserving products and one preserves powers.
    The laws: zero and successor exponents, the unit, addition and
    multiplication of exponents under a monoid, and for commuting [x]
    and [y] the powers commuting and [(x y)ⁿ = xⁿ yⁿ]; their case of a
    commutative monoid; [0 ^ (S n) = 0] under a semiring;
    non-negativity under an ordered ring and positivity under a strictly
    ordered ring. Reals/Pow is this definition at [R] under Rocq
    Stdlib's names.

    Original. Statement shapes from Mathlib's [Monoid.npow] and its
    [pow_*] lemmas; nothing is copied. No notation: HoTT reserves the
    symbol ^ for path inversion.

    Contents:
    1. [npow]
    2. Laws under a monoid
    3. Laws under a commutative monoid
    4. Laws under the semiring and ordered-ring classes
    5. Examples on the Booleans

    Layer: Hierarchy.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring OrderedRing
  RangeSum.
Local Open Scope hierarchy_scope.

(** * 1. [npow] *)

Fixpoint npow {A : Type} `{Mult A, One A} (x : A) (n : nat) : A :=
  match n with
  | O => 1
  | S n => x * npow x n
  end.

(** A map that preserves products and one preserves powers; no law of
    either side is needed. *)
Lemma npow_map {A B : Type} `{Mult A, One A} `{Mult B, One B} (f : A -> B)
  (hm : forall x y : A, f (x * y) = f x * f y) (h1 : f 1 = 1) (x : A) (n : nat)
  : f (npow x n) = npow (f x) n.
Proof. induction n as [| n IH]; [exact h1 | exact (hm x _ @ ap (mult (f x)) IH)]. Qed.

(** * 2. Laws under a monoid *)

Section PowerMonoid.

  Context {A : Type} `{Mult A, One A} `{!IsMonoid (A := A) mult one}.

  Definition npow_zero (x : A) : npow x 0 = 1 := idpath.

  Definition npow_succ (x : A) (n : nat) : npow x (S n) = x * npow x n := idpath.

  Lemma npow_one_r (x : A) : npow x 1 = x.
  Proof.
    exact (monoid_unit_r x).
  Qed.

  Lemma npow_one_l (n : nat) : npow (1 : A) n = 1.
  Proof.
    induction n as [| n IH].
    - reflexivity.
    - exact (monoid_unit_l _ @ IH).
  Qed.

  (** The factor may be peeled on the right as well. *)
  Lemma npow_succ_r (x : A) (n : nat) : npow x (S n) = npow x n * x.
  Proof.
    induction n as [| n IH].
    - exact (monoid_unit_r x @ (monoid_unit_l x)^).
    - exact (ap (mult x) IH @ sg_assoc x _ x).
  Qed.

  Lemma npow_add (x : A) (m n : nat) : npow x (m + n)%nat = npow x m * npow x n.
  Proof.
    induction m as [| m IH].
    - exact (monoid_unit_l _)^.
    - exact (ap (mult x) IH @ sg_assoc x _ _).
  Qed.

  Lemma npow_mul (x : A) (m n : nat) : npow x (m * n)%nat = npow (npow x n) m.
  Proof.
    induction m as [| m IH].
    - reflexivity.
    - exact (npow_add x n (m * n) @ ap (mult (npow x n)) IH).
  Qed.

  (** Powers of commuting elements commute, and the power of their
      product is the product of their powers. *)
  Lemma commute_pow_r (x y : A) (c : x * y = y * x) (n : nat)
    : x * npow y n = npow y n * x.
  Proof.
    induction n as [| n IH].
    - exact (monoid_unit_r x @ (monoid_unit_l x)^).
    - change (x * (y * npow y n) = (y * npow y n) * x).
      refine (sg_assoc _ _ _ @ ap (fun w => w * _) c @ (sg_assoc _ _ _)^ @ _).
      exact (ap (mult y) IH @ sg_assoc _ _ _).
  Qed.

  Lemma commute_pow (x y : A) (c : x * y = y * x) (i j : nat)
    : npow x i * npow y j = npow y j * npow x i.
  Proof. apply commute_pow_r. exact (commute_pow_r y x c^ i)^. Qed.

  Lemma pow_op_commute (x y : A) (c : x * y = y * x) (n : nat)
    : npow (x * y) n = npow x n * npow y n.
  Proof.
    induction n as [| n IH].
    - exact (monoid_unit_l (op := mult) (unit := one) one)^.
    - change ((x * y) * npow (x * y) n = (x * npow x n) * (y * npow y n)).
      refine (ap (mult (x * y)) IH @ (sg_assoc x y (npow x n * npow y n))^ @ ap (mult x) _
                @ sg_assoc x (npow x n) (y * npow y n)).
      exact (sg_assoc (op := mult) y (npow x n) (npow y n)
               @ ap (fun w : A => w * npow y n) (commute_pow_r y x c^ n)
               @ (sg_assoc (op := mult) (npow x n) y (npow y n))^).
  Qed.

End PowerMonoid.

(** * 3. Laws under a commutative monoid *)

Section PowerCommutativeMonoid.

  Context {A : Type} `{Mult A, One A} `{!IsCommutativeMonoid (A := A) mult one}.

  Lemma npow_mult_distrib (x y : A) (n : nat) : npow (x * y) n = npow x n * npow y n.
  Proof. exact (pow_op_commute x y (commonoid_comm x y) n). Qed.

  Lemma npow_comm (x y : A) (n : nat) : x * npow y n = npow y n * x.
  Proof. exact (commute_pow_r x y (commonoid_comm x y) n). Qed.

End PowerCommutativeMonoid.

(** * 4. Laws under the semiring and ordered-ring classes *)

Section PowerSemiRing.

  Context {A : Type} `{IsSemiRing A}.

  Lemma npow_zero_l (n : nat) : npow (0 : A) (S n) = 0.
  Proof.
    exact (semiring_absorb_l _).
  Qed.

End PowerSemiRing.

Section PowerOrderedRing.

  Context {A : Type} `{IsOrderedRing A}.

  Lemma npow_nonneg (x : A) (n : nat) (p : 0 ≤ x) : 0 ≤ npow x n.
  Proof.
    induction n as [| n IH].
    - exact ordered_ring_zero_le_one.
    - exact (ordered_ring_mult_nonneg x _ p IH).
  Qed.

End PowerOrderedRing.

Section PowerStrictOrderedRing.

  Context {A : Type} `{IsStrictOrderedRing A}.

  Lemma npow_pos (x : A) (n : nat) (p : 0 < x) : 0 < npow x n.
  Proof.
    induction n as [| n IH].
    - exact strict_ordered_ring_zero_lt_one.
    - exact (strict_ordered_ring_mult_pos x _ p IH).
  Qed.

End PowerStrictOrderedRing.

(** * 5. Examples on the Booleans *)

Example npow_bool_true : @npow Bool mult_bool_and' one_bool true 3 = true := idpath.

Example npow_bool_false : @npow Bool mult_bool_and' one_bool false 2 = false := idpath.

Example npow_bool_zero : @npow Bool mult_bool_and' one_bool false 0 = true := idpath.

(** De Morgan: negation takes conjunction and [true] to disjunction and
    [false], so it takes powers under [andb] to powers under [orb]. *)
Example npow_map_negb (x : Bool) (n : nat)
  : negb (@npow Bool mult_bool_and' one_bool x n) = @npow Bool orb false (negb x) n
  := @npow_map Bool Bool mult_bool_and' one_bool orb false negb
       (fun a b => match a with true => idpath | false => idpath end) idpath x n.
