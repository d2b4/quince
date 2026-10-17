(** The binomial theorem in a commutative semiring: [npow (a + b) n] is
    the sum over k below n + 1 of the binomial coefficient
    [nat_choose n k] times [npow a k * npow b (n - k)], by induction on
    n through Pascal's rule, which holds by computation for the
    kernel's [nat_choose]; the row sum of Pascal's triangle as the
    corollary at a = b = 1.

    Original. The kernel's Spaces.Nat.Binomial supplies [nat_choose]
    and its vanishing above the diagonal; the statement shape is
    Mathlib's [add_pow]; nothing is copied.

    Contents:
    1. The terms of the expansion and Pascal's rule
    2. The binomial theorem
    3. The row sum of Pascal's triangle
    4. Examples on the two-element ring

    Layer: Combinatorics.
    Dependencies: Hierarchy Operations, Notations, Monoid, Ring,
    OrderedRing, RangeSum, Power, HoTT Basics, Types, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Nat.Binomial.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring OrderedRing RangeSum
  Power.
Local Open Scope hierarchy_scope.

Section Binomial.

  Context {A : Type} `{IsSemiRing A} `{!IsCommutativeMonoid (A := A) mult one}.

  (** Rearrangements used below. *)
  Local Definition mult_left_comm (x y z : A) : x * (y * z) = y * (x * z)
    := sg_assoc x y z @ ap (fun w => w * z) (commonoid_comm x y) @ (sg_assoc y x z)^.

  Local Definition plus_left_comm (x y z : A) : x + (y + z) = y + (x + z)
    := sg_assoc x y z @ ap (fun w => w + z) (commonoid_comm x y) @ (sg_assoc y x z)^.

  (** * 1. The terms of the expansion and Pascal's rule *)

  (** The k-th term of the expansion of [npow (a + b) n]. *)
  Definition binom_term (a b : A) (n k : nat) : A
    := of_nat (nat_choose n k) * (npow a k * npow b (n - k)).

  (** The term of the expansion of [npow (a + b) (S n)] in position
      [S k] contributed by the upper entry of Pascal's rule. *)
  Definition binom_upper (a b : A) (n k : nat) : A
    := of_nat (nat_choose n (S k)) * (npow a (S k) * npow b (n - k)).

  Lemma binom_term_zero_r (a b : A) (n : nat) : binom_term a b n 0 = npow b n.
  Proof.
    unfold binom_term.
    rewrite nat_sub_zero_r.
    refine (ap (fun w => w * _) (of_nat_one (A := A)) @ _).
    exact (monoid_unit_l (op := mult) (unit := one) _
             @ monoid_unit_l (op := mult) (unit := one) _).
  Qed.

  Lemma binom_upper_last (a b : A) (n : nat) : binom_upper a b n n = 0.
  Proof.
    unfold binom_upper.
    rewrite (nat_choose_lt n (S n) (leq_refl _)).
    exact (semiring_absorb_l _).
  Qed.

  (** Pascal's rule, termwise: the entry below two entries of the
      triangle. *)
  Lemma binom_term_succ (a b : A) (n k : nat)
    : binom_term a b (S n) (S k) = a * binom_term a b n k + binom_upper a b n k.
  Proof.
    unfold binom_term, binom_upper.
    change (nat_choose (S n) (S k)) with (nat_choose n k + nat_choose n (S k))%nat.
    change (S n - S k)%nat with (n - k)%nat.
    rewrite of_nat_add, semiring_distr_r.
    apply (ap (fun w => w + _)).
    exact (mult_left_comm a _ _ @ ap (mult _) (sg_assoc a _ _))^.
  Qed.

  (** Multiplying a term by [b] raises the power of [b]; below the
      diagonal this is the upper term of the next position. *)
  Lemma binom_term_mult_b (a b : A) (n k : nat) (p : (k < n)%nat)
    : b * binom_term a b n (S k) = binom_upper a b n k.
  Proof.
    unfold binom_term, binom_upper.
    refine (mult_left_comm b _ _ @ ap (mult _) (mult_left_comm b _ _) @ _).
    exact (ap (fun m => _ * (_ * npow b m)) (nat_sub_succ_l n (S k) p))^.
  Qed.

  (** * 2. The binomial theorem *)

  Lemma binom_sum_succ (a b : A) (n : nat)
    : sum_range (binom_term a b (S n)) (S (S n))
      = npow b (S n)
        + (sum_range (fun k => a * binom_term a b n k) (S n)
           + sum_range (binom_upper a b n) (S n)).
  Proof.
    unfold sum_range.
    refine (fold_range_shift (op := plus) (unit := zero) _ _ @ _).
    apply ap011.
    - exact (binom_term_zero_r a b (S n)).
    - refine (fold_range_ext _ _ _ _ _ (fun i _ => binom_term_succ a b n i) @ _).
      exact (fold_range_op _ _ _).
  Qed.

  Lemma binom_sum_mult_b (a b : A) (n : nat)
    : b * sum_range (binom_term a b n) (S n)
      = npow b (S n) + sum_range (binom_upper a b n) n.
  Proof.
    refine (sum_range_mult_l b _ _ @ _).
    unfold sum_range.
    refine (fold_range_shift (op := plus) (unit := zero) _ _ @ _).
    apply ap011.
    - exact (ap (mult b) (binom_term_zero_r a b n)).
    - exact (fold_range_ext _ _ _ _ _ (fun i p => binom_term_mult_b a b n i p)).
  Qed.

  Lemma binom_sum_upper (a b : A) (n : nat)
    : sum_range (binom_upper a b n) (S n) = sum_range (binom_upper a b n) n.
  Proof.
    exact (ap (plus _) (binom_upper_last a b n) @ monoid_unit_r (op := plus) (unit := zero) _).
  Qed.

  Theorem binomial_theorem (a b : A) (n : nat)
    : npow (a + b) n = sum_range (binom_term a b n) (S n).
  Proof.
    induction n as [| n IH].
    - refine ((monoid_unit_l (op := plus) (unit := zero) _)^ @ _).
      exact (ap (plus 0) (binom_term_zero_r a b 0))^.
    - change (npow (a + b) (S n)) with ((a + b) * npow (a + b) n).
      rewrite IH, semiring_distr_r, (sum_range_mult_l a), binom_sum_mult_b, binom_sum_succ,
        binom_sum_upper.
      exact (plus_left_comm _ _ _).
  Qed.

  (** * 3. The row sum of Pascal's triangle *)

  Lemma sum_choose_row (n : nat)
    : sum_range (fun k => of_nat (nat_choose n k)) (S n) = npow (one + one) n.
  Proof.
    refine (_ @ (binomial_theorem one one n)^).
    apply fold_range_ext. intros k _.
    unfold binom_term.
    rewrite 2 npow_one_l.
    exact (ap (mult _) (monoid_unit_l (op := mult) (unit := one) one)
             @ monoid_unit_r (op := mult) (unit := one) _)^.
  Qed.

End Binomial.

(** * 4. Examples on the two-element ring *)

Example binom_term_bool_zero
  : @binom_term Bool plus_bool_xor mult_bool_and' zero_bool one_bool true true 2 0 = true
  := idpath.

(** [nat_choose 2 1 = 2], and 2 = 0 in the two-element ring. *)
Example binom_term_bool_one
  : @binom_term Bool plus_bool_xor mult_bool_and' zero_bool one_bool true true 2 1 = false
  := idpath.

Example binom_upper_bool
  : @binom_upper Bool plus_bool_xor mult_bool_and' zero_bool one_bool true true 2 0 = false
  := idpath.

(** The row sum of row 3 is 1 + 3 + 3 + 1 = 8 = 0 in the two-element ring. *)
Example sum_choose_row_bool
  : @sum_range Bool plus_bool_xor zero_bool
      (fun k => @of_nat Bool plus_bool_xor zero_bool one_bool (nat_choose 3 k)) 4 = false.
Proof. cbv. reflexivity. Defined.
