(** Bézout's identity on the integers and its consequences. For all
    integers [x] and [y] there are integers [a] and [b] with
    [a x + b y = gcd x y], computed from the kernel's [nat_bezout]
    on the absolute values. Two integers are coprime when their gcd is
    one, which holds exactly when some combination of them is one. Then
    Gauss's lemma: a divisor of [y z] coprime to [y] divides [z]; and
    coprime divisors of [z] have a product dividing [z].

    Original, with Rocq Stdlib 9.1.0 ZArith/Znumtheory.v as the
    statement list only: [Zis_gcd_bezout] (line 378), here for the gcd
    [int_gcd] only, not every [d] with [Zis_gcd]; [rel_prime] (407),
    here [gcd = 1] as in [Z.coprime], equivalent by
    [rel_prime_iff_coprime] (409); [rel_prime_bezout] (424),
    [bezout_rel_prime] (430), [Gauss] (440) and [rel_prime_sym] (521).
    Stdlib has no form of the product lemma; its [rel_prime_mult]
    (452), coprimality to a product, is not proved here. Over
    Combinatorics/NatDivision ([NatBezout], [nat_bezout]), which
    states Bézout over the naturals as
    [a n = d + b m] in one of the two orders; here the signs are
    absorbed into integer coefficients.

    Contents:
    1. Bézout's identity
    2. Coprimality
    3. Gauss's lemma and products of coprime divisors

    Layer: NumberTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core
  Spaces.Int.
From Quince.Combinatorics Require Import NatDivision.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring
  CRingTactic.
From Quince.Numbers Require Import Int.
From Quince.Algebra Require Import IdealGenerated Divisibility.
From Quince.Numbers Require Import IntAbs.
From Quince.NumberTheory Require Import IntDivides IntGcd.

Local Open Scope hierarchy_scope.

(** * 1. Bézout's identity *)

(** The kernel's natural-number form [a n = d + b m], with integer
    coefficients. *)
Definition int_of_nat_bezout (n m d : nat) (h : NatBezout n m d)
  : {a : Int & {b : Int & a * int_of_nat n + b * int_of_nat m = int_of_nat d}}.
Proof.
  destruct h as [a [b p]].
  refine (int_of_nat a; - int_of_nat b; _).
  refine (ap (fun u => u + _) (int_nat_mul a n @ ap int_of_nat p @ (int_nat_add _ _)^) @ _).
  refine (ap (fun u => _ + u) (int_mul_neg_l _ _) @ _).
  refine ((int_add_assoc _ _ _)^ @ _).
  refine (ap (fun u => _ + u) (ap (fun v => v + _) (int_nat_mul b m)^ @ int_add_neg_r _) @ _).
  exact (int_add_0_r _).
Defined. (* data: its value is computed with *)

(** Coefficients of [|x|] become coefficients of [x]. *)
Lemma int_bezout_unsign (x y : Int) (a b g : Int)
  (p : a * int_of_nat (int_abs x) + b * int_of_nat (int_abs y) = g)
  : (a * int_abs_unit x) * x + (b * int_abs_unit y) * y = g.
Proof.
  refine (_ @ p). apply ap011.
  - exact ((int_mul_assoc a _ x)^ @ ap (int_mul a) (int_abs_unit_mul x)).
  - exact ((int_mul_assoc b _ y)^ @ ap (int_mul b) (int_abs_unit_mul y)).
Qed.

Definition int_bezout (x y : Int) : {a : Int & {b : Int & a * x + b * y = int_gcd x y}}.
Proof.
  destruct (nat_bezout (int_abs x) (int_abs y)) as [h | h].
  - destruct (int_of_nat_bezout _ _ _ h) as [a [b p]].
    exact (_; _; int_bezout_unsign x y a b _ p).
  - destruct (int_of_nat_bezout _ _ _ h) as [a [b p]].
    exact (_; _; int_bezout_unsign x y b a _ (int_add_comm _ _ @ p)).
Defined. (* data: its value is computed with *)

Example int_bezout_check : let w := int_bezout 12%int (- 18%int) in
  (w.1, w.2.1) = (35%int, 23%int) := idpath.

(** * 2. Coprimality *)

Definition int_coprime (x y : Int) : Type := int_gcd x y = 1.

Example int_coprime_4_9 : int_coprime 4%int 9%int := idpath.

Definition int_coprime_comm (x y : Int) (c : int_coprime x y) : int_coprime y x
  := int_gcd_comm y x @ c.

Lemma int_coprime_iff_bezout (x y : Int)
  : int_coprime x y <-> merely {a : Int & {b : Int & a * x + b * y = 1}}.
Proof.
  split.
  - intro c. exact (tr (transport (fun g => {a : Int & {b : Int & a * x + b * y = g}}) c
                          (int_bezout x y))).
  - intro h. strip_truncations. destruct h as [a [b p]].
    pose (d := transport (multiples_of (int_gcd x y)) p
                 (multiples_of_plus _ _ _ (multiples_of_mult_l _ _ a (int_gcd_divides_l x y))
                    (multiples_of_mult_l _ _ b (int_gcd_divides_r x y)))).
    change (int_of_nat (nat_gcd (int_abs x) (int_abs y)) = int_of_nat 1%nat). apply (ap int_of_nat).
    exact (nat_divides_antisym _ _ (fst (multiples_of_nat_iff _ 1) d) (nat_divides_one_l _)).
Qed.

(** * 3. Gauss's lemma and products of coprime divisors *)

(** [z] is the combination [(a x + b y) z] of a coprime pair. *)
Definition int_coprime_expand (x y z : Int) (c : int_coprime x y)
  : {a : Int & {b : Int & (a * x) * z + (b * y) * z = z}}.
Proof.
  destruct (int_bezout x y) as [a [b e]].
  exact (a; b; (int_dist_r _ _ z)^ @ ap (fun g => g * z) (e @ c) @ int_mul_1_l z).
Defined. (* data: its value is computed with *)

Theorem int_gauss (x y z : Int) (c : int_coprime x y) (p : multiples_of x (y * z))
  : multiples_of x z.
Proof.
  destruct (int_coprime_expand x y z c) as [a [b e]].
  refine (transport (multiples_of x) e (multiples_of_plus _ _ _ _ _)).
  - exact (multiples_of_mult_r _ _ z (multiples_of_mult_self_l x a)).
  - exact (transport (multiples_of x) (int_mul_assoc b y z) (multiples_of_mult_l _ _ b p)).
Qed.

Theorem int_coprime_mult_divides (x y z : Int) (c : int_coprime x y)
  (p : multiples_of x z) (q : multiples_of y z) : multiples_of (x * y) z.
Proof.
  destruct (int_coprime_expand x y z c) as [a [b e]].
  strip_truncations. destruct p as [v pv], q as [w qw].
  refine (transport (multiples_of (x * y)) e (tr (a * w + b * v; _))).
  refine (_ @ ap011 (fun u u' => (a * x) * u + (b * y) * u') qw pv). cring_paths.
Qed.
