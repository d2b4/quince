(** The Chinese remainder theorem on the integers, as congruences. For
    coprime [m] and [n], with [u m + v n = 1], the integer
    [a v n + b u m] is congruent to [a] modulo [m] and to [b] modulo
    [n], and any two such integers are congruent modulo [m n]. The ideals
    of multiples of [m] and of [n] are coprime in the sense of section
    9, so its Chinese remainder theorem applies to them; the two
    congruences are its combination lemma read in [zmod].

    Original, section 9's ChineseRemainder specialised, with Rocq Stdlib
    ZArith.Znumtheory and Mathlib [Int.chineseRemainder] as the
    statement list only.

    Contents:
    1. Coprime ideals of multiples
    2. Existence
    3. Uniqueness modulo the product

    Layer: NumberTheory.
    Dependencies: IntBezout, IntMod; Algebra Ideal, IdealGenerated,
    ChineseRemainder, Divisibility, CRingTactic; Numbers Int; Hierarchy
    Operations, Notations, Monoid, Ring; HoTT Basics, Types,
    Truncations, Spaces.Int.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Numbers Require Import Int.
From Quince.Algebra Require Import Ideal IdealGenerated ChineseRemainder Divisibility CRingTactic.
From Quince.NumberTheory Require Import IntBezout IntMod.

Local Open Scope hierarchy_scope.

Section CRT.

  Context (m n : Int) (c : int_coprime m n).

  (** * 1. Coprime ideals of multiples *)

  Lemma int_ideal_coprime : ideal_coprime (multiples_of m) (multiples_of n).
  Proof.
    destruct (int_bezout m n) as [u [v e]].
    exact (tr (u * m; v * n; (multiples_of_mult_self_l m u, multiples_of_mult_self_l n v, e @ c))).
  Qed.

  (** * 2. Existence *)

  Definition int_crt_solution (a b : Int) : Int
    := let u := (int_bezout m n).1 in let v := (int_bezout m n).2.1 in a * v * n + b * u * m.

  (** Section 9's combination lemma at the ideals of multiples of [m] and
      [n], with Bezout coefficients [u] and [v]. *)
  Lemma int_crt_combine (u v a b : Int) (e : u * m + v * n = 1)
    : crt_map (multiples_of m) (multiples_of n) (b * (u * m) + a * (v * n))
      = (zmod_class m a, zmod_class n b).
  Proof.
    exact (crt_map_combine _ _ _ _ (multiples_of_mult_self_l m u)
             (multiples_of_mult_self_l n v) e a b).
  Qed.

  Lemma int_crt_solution_l (a b : Int) : multiples_of m (int_crt_solution a b - a).
  Proof.
    unfold int_crt_solution. destruct (int_bezout m n) as [u [v e]]. cbn.
    refine (transport (multiples_of m) _
              (fst (zmod_path_iff m _ _) (ap fst (int_crt_combine u v a b (e @ c))))).
    cring_paths.
  Qed.

  Lemma int_crt_solution_r (a b : Int) : multiples_of n (int_crt_solution a b - b).
  Proof.
    unfold int_crt_solution. destruct (int_bezout m n) as [u [v e]]. cbn.
    refine (transport (multiples_of n) _
              (fst (zmod_path_iff n _ _) (ap snd (int_crt_combine u v a b (e @ c))))).
    cring_paths.
  Qed.

  Theorem int_chinese_remainder (a b : Int)
    : {x : Int & (multiples_of m (x - a) * multiples_of n (x - b))%type}.
  Proof. exact (int_crt_solution a b; (int_crt_solution_l a b, int_crt_solution_r a b)). Defined.

  (** * 3. Uniqueness modulo the product *)

  Theorem int_chinese_remainder_unique (a b x y : Int)
    (px : multiples_of m (x - a)) (qx : multiples_of n (x - b))
    (py : multiples_of m (y - a)) (qy : multiples_of n (y - b))
    : multiples_of (m * n) (x - y).
  Proof.
    apply (int_coprime_mult_divides m n _ c).
    - refine (transport (multiples_of m) _ (multiples_of_minus m _ _ px py)). cring_paths.
    - refine (transport (multiples_of n) _ (multiples_of_minus n _ _ qx qy)). cring_paths.
  Qed.

End CRT.

Example int_crt_solution_3_5 : int_crt_solution 3%int 5%int 2%int 3%int = 338%int := idpath.
