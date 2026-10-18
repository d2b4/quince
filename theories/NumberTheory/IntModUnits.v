(** The units of the integers modulo [n] are the residues coprime to
    [n]: the class of [x] has an inverse exactly when [gcd x n = 1]. An
    inverse comes from Bézout's identity [a x + b n = 1], as the class of
    [a]; conversely [a x ≡ 1] gives such an identity. Inverses in a
    commutative ring are unique, so the inverse is a function of the
    class.

    Original, with Mathlib [ZMod] ([ZMod.unitOfCoprime],
    [ZMod.isUnit_iff_coprime]) and Rocq Stdlib ZArith.Znumtheory
    ([rel_prime_bezout], [bezout_rel_prime]) as the statement list only.

    Contents:
    1. Inverses in a commutative ring are unique
    2. Units and coprimality

    Layer: NumberTheory.
    Dependencies: IntGcd, IntBezout, IntMod; Algebra IdealGenerated,
    QuotientRing, Divisibility, CRingTactic; Numbers Int; Hierarchy Operations,
    Notations, Monoid, Ring; HoTT Basics, Types, Truncations,
    Spaces.Int.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Numbers Require Import Int.
From Quince.Algebra Require Import IdealGenerated QuotientRing Divisibility CRingTactic.
From Quince.NumberTheory Require Import IntGcd IntBezout IntMod.

Local Open Scope hierarchy_scope.

(** * 1. Inverses in a commutative ring are unique *)

Lemma cring_inverse_unique {A : Type} `{IsCommutativeRing A} (x u v : A)
  (p : u * x = 1) (q : v * x = 1) : u = v.
Proof.
  refine ((monoid_unit_r (op := mult) u)^ @ ap (mult u) q^ @ _).
  refine (_ @ ap (fun w => w * v) p @ monoid_unit_l (op := mult) v).
  cring_paths.
Qed.

(** * 2. Units and coprimality *)

Section Units.

  Context (n : Int).

  Definition zmod_bezout_inverse (x a b : Int) (e : a * x + b * n = 1)
    : zmod_class n a * zmod_class n x = 1.
  Proof.
    apply (snd (zmod_path_iff n _ _)).
    refine (transport (multiples_of n) _ (multiples_of_neg n _ (multiples_of_mult_self_l n b))).
    rewrite <- e. cring_paths.
  Defined.

  Theorem zmod_unit_iff_coprime (x : Int)
    : {u : zmod n & u * zmod_class n x = 1} <-> int_coprime x n.
  Proof.
    split.
    - intros [u p]. apply (snd (int_coprime_iff_bezout x n)).
      pose proof (zmod_class_surj n u) as hu.
      strip_truncations. destruct hu as [a pa]. destruct pa.
      pose proof (fst (zmod_path_iff n _ _) p) as d. strip_truncations. destruct d as [k d].
      refine (tr (a; - k; _)).
      refine (_ @ ap (fun w => (a * x) - w) d @ _); cring_paths.
    - intro c. destruct (int_bezout x n) as [a [b e]].
      exact (zmod_class n a; zmod_bezout_inverse x a b (e @ c)).
  Qed.

End Units.

Example zmod_unit_3_mod_7 : zmod_class 7%int 5%int * zmod_class 7%int 3%int = 1
  := zmod_bezout_inverse 7%int 3%int 5%int (- 2%int) idpath.
