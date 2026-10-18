(** Divisibility in a commutative ring. [a] divides [x] when [x] is a
    multiple [r * a], which is the predicate [multiples_of a x] of the
    principal ideal in IdealGenerated.v; this file adds no second
    definition. Divisibility is reflexive and transitive, every element
    divides zero and is divided by one, the divisors of an element divide
    its multiples, sums, negatives and differences, and divisibility is
    unchanged by negating the divisor and preserved by ring
    homomorphisms. Only zero is divisible by zero.

    Original, with Rocq Stdlib ZArith.Znumtheory ([Zdivide_refl],
    [Zdivide_trans], [Zdivide_0], [Zdivide_1], [Zdivide_mult_l],
    [Zdivide_plus_r], [Zdivide_opp_l], [Zdivide_0_l], rocq-stdlib
    9.1.0) as the statement list only, generalised from the integers
    to a commutative ring.

    Contents:
    1. Reflexivity, transitivity, zero and one
    2. Multiples, sums and negatives
    3. Homomorphisms and the zero divisor

    Layer: Algebra.
    Dependencies: Subgroup, Ideal, IdealGenerated, RingHom, CRingTactic;
    Numbers Int (the examples); Hierarchy Operations, Notations, Monoid,
    Ring; HoTT Basics, Types, Truncations, Spaces.Int.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Numbers Require Import Int.
From Quince.Algebra Require Import Subgroup Ideal IdealGenerated RingHom CRingTactic.

Local Open Scope hierarchy_scope.

Section Divisibility.

  Context {A : Type} `{IsCommutativeRing A}.

  (** * 1. Reflexivity, transitivity, zero and one *)

  Definition multiples_of_refl (a : A) : multiples_of a a := multiples_of_self a.

  Lemma multiples_of_trans (a b c : A)
    : multiples_of a b -> multiples_of b c -> multiples_of a c.
  Proof.
    intros p q. strip_truncations. destruct p as [r p], q as [s q].
    refine (tr (s * r; _)). rewrite <- q, <- p. cring_paths.
  Defined.

  Definition multiples_of_zero_r (a : A) : multiples_of a 0
    := tr (0; ring_mult_0_l a).

  Definition multiples_of_one_l (x : A) : multiples_of 1 x
    := tr (x; monoid_unit_r x).

  (** * 2. Multiples, sums and negatives *)

  Definition multiples_of_mult_l (a x r : A) : multiples_of a x -> multiples_of a (r * x)
    := ideal_mult_l (multiples_of a) r x.

  Definition multiples_of_mult_r (a x r : A) : multiples_of a x -> multiples_of a (x * r)
    := ideal_mult_r (multiples_of a) x r.

  Definition multiples_of_mult_self_l (a r : A) : multiples_of a (r * a)
    := tr (r; idpath).

  Lemma multiples_of_mult_self_r (a r : A) : multiples_of a (a * r).
  Proof. exact (tr (r; cring_mult_comm r a)). Defined.

  Lemma multiples_of_mult_both (a x r : A)
    : multiples_of a x -> multiples_of (a * r) (x * r).
  Proof.
    intro p. strip_truncations. destruct p as [s p].
    refine (tr (s; _)). rewrite <- p. cring_paths.
  Defined.

  Definition multiples_of_plus (a x y : A)
    : multiples_of a x -> multiples_of a y -> multiples_of a (x + y)
    := subgroup_op (multiples_of a) x y.

  Definition multiples_of_neg (a x : A) : multiples_of a x -> multiples_of a (- x)
    := subgroup_inv (multiples_of a) x.

  Definition multiples_of_minus (a x y : A)
    (p : multiples_of a x) (q : multiples_of a y) : multiples_of a (x - y)
    := multiples_of_plus a x (- y) p (multiples_of_neg a y q).

  Lemma multiples_of_neg_iff (a x : A) : multiples_of a (- x) <-> multiples_of a x.
  Proof.
    split; [| exact (multiples_of_neg a x)].
    intro p. exact (transport (multiples_of a) (ring_neg_neg x) (multiples_of_neg a _ p)).
  Defined.

  (** A divisor of [x] and of [x + y] divides [y]. *)
  Lemma multiples_of_plus_cancel_l (a x y : A)
    : multiples_of a x -> multiples_of a (x + y) -> multiples_of a y.
  Proof.
    intros p q. refine (transport (multiples_of a) _ (multiples_of_minus a _ x q p)).
    cring_paths.
  Defined.

  Lemma multiples_of_neg_l (a x : A) : multiples_of (- a) x <-> multiples_of a x.
  Proof.
    split; intro p; strip_truncations; destruct p as [r p];
      refine (tr (- r; _)); rewrite <- p; cring_paths.
  Defined.

  (** * 3. Homomorphisms and the zero divisor *)

  Lemma multiples_of_zero_l (x : A) : multiples_of 0 x -> x = 0.
  Proof.
    intro p. strip_truncations. destruct p as [r p]. exact (p^ @ ring_mult_0_r r).
  Qed.

End Divisibility.

Lemma multiples_of_ringhom {A B : Type} `{IsCommutativeRing A} `{IsCommutativeRing B}
  (f : A -> B) `{!IsRingHom f} (a x : A)
  : multiples_of a x -> multiples_of (f a) (f x).
Proof.
  intro p. strip_truncations. destruct p as [r p].
  exact (tr (f r; (ringhom_mult f r a)^ @ ap f p)).
Defined.

Example multiples_of_int_3_12 : multiples_of 3%int 12%int := tr (4%int; idpath).

Example multiples_of_int_neg : multiples_of (- 3%int) 12%int
  := snd (multiples_of_neg_l _ _) multiples_of_int_3_12.
