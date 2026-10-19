(** Real inner product spaces. An inner product on a left module [V]
    over the reals is a map [ip : V -> V -> R] ([IsInnerProduct V ip])
    that is symmetric, additive and homogeneous in its first argument,
    non-negative on the diagonal, and zero on the diagonal only at
    zero. It is then linear in its second argument as well, vanishes
    against zero and turns negatives into negatives, and satisfies the
    Cauchy-Schwarz inequality in squared form,
    [ip u v · ip u v ≤ ip u u · ip v v]: the non-negativity of
    [ip w w] at [w = (ip v v) u - (ip u v) v] is [ip v v] times the
    difference of the two sides. The reals are an inner product space
    over themselves by multiplication.

    Original over section 9's Module, as section 11's DotProduct and
    EuclideanNorm do for [R]ⁿ; the statements are the textbook ones
    (Kreyszig, Introductory Functional Analysis with Applications,
    sections 3.1 and 3.2), with Mathlib's [InnerProductSpace],
    [real_inner_comm], [inner_add_left], [real_inner_smul_left] and
    [real_inner_mul_inner_self_le] read for the statement shapes.
    FormalML's CertRL/LM/hilbert covers the same ground but is LGPL-3
    (from the Elfic library), a license Quince does not admit, so it
    was not used.

    Contents:
    1. Inner products
    2. Linearity in the second argument
    3. Cauchy-Schwarz
    4. The reals

    Layer: Topology.
    Dependencies: Algebra Module; Reals Axioms, Ring, Order, Inequalities; Hierarchy
    Operations, Notations, Orders, Monoid, Ring, Field, OrderedRing,
    OrderedField, OrderedSquares; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring Field OrderedRing
  OrderedField OrderedSquares.
From Quince.Reals Require Import Axioms Ring Order Inequalities.
From Quince.Algebra Require Import Module.

Local Open Scope hierarchy_scope.

(** * 1. Inner products

    A module carries many inner products, so the inner product is an
    explicit argument, as the distance of a metric is. *)

Class IsInnerProduct (V : Type) `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R) := {
  inner_module :: IsLeftModule R V ;
  inner_sym : forall u v : V, ip u v = ip v u ;
  inner_plus_l : forall u v w : V, ip (u + v) w = ip u w + ip v w ;
  inner_scalar_l : forall (r : R) (u v : V), ip (scalar r u) v = r * ip u v ;
  inner_self_nonneg : forall v : V, 0 ≤ ip v v ;
  inner_self_zero : forall v : V, ip v v = 0 -> v = 0 }.

Arguments inner_sym {V _ _ _ _} ip {_} u v.
Arguments inner_plus_l {V _ _ _ _} ip {_} u v w.
Arguments inner_scalar_l {V _ _ _ _} ip {_} r u v.
Arguments inner_self_nonneg {V _ _ _ _} ip {_} v.
Arguments inner_self_zero {V _ _ _ _} ip {_} v _.

Section Inner.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsInnerProduct V ip}.

  (** * 2. Linearity in the second argument *)

  Lemma inner_plus_r (u v w : V) : ip u (v + w) = ip u v + ip u w.
  Proof.
    rewrite (inner_sym ip u), (inner_plus_l ip), (inner_sym ip v), (inner_sym ip w).
    reflexivity.
  Qed.

  Lemma inner_scalar_r (r : R) (u v : V) : ip u (scalar r v) = r * ip u v.
  Proof. rewrite (inner_sym ip u), (inner_scalar_l ip), (inner_sym ip v). reflexivity. Qed.

  Lemma inner_zero_l (v : V) : ip 0 v = 0.
  Proof.
    refine (ap (fun w => ip w v) (scalar_zero_l (R := R) 0)^ @ inner_scalar_l ip 0 0 v @ _).
    ring_paths.
  Qed.

  Lemma inner_zero_r (u : V) : ip u 0 = 0.
  Proof. exact (inner_sym ip u 0 @ inner_zero_l u). Qed.

  Lemma inner_neg_l (u v : V) : ip (- u) v = - ip u v.
  Proof.
    refine (ap (fun w => ip w v) (ap neg (scalar_one u)^ @ (scalar_neg_l (R := R) one u)^)
              @ inner_scalar_l ip (- one) u v @ _).
    ring_paths.
  Qed.

  Lemma inner_neg_r (u v : V) : ip u (- v) = - ip u v.
  Proof. rewrite (inner_sym ip u), inner_neg_l, (inner_sym ip v). reflexivity. Qed.

  (** * 3. Cauchy-Schwarz *)

  Lemma inner_combination_self (a c : R) (u v : V)
    : ip (scalar a u + scalar c v) (scalar a u + scalar c v)
      = a * a * ip u u + (a * c + a * c) * ip u v + c * c * ip v v.
  Proof.
    rewrite !(inner_plus_l ip), !inner_plus_r, !(inner_scalar_l ip), !inner_scalar_r,
      (inner_sym ip v u).
    ring_paths.
  Qed.

  Theorem inner_cauchy_schwarz (u v : V) : ip u v * ip u v ≤ ip u u * ip v v.
  Proof.
    pose proof (inner_self_nonneg ip (scalar (ip v v) u + scalar (- ip u v) v)) as h.
    rewrite inner_combination_self in h.
    destruct (ordered_field_trichotomy 0 (ip v v)) as [[l | e] | g].
    - refine (transport (fun w => _ ≤ w) (Rmult_comm _ _) (le_of_sub_nonneg _ _ _)).
      refine (nonneg_of_mult_pos_l (ip v v) _ l (transport (fun w => 0 ≤ w) _ h)).
      ring_paths.
    - rewrite (inner_self_zero ip v e^), (inner_zero_r u), (inner_zero_r 0).
      refine (Rle_rewrite_l (_ : 0 = 0 * 0) (Rle_rewrite_r (_ : 0 = ip u u * 0) (Rle_refl 0)));
        ring_paths.
    - elim (strict_ordered_ring_lt_not_le _ _ g (inner_self_nonneg ip v)).
  Qed.

End Inner.

(** * 4. The reals

    The reals are a module over themselves by multiplication, and
    multiplication is an inner product on them. *)

Definition isinnerproduct_R : IsInnerProduct R mult.
Proof.
  snapply Build_IsInnerProduct.
  - exact isleftmodule_self.
  - exact Rmult_comm.
  - intros u v w. ring_paths.
  - intros r u v. change (r * u * v = r * (u * v)). ring_paths.
  - exact square_nonneg.
  - exact square_zero.
Defined.

Example inner_cauchy_schwarz_R (x y : R) : x * y * (x * y) ≤ x * x * (y * y)
  := @inner_cauchy_schwarz R _ _ _ _ mult isinnerproduct_R x y.
