(** Inner product spaces over an ordered field. An inner product on a
    left module [V] over an ordered field [F] is a map
    [ip : V -> V -> F] ([IsInnerProduct V ip]) that is symmetric,
    additive and homogeneous in its first argument, non-negative on the
    diagonal, and zero on the diagonal only at zero. It is then linear
    in its second argument as well, vanishes against zero and turns
    negatives into negatives, and satisfies the Cauchy-Schwarz
    inequality in squared form, [ip u v · ip u v ≤ ip u u · ip v v]:
    the non-negativity of [ip w w] at [w = (ip v v) u - (ip u v) v] is
    [ip v v] times the difference of the two sides. Every ordered field
    is an inner product space over itself by multiplication. The dot
    product on [F]ⁿ is the instance in EuclideanNorm; real inner
    product spaces, with their norm and metric, are section 12's.

    Original over section 9's Module; the statements are the textbook
    ones (Kreyszig, Introductory Functional Analysis with Applications,
    sections 3.1 and 3.2), with Mathlib's [InnerProductSpace],
    [real_inner_comm], [inner_add_left], [real_inner_smul_left] and
    [real_inner_mul_inner_self_le] read for the statement shapes.
    FormalML's CertRL/LM/hilbert covers the same ground but is LGPL-3
    (from the Elfic library), a license Quince does not admit, so it
    was not used. Until 2026-10-20 this file was Topology/InnerProduct,
    over the reals only.

    Contents:
    1. Inner products
    2. Linearity in the second argument
    3. Cauchy-Schwarz
    4. A field over itself

    Layer: LinearAlgebra.
    Dependencies: Algebra Module, CRingTactic; Hierarchy Operations,
    Notations, Orders, Monoid, Ring, Field, OrderedRing, OrderedField,
    OrderedSquares; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring Field OrderedRing
  OrderedField OrderedSquares.
From Quince.Algebra Require Import Module CRingTactic.

Local Open Scope hierarchy_scope.

(** * 1. Inner products

    A module carries many inner products, so the inner product is an
    explicit argument, as the distance of a metric is. The field is
    implicit, read off the type of [ip]. *)

Class IsInnerProduct {F : Type} (V : Type) `{Plus F, Mult F, Zero F, One F, Le F}
  `{Plus V, Zero V, Neg V, Scalar F V} (ip : V -> V -> F) := {
  inner_module :: IsLeftModule F V ;
  inner_sym : forall u v : V, ip u v = ip v u ;
  inner_plus_l : forall u v w : V, ip (u + v) w = ip u w + ip v w ;
  inner_scalar_l : forall (r : F) (u v : V), ip (scalar r u) v = r * ip u v ;
  inner_self_nonneg : forall v : V, 0 ≤ ip v v ;
  inner_self_zero : forall v : V, ip v v = 0 -> v = 0 }.

Arguments inner_sym {F V _ _ _ _ _ _ _ _ _} ip {_} u v.
Arguments inner_plus_l {F V _ _ _ _ _ _ _ _ _} ip {_} u v w.
Arguments inner_scalar_l {F V _ _ _ _ _ _ _ _ _} ip {_} r u v.
Arguments inner_self_nonneg {F V _ _ _ _ _ _ _ _ _} ip {_} v.
Arguments inner_self_zero {F V _ _ _ _ _ _ _ _ _} ip {_} v _.

Section Inner.

  Context {F : Type} `{IsOrderedField F} {V : Type} `{Plus V, Zero V, Neg V, Scalar F V}
    (ip : V -> V -> F) `{!IsInnerProduct V ip}.

  (** * 2. Linearity in the second argument *)

  Lemma inner_plus_r (u v w : V) : ip u (v + w) = ip u v + ip u w.
  Proof.
    rewrite (inner_sym ip u), (inner_plus_l ip), (inner_sym ip v), (inner_sym ip w).
    reflexivity.
  Qed.

  Lemma inner_scalar_r (r : F) (u v : V) : ip u (scalar r v) = r * ip u v.
  Proof. rewrite (inner_sym ip u), (inner_scalar_l ip), (inner_sym ip v). reflexivity. Qed.

  Lemma inner_zero_l (v : V) : ip 0 v = 0.
  Proof.
    refine (ap (fun w => ip w v) (scalar_zero_l (R := F) 0)^ @ inner_scalar_l ip 0 0 v @ _).
    exact (ring_mult_0_l _).
  Qed.

  Lemma inner_zero_r (u : V) : ip u 0 = 0.
  Proof. exact (inner_sym ip u 0 @ inner_zero_l u). Qed.

  Lemma inner_neg_l (u v : V) : ip (- u) v = - ip u v.
  Proof.
    refine (ap (fun w => ip w v) (ap neg (scalar_one u)^ @ (scalar_neg_l (R := F) one u)^)
              @ inner_scalar_l ip (- one) u v @ _).
    cring_paths.
  Qed.

  Lemma inner_neg_r (u v : V) : ip u (- v) = - ip u v.
  Proof. rewrite (inner_sym ip u), inner_neg_l, (inner_sym ip v). reflexivity. Qed.

  (** * 3. Cauchy-Schwarz *)

  Lemma inner_combination_self (a c : F) (u v : V)
    : ip (scalar a u + scalar c v) (scalar a u + scalar c v)
      = a * a * ip u u + (a * c + a * c) * ip u v + c * c * ip v v.
  Proof.
    rewrite !(inner_plus_l ip), !inner_plus_r, !(inner_scalar_l ip), !inner_scalar_r,
      (inner_sym ip v u).
    cring_paths.
  Qed.

  Theorem inner_cauchy_schwarz (u v : V) : ip u v * ip u v ≤ ip u u * ip v v.
  Proof.
    pose proof (inner_self_nonneg ip (scalar (ip v v) u + scalar (- ip u v) v)) as h.
    rewrite inner_combination_self in h.
    destruct (ordered_field_trichotomy 0 (ip v v)) as [[l | e] | g].
    - refine (transport (fun w => _ ≤ w) (cring_mult_comm _ _) (le_of_sub_nonneg _ _ _)).
      refine (nonneg_of_mult_pos_l (ip v v) _ l (transport (fun w => 0 ≤ w) _ h)).
      cring_paths.
    - rewrite (inner_self_zero ip v e^), (inner_zero_r u), (inner_zero_r 0).
      rewrite (ring_mult_0_r (A := F) 0), (ring_mult_0_r (A := F) (ip u u)).
      exact (reflexivity 0).
    - elim (strict_ordered_ring_lt_not_le _ _ g (inner_self_nonneg ip v)).
  Qed.

End Inner.

(** * 4. A field over itself

    An ordered field is a module over itself by multiplication, and
    multiplication is an inner product on it. *)

Definition isinnerproduct_self {F : Type} `{IsOrderedField F} : IsInnerProduct F mult.
Proof.
  snapply Build_IsInnerProduct.
  - exact isleftmodule_self.
  - exact cring_mult_comm.
  - intros u v w. exact (ring_distr_r u v w).
  - intros r u v. exact (sg_assoc (op := mult) r u v)^.
  - exact square_nonneg.
  - exact square_zero.
Defined.

Example inner_cauchy_schwarz_self {F : Type} `{IsOrderedField F} (x y : F)
  : x * y * (x * y) ≤ x * x * (y * y)
  := let _ := isinnerproduct_self (F := F) in inner_cauchy_schwarz mult x y.
