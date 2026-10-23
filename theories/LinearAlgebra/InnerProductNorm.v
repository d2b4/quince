(** The norm of an inner product over an ordered field. Given a square
    root on the non-negative elements of an ordered field [F] and an
    inner product [ip] on [V] (InnerProduct's [IsInnerProduct]), the
    norm of [v] is [ip_norm sqrt ip v = sqrt (ip v v)], the one
    non-negative element whose square is [ip v v]. It vanishes only at
    zero, ignores signs, scales by non-negative scalars, bounds the inner
    product, [ip u v ≤ ‖u‖ ‖v‖] (Cauchy-Schwarz with norms), and satisfies
    the triangle inequality, so also the norm of a finite sum is at most
    the sum of the norms. The square root is a section hypothesis, not an
    axiom: the axiomatic reals get one from Analysis/Sqrt.v, a layer this
    one does not import. The Euclidean norm on [F]ⁿ is the instance at
    the dot product (EuclideanNorm), and a real inner product space's
    norm and metric are the instance at the reals' square root (section
    12's Topology/InnerNorm).

    Original over InnerProduct; the statements are the textbook ones
    (Kreyszig, Introductory Functional Analysis with Applications,
    section 3.1), with Mathlib's [norm_smul], [real_inner_le_norm] and
    [norm_add_le] read for the statement shapes. Until 2026-10-22 the
    norm was developed twice, over the reals in Topology/InnerNorm and
    at the dot product in EuclideanNorm.

    Contents:
    1. The norm
    2. Signs, scalars and the inner product
    3. The triangle inequality

    Layer: LinearAlgebra.
    Dependencies: InnerProduct; Algebra Module, CRingTactic; Combinatorics
    ListSum; Hierarchy Operations, Notations, Orders, Monoid, Ring, Field,
    OrderedRing, OrderedField, OrderedSquares; HoTT Basics, Types,
    Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring Field OrderedRing
  OrderedField OrderedSquares.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import Module CRingTactic.
From Quince.LinearAlgebra Require Import InnerProduct.

Local Open Scope hierarchy_scope.

(** * 1. The norm *)

Definition ip_norm {F V : Type} (sqrt : F -> F) (ip : V -> V -> F) (v : V) : F
  := sqrt (ip v v).

Section Norm.

  Context {F : Type} `{IsOrderedField F} (sqrt : F -> F)
    (sqrt_nonneg : forall x, 0 ≤ sqrt x) (sqrt_square : forall x, 0 ≤ x -> sqrt x * sqrt x = x)
    {V : Type} `{Plus V, Zero V, Neg V, Scalar F V} (ip : V -> V -> F) `{!IsInnerProduct V ip}.

  Local Notation norm := (ip_norm sqrt ip).

  Lemma ip_norm_nonneg (v : V) : 0 ≤ norm v.
  Proof. exact (sqrt_nonneg _). Qed.

  Lemma ip_norm_square (v : V) : norm v * norm v = ip v v.
  Proof. exact (sqrt_square _ (inner_self_nonneg ip v)). Qed.

  (** The norm of [v] is the one non-negative [r] with [r r = ip v v]. *)
  Lemma ip_norm_unique (v : V) (r : F) (hr : 0 ≤ r) (e : r * r = ip v v) : norm v = r.
  Proof. exact (square_inj_nonneg _ _ (ip_norm_nonneg v) hr (ip_norm_square v @ e^)). Qed.

  Lemma ip_norm_zero : norm 0 = 0.
  Proof.
    apply ip_norm_unique; [exact (reflexivity 0) |].
    exact (ring_mult_0_l 0 @ (inner_zero_l ip 0)^).
  Qed.

  Lemma ip_norm_zero_eq (v : V) (e : norm v = 0) : v = 0.
  Proof.
    apply (inner_self_zero ip).
    exact ((ip_norm_square v)^ @ ap (fun w => w * w) e @ ring_mult_0_l 0).
  Qed.

  (** * 2. Signs, scalars and the inner product *)

  Lemma ip_norm_neg (v : V) : norm (- v) = norm v.
  Proof.
    unfold ip_norm. apply ap.
    rewrite (inner_neg_l ip), (inner_neg_r ip). cring_paths.
  Qed.

  Lemma ip_norm_scalar_nonneg (c : F) (hc : 0 ≤ c) (v : V) : norm (scalar c v) = c * norm v.
  Proof.
    apply ip_norm_unique; [exact (ordered_ring_mult_nonneg _ _ hc (ip_norm_nonneg v)) |].
    rewrite (inner_scalar_l ip), (inner_scalar_r ip), <- (ip_norm_square v). cring_paths.
  Qed.

  Theorem inner_le_ip_norm (u v : V) : ip u v ≤ norm u * norm v.
  Proof.
    apply le_of_square_le;
      [exact (ordered_ring_mult_nonneg _ _ (ip_norm_nonneg u) (ip_norm_nonneg v)) |].
    refine (transport (fun w => ip u v * ip u v ≤ w) (_ : ip u u * ip v v = _)
              (inner_cauchy_schwarz ip u v)).
    rewrite <- (ip_norm_square u), <- (ip_norm_square v). cring_paths.
  Qed.

  (** * 3. The triangle inequality *)

  Theorem ip_norm_triangle (u v : V) : norm (u + v) ≤ norm u + norm v.
  Proof.
    apply le_of_square_le;
      [exact (ordered_ring_plus_nonneg _ _ (ip_norm_nonneg u) (ip_norm_nonneg v)) |].
    rewrite ip_norm_square, (inner_plus_l ip), !(inner_plus_r ip), (inner_sym ip v u).
    pose proof (inner_le_ip_norm u v) as h.
    refine (transport (fun w => ip u u + ip u v + (ip u v + ip v v) ≤ w)
              (_ : (norm u * norm u + norm u * norm v)
                                             + (norm u * norm v + norm v * norm v) = _) _).
    - cring_paths.
    - rewrite (ip_norm_square u), (ip_norm_square v).
      exact (ordered_ring_plus_le _ _ _ _ (ordered_ring_plus_le_l _ _ _ h)
               (ordered_ring_plus_le_r _ _ _ h)).
  Qed.

  Lemma ip_norm_sum_fin (k : nat) (f : Fin k -> V)
    : norm (sum_fin k f) ≤ sum_fin k (fun j => norm (f j)).
  Proof.
    induction k as [| k IH].
    - exact (transport (fun w => w ≤ 0) ip_norm_zero^ (reflexivity 0)).
    - exact (transitivity (ip_norm_triangle _ _)
               (ordered_ring_plus_le _ _ _ _ (IH (fun j => f (inl j))) (reflexivity _))).
  Qed.

End Norm.

(** A field is an inner product space over itself by multiplication, so
    the norm of [x] is the square root of [x x]. *)
Example ip_norm_self {F : Type} `{IsOrderedField F} (sqrt : F -> F) (x : F)
  : ip_norm sqrt mult x = sqrt (x * x) := idpath.
