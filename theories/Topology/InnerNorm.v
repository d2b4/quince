(** The norm and the metric of a real inner product space. For an
    inner product [ip] on [V], the norm of [v] is
    [inner_norm ip v = sqrt (ip v v)], the one non-negative real whose
    square is [ip v v]. It vanishes only at zero, ignores signs, scales
    by the absolute value of a scalar, bounds the inner product,
    [|ip u v| ≤ ‖u‖ ‖v‖] (Cauchy-Schwarz with norms), and satisfies the
    triangle inequality, so also the norm of a finite sum is at most
    the sum of the norms. The distance [inner_dist ip u v = ‖u - v‖] is
    then a metric ([IsMetric]), which gives every inner product space
    section 12's metric topology; on the reals it is [Rdist].

    Original over InnerProduct and Metric, as section 11's
    EuclideanNorm does for [R]ⁿ; the statements are the textbook ones
    (Kreyszig, Introductory Functional Analysis with Applications,
    section 3.1), with Mathlib's [norm_smul], [abs_real_inner_le_norm],
    [norm_add_le] and [dist_eq_norm] read for the statement shapes.

    Contents:
    1. The norm
    2. Scalars, signs and the inner product
    3. The triangle inequality
    4. The induced metric
    5. The reals

    Layer: Topology.
    Dependencies: Metric; LinearAlgebra InnerProduct; Analysis Sqrt; Algebra Module;
    Combinatorics ListSum; Reals Axioms, Ring, Order, Inequalities, Abs,
    AbsTriangle, Dist; Hierarchy Operations, Notations, Orders, Monoid,
    Ring, Field, OrderedRing, OrderedField, OrderedSquares; HoTT Basics,
    Types, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring Field OrderedRing
  OrderedField OrderedSquares.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs AbsTriangle Dist.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import Module.
From Quince.Analysis Require Import Sqrt.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import Metric.

Local Open Scope hierarchy_scope.

Lemma Rabs_square (x : R) : Rabs x * Rabs x = x * x.
Proof. exact ((Rabs_mult x x)^ @ Rabs_pos_eq _ (square_nonneg x)). Qed.

Section Norm.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsInnerProduct V ip}.

  (** * 1. The norm *)

  Definition inner_norm (v : V) : R := sqrt (ip v v).

  Lemma inner_norm_nonneg (v : V) : 0 ≤ inner_norm v.
  Proof. exact (sqrt_pos _). Qed.

  Lemma inner_norm_square (v : V) : inner_norm v * inner_norm v = ip v v.
  Proof. exact (sqrt_sqrt _ (inner_self_nonneg ip v)). Qed.

  (** The norm of [v] is the one non-negative [r] with [r r = ip v v]. *)
  Lemma inner_norm_unique (v : V) (r : R) (hr : 0 ≤ r) (e : r * r = ip v v)
    : inner_norm v = r.
  Proof. exact (square_inj_nonneg _ _ (inner_norm_nonneg v) hr (inner_norm_square v @ e^)). Qed.

  Lemma inner_norm_zero : inner_norm 0 = 0.
  Proof.
    apply inner_norm_unique; [exact (Rle_refl 0) |].
    refine (_ @ (inner_zero_l ip 0)^). ring_paths.
  Qed.

  Lemma inner_norm_zero_eq (v : V) (e : inner_norm v = 0) : v = 0.
  Proof.
    apply (inner_self_zero ip).
    refine ((inner_norm_square v)^ @ ap (fun w => w * w) e @ _). ring_paths.
  Qed.

  (** * 2. Scalars, signs and the inner product *)

  Lemma inner_norm_scalar (c : R) (v : V) : inner_norm (scalar c v) = Rabs c * inner_norm v.
  Proof.
    apply inner_norm_unique; [exact (Rmult_le_pos _ _ (Rabs_pos c) (inner_norm_nonneg v)) |].
    rewrite (inner_scalar_l ip), (inner_scalar_r ip), <- (inner_norm_square v).
    refine (_ @ ap (fun t => t * (inner_norm v * inner_norm v)) (Rabs_square c) @ _);
      ring_paths.
  Qed.

  Lemma inner_norm_neg (v : V) : inner_norm (- v) = inner_norm v.
  Proof.
    unfold inner_norm. apply ap.
    rewrite (inner_neg_l ip), (inner_neg_r ip). ring_paths.
  Qed.

  Theorem inner_abs_le_norm (u v : V) : Rabs (ip u v) ≤ inner_norm u * inner_norm v.
  Proof.
    apply le_of_square_le;
      [exact (Rmult_le_pos _ _ (inner_norm_nonneg u) (inner_norm_nonneg v)) |].
    refine (Rle_rewrite_l (Rabs_square _)^ (Rle_rewrite_r _ (inner_cauchy_schwarz ip u v))).
    rewrite <- (inner_norm_square u), <- (inner_norm_square v). ring_paths.
  Qed.

  Corollary inner_le_norm (u v : V) : ip u v ≤ inner_norm u * inner_norm v.
  Proof. exact (Rle_trans _ _ _ (Rle_abs _) (inner_abs_le_norm u v)). Qed.

  (** * 3. The triangle inequality *)

  Theorem inner_norm_triangle (u v : V) : inner_norm (u + v) ≤ inner_norm u + inner_norm v.
  Proof.
    apply le_of_square_le;
      [exact (Rplus_le_0_compat _ _ (inner_norm_nonneg u) (inner_norm_nonneg v)) |].
    rewrite inner_norm_square, (inner_plus_l ip), !(inner_plus_r ip), (inner_sym ip v u).
    pose proof (inner_le_norm u v) as h.
    refine (Rle_rewrite_r (_ : (inner_norm u * inner_norm u + inner_norm u * inner_norm v)
                               + (inner_norm u * inner_norm v + inner_norm v * inner_norm v) = _)
              _).
    - ring_paths.
    - rewrite (inner_norm_square u), (inner_norm_square v).
      exact (Rplus_le_compat _ _ _ _ (Rplus_le_compat_l _ _ _ h) (Rplus_le_compat_r _ _ _ h)).
  Qed.

  Lemma inner_norm_sum_fin (k : nat) (f : Fin k -> V)
    : inner_norm (sum_fin k f) ≤ sum_fin k (fun j => inner_norm (f j)).
  Proof.
    induction k as [| k IH].
    - exact (Rle_rewrite_l inner_norm_zero^ (Rle_refl 0)).
    - exact (Rle_trans _ _ _ (inner_norm_triangle _ _)
               (Rplus_le_compat _ _ _ _ (IH (fun j => f (inl j))) (Rle_refl _))).
  Qed.

  (** * 4. The induced metric *)

  Definition inner_dist (u v : V) : R := inner_norm (u - v).

  Lemma minus_cancel (u v : V) (e : u - v = 0) : u = v.
  Proof.
    refine ((group_inv_inv (op := plus) u)^ @ ap neg _ @ group_inv_inv (op := plus) v).
    exact (group_inv_unique (op := plus) u (- v) e)^.
  Qed.

  Lemma minus_sym (u v : V) : - (v - u) = u - v.
  Proof.
    refine (group_inv_op (op := plus) v (- u) @ _).
    exact (ap (fun w => w + - v) (group_inv_inv (op := plus) u)).
  Qed.

  Lemma minus_split (u v w : V) : (u - v) + (v - w) = u - w.
  Proof.
    refine ((sg_assoc (op := plus) _ _ _)^ @ ap (plus u) _).
    refine (sg_assoc (op := plus) _ _ _ @ _).
    exact (ap (fun x => x + - w) (group_inv_l (op := plus) v) @ monoid_unit_l (op := plus) _).
  Qed.

  Global Instance ismetric_inner_dist : IsMetric inner_dist.
  Proof.
    split.
    - intro u. exact (ap inner_norm (group_inv_r (op := plus) u) @ inner_norm_zero).
    - intros u v e. exact (minus_cancel u v (inner_norm_zero_eq _ e)).
    - intros u v. unfold inner_dist. exact (ap inner_norm (minus_sym u v)^ @ inner_norm_neg _).
    - intros u v w. unfold inner_dist. rewrite <- (minus_split u v w).
      exact (inner_norm_triangle _ _).
  Qed.

End Norm.

(** * 5. The reals

    Under multiplication the norm of [x] is [|x|], so the induced
    metric is [Rdist]. *)

Lemma inner_norm_R (x : R) : inner_norm (V := R) mult x = Rabs x.
Proof.
  pose proof (isinnerproduct_self (F := R)).
  apply (inner_norm_unique (V := R) mult x); [exact (Rabs_pos x) |].
  exact (Rabs_square x).
Qed.

Example inner_dist_R (x y : R) : inner_dist (V := R) mult x y = Rdist x y
  := inner_norm_R (x - y).
