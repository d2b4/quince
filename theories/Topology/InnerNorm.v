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

    The norm is section 11's InnerProductNorm at Analysis/Sqrt's
    square root, which proves its facts over any ordered field; this
    file adds what needs the reals: the absolute value and the metric.
    Until 2026-10-22 it proved them all itself.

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

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid Group OrderedSquares CRingTactic.
From Quince.Reals Require Import Axioms Inequalities Abs AbsTriangle Dist.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import Module.
From Quince.Analysis Require Import Sqrt.
From Quince.LinearAlgebra Require Import InnerProduct InnerProductNorm.
From Quince.Topology Require Import Metric.

Local Open Scope hierarchy_scope.

Section Norm.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsInnerProduct V ip}.

  (** * 1. The norm *)

  Definition inner_norm `{lem : ExcludedMiddle} `{ua : Univalence} (v : V) : R := ip_norm sqrt ip v.

  Example inner_norm_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (v : V) : inner_norm v = sqrt (ip v v) := idpath.

  Lemma inner_norm_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} (v : V) : 0 ≤ inner_norm v.
  Proof. exact (ip_norm_nonneg sqrt sqrt_pos ip v). Qed.

  Lemma inner_norm_square `{lem : ExcludedMiddle} `{ua : Univalence}
      (v : V) : inner_norm v * inner_norm v = ip v v.
  Proof. exact (ip_norm_square sqrt sqrt_sqrt ip v). Qed.

  (** The norm of [v] is the one non-negative [r] with [r r = ip v v]. *)
  Lemma inner_norm_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      (v : V) (r : R) (hr : 0 ≤ r) (e : r * r = ip v v)
    : inner_norm v = r.
  Proof. exact (ip_norm_unique sqrt sqrt_pos sqrt_sqrt ip v r hr e). Qed.

  Lemma inner_norm_zero `{lem : ExcludedMiddle} `{ua : Univalence} : inner_norm 0 = 0.
  Proof. exact (ip_norm_zero sqrt sqrt_pos sqrt_sqrt ip). Qed.

  Lemma inner_norm_zero_eq `{lem : ExcludedMiddle} `{ua : Univalence}
      (v : V) (e : inner_norm v = 0) : v = 0.
  Proof. exact (ip_norm_zero_eq sqrt sqrt_sqrt ip v e). Qed.

  (** * 2. Scalars, signs and the inner product *)

  Lemma inner_norm_scalar `{lem : ExcludedMiddle} `{ua : Univalence}
      (c : R) (v : V) : inner_norm (scalar c v) = Rabs c * inner_norm v.
  Proof.
    apply inner_norm_unique; [exact (Rmult_le_pos _ _ (Rabs_pos c) (inner_norm_nonneg v)) |].
    rewrite (inner_scalar_l ip), (inner_scalar_r ip), <- (inner_norm_square v).
    refine (_ @ ap (fun t => t * (inner_norm v * inner_norm v)) (Rabs_square c) @ _);
      cring_paths.
  Qed.

  Lemma inner_norm_neg `{lem : ExcludedMiddle} `{ua : Univalence}
      (v : V) : inner_norm (- v) = inner_norm v.
  Proof. exact (ip_norm_neg sqrt ip v). Qed.

  Theorem inner_abs_le_norm `{lem : ExcludedMiddle} `{ua : Univalence}
      (u v : V) : Rabs (ip u v) ≤ inner_norm u * inner_norm v.
  Proof.
    apply le_of_square_le;
      [exact (Rmult_le_pos _ _ (inner_norm_nonneg u) (inner_norm_nonneg v)) |].
    refine (Rle_rewrite_l (Rabs_square _)^ (Rle_rewrite_r _ (inner_cauchy_schwarz ip u v))).
    rewrite <- (inner_norm_square u), <- (inner_norm_square v). cring_paths.
  Qed.

  Corollary inner_le_norm `{lem : ExcludedMiddle} `{ua : Univalence}
      (u v : V) : ip u v ≤ inner_norm u * inner_norm v.
  Proof. exact (inner_le_ip_norm sqrt sqrt_pos sqrt_sqrt ip u v). Qed.

  (** * 3. The triangle inequality *)

  Theorem inner_norm_triangle `{lem : ExcludedMiddle} `{ua : Univalence}
      (u v : V) : inner_norm (u + v) ≤ inner_norm u + inner_norm v.
  Proof. exact (ip_norm_triangle sqrt sqrt_pos sqrt_sqrt ip u v). Qed.

  Lemma inner_norm_sum_fin `{lem : ExcludedMiddle} `{ua : Univalence} (k : nat) (f : Fin k -> V)
    : inner_norm (sum_fin k f) ≤ sum_fin k (fun j => inner_norm (f j)).
  Proof. exact (ip_norm_sum_fin sqrt sqrt_pos sqrt_sqrt ip k f). Qed.

  (** * 4. The induced metric *)

  Definition inner_dist `{lem : ExcludedMiddle} `{ua : Univalence}
      (u v : V) : R := inner_norm (u - v).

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

  Global Instance ismetric_inner_dist `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsMetric inner_dist.
  Proof.
    split.
    - intro u. exact (ap inner_norm (group_inv_r (op := plus) u) @ inner_norm_zero).
    - intros u v e. exact (group_eq_of_op_inv (op := plus) u v (inner_norm_zero_eq _ e)).
    - intros u v. unfold inner_dist. exact (ap inner_norm (minus_sym u v)^ @ inner_norm_neg _).
    - intros u v w. unfold inner_dist. rewrite <- (minus_split u v w).
      exact (inner_norm_triangle _ _).
  Qed.

End Norm.

(** * 5. The reals

    Under multiplication the norm of [x] is [|x|], so the induced
    metric is [Rdist]. *)

Lemma inner_norm_R `{lem : ExcludedMiddle} `{ua : Univalence}
    (x : R) : inner_norm (V := R) mult x = Rabs x.
Proof.
  pose proof (isinnerproduct_self (F := R)).
  apply (inner_norm_unique (V := R) mult x); [exact (Rabs_pos x) |].
  exact (Rabs_square x).
Qed.

Example inner_dist_R `{lem : ExcludedMiddle} `{ua : Univalence}
    (x y : R) : inner_dist (V := R) mult x y = Rdist x y
  := inner_norm_R (x - y).
