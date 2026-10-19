(** Continuous linear functionals on a real inner product space. A
    linear functional ([IsLinearFunctional f]) is additive and
    homogeneous; it is bounded ([IsBounded f]) when
    [|f v| ≤ c ‖v‖] for some [c ≥ 0]. A bounded linear functional is
    continuous, and a continuous one is bounded: continuity at [0]
    gives an [r] with [|f y| < 1] for [‖y‖ < r], and scaling [v] to
    norm [r / 2] gives [|f v| ≤ (2 / r) ‖v‖]. The kernel of a bounded
    linear functional is a closed subspace. Each [ip z] is a bounded
    linear functional, by Cauchy-Schwarz, and a vector is determined by
    its inner products ([inner_ext]).

    Original; the statements are the textbook ones (Kreyszig,
    Introductory Functional Analysis with Applications, sections 2.7
    and 2.8, theorem 2.7-9 and the kernel of 2.7-10), with Mathlib's
    [ContinuousLinearMap] and [LinearMap.continuous_of_bound] read for
    the shapes.

    Contents:
    1. Linear functionals
    2. Bounded functionals are continuous
    3. Continuous functionals are bounded
    4. The kernel is closed
    5. Inner products as functionals

    Layer: Topology.
    Dependencies: Space, FilterLimit, Metric, MetricLimit, RealMetric,
    Compact, InnerProduct, InnerNorm, Parallelogram; Algebra Module;
    Numbers Linarith; Reals Axioms, Ring, Order, Inequalities, Abs,
    AbsTriangle, Dist; Hierarchy Operations, Notations, Orders, Monoid,
    Ring, Field, OrderedRing, OrderedField, OrderedSquares,
    HPropLattice, Subsets; HoTT Basics, Types, Truncations.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring Field OrderedRing
  OrderedField OrderedSquares HPropLattice Subsets.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs AbsTriangle Dist.
From Quince.Algebra Require Import Module.
From Quince.Numbers Require Import Linarith.
From Quince.Topology Require Import Space FilterLimit Metric MetricLimit RealMetric Compact
  InnerProduct InnerNorm Parallelogram.

Local Open Scope hierarchy_scope.

(** Side conditions of [field_paths] from positivity hypotheses. *)
Ltac nonzero :=
  repeat split; first [apply Rlt_Req_neq'; assumption | exact (Rlt_Req_neq' _ Rlt_0_2)].

(** A small bound used twice below. *)
Lemma mult_lt_of_lt_div (c a d : R) (hc : 0 ≤ c) (ha : 0 < a) (hd : d < a / (c + 1))
  : c * d < a.
Proof.
  assert (h1 : 0 < c + 1) by linarith.
  pose proof (Rmult_le_compat_l _ _ _ hc (Rlt_le_incl _ _ hd)) as h.
  pose proof (Rdiv_pos _ _ ha h1) as h2.
  assert (e : c * (a / (c + 1)) = a - a / (c + 1))
    by (field_paths; exact (Rlt_Req_neq' _ h1)).
  rewrite e in h. linarith.
Qed.

(** * 1. Linear functionals *)

Section Linear.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} `{!IsLeftModule R V}.

  Class IsLinearFunctional (f : V -> R) := {
    functional_plus : forall u v : V, f (u + v) = f u + f v ;
    functional_scalar : forall (r : R) (v : V), f (scalar r v) = r * f v }.

  Context (f : V -> R) `{!IsLinearFunctional f}.

  Lemma functional_zero : f 0 = 0.
  Proof.
    refine (ap f (scalar_zero_l (R := R) 0)^ @ functional_scalar 0 0 @ _). ring_paths.
  Qed.

  Lemma functional_neg (v : V) : f (- v) = - f v.
  Proof.
    refine (ap f (ap neg (scalar_one v)^ @ (scalar_neg_l (R := R) one v)^)
              @ functional_scalar _ _ @ _).
    ring_paths.
  Qed.

  Lemma functional_minus (u v : V) : f (u - v) = f u - f v.
  Proof. rewrite functional_plus, functional_neg. reflexivity. Qed.

  (** The kernel. *)

  Definition kernel : V -> HProp := fun v => Build_HProp (f v = 0).

  Example kernel_at (v : V) : kernel v = Build_HProp (f v = 0) := idpath.

  Global Instance issubspace_kernel : IsSubspace kernel.
  Proof.
    split.
    - exact functional_zero.
    - intros u v hu hv. change (f (u + v) = 0). rewrite functional_plus, hu, hv. ring_paths.
    - intros r v hv. change (f (scalar r v) = 0). rewrite functional_scalar, hv. ring_paths.
  Qed.

End Linear.

Section Functional.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsInnerProduct V ip}.

  Definition IsBounded (f : V -> R) : Type
    := merely {c : R & prod (0 ≤ c) (forall v : V, Rabs (f v) ≤ c * inner_norm ip v)}.

  Context (f : V -> R) `{!IsLinearFunctional f}.

  Lemma functional_dist (c : R) (hb : forall v : V, Rabs (f v) ≤ c * inner_norm ip v)
    (x y : V)
    : Rdist (f x) (f y) ≤ c * inner_dist ip x y.
  Proof. unfold Rdist, inner_dist. rewrite <- (functional_minus f). exact (hb _). Qed.

  (** * 2. Bounded functionals are continuous *)

  Context `{Funext}.

  #[local] Instance open_V : Open V := open_metric (inner_dist ip).
  #[local] Existing Instance open_R.

  Theorem continuous_of_bounded (b : IsBounded f) : IsContinuous f.
  Proof.
    apply (continuous_of_continuous_at (inner_dist ip) f). intro x.
    apply (snd (continuous_at_metric_iff (inner_dist ip) Rdist f x)). intros e he.
    strip_truncations. destruct b as [c [hc hb]].
    refine (tr (e / (c + 1); (Rdiv_pos _ _ he (ltac:(linarith) : 0 < c + 1), fun y hy => _))).
    exact (Rle_lt_trans _ _ _ (functional_dist c hb x y) (mult_lt_of_lt_div c e _ hc he hy)).
  Qed.

  (** * 3. Continuous functionals are bounded *)

  Theorem bounded_of_continuous (cf : IsContinuous f) : IsBounded f.
  Proof.
    pose proof (fst (continuous_at_metric_iff (inner_dist ip) Rdist f 0)
                  (continuous_at_of_continuous f 0) 1 Rlt_0_1) as h.
    strip_truncations. destruct h as [r [hr h]].
    refine (tr (2 / r; (Rlt_le_incl _ _ (Rdiv_pos _ _ Rlt_0_2 hr), fun v => _))).
    destruct (ordered_field_trichotomy 0 (inner_norm ip v)) as [[l | e] | g].
    - pose (t := r / (2 * inner_norm ip v)).
      assert (ht : 0 < t) by exact (Rdiv_pos _ _ hr (Rmult_lt_0_compat _ _ Rlt_0_2 l)).
      assert (hy : inner_dist ip 0 (scalar t v) < r).
      { unfold inner_dist.
        rewrite (monoid_unit_l (op := plus) (- scalar t v)).
        rewrite (inner_norm_neg ip), (inner_norm_scalar ip), (Rabs_pos_eq t (Rlt_le_incl _ _ ht)).
        assert (e0 : t * inner_norm ip v = r / 2)
          by (unfold t; field_paths; nonzero).
        rewrite e0.
        pose proof (Rdiv_pos _ _ hr Rlt_0_2). linarith. }
      pose proof (h (scalar t v) hy) as hv.
      unfold Rdist in hv. rewrite (functional_zero f), functional_scalar in hv.
      assert (e1 : 0 - t * f v = - (t * f v)) by ring_paths. rewrite e1 in hv.
      rewrite Rabs_Ropp, Rabs_mult, (Rabs_pos_eq t (Rlt_le_incl _ _ ht)) in hv.
      refine (Rle_rewrite_l (_ : 2 * inner_norm ip v / r * (t * Rabs (f v)) = _)
                (Rle_rewrite_r (_ : 2 * inner_norm ip v / r * 1 = _)
                   (Rmult_le_compat_l _ _ _ _ (Rlt_le_incl _ _ hv)))).
      + unfold t. field_paths. nonzero.
      + field_paths. nonzero.
      + exact (Rlt_le_incl _ _ (Rdiv_pos _ _ (Rmult_lt_0_compat _ _ Rlt_0_2 l) hr)).
    - rewrite (inner_norm_zero_eq ip v e^), (functional_zero f), Rabs_R0.
      refine (Rle_rewrite_r (_ : 0 = _) (Rle_refl 0)). rewrite (inner_norm_zero ip). ring_paths.
    - elim (Rlt_not_le _ _ g (inner_norm_nonneg ip v)).
  Qed.

  (** * 4. The kernel is closed *)

  Theorem closed_kernel (b : IsBounded f) : closed (kernel f).
  Proof.
    apply (snd (open_metric_iff (inner_dist ip) _)). intros x nx.
    pose proof (Rabs_pos_lt (f x) nx) as ha.
    strip_truncations. destruct b as [c [hc hb]].
    refine (tr (Rabs (f x) / (c + 1); (Rdiv_pos _ _ ha (ltac:(linarith) : 0 < c + 1), fun y hy fy => _))).
    pose proof (Rle_lt_trans _ _ _ (functional_dist c hb x y) (mult_lt_of_lt_div c _ _ hc ha hy))
      as h.
    unfold Rdist in h. rewrite (fy : f y = 0) in h.
    assert (e : f x - 0 = f x) by ring_paths. rewrite e in h.
    exact (Rlt_irrefl _ h).
  Qed.

End Functional.

(** * 5. Inner products as functionals *)

Section Inner.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsInnerProduct V ip}.

  Global Instance islinearfunctional_inner (z : V) : IsLinearFunctional (ip z).
  Proof. split; [exact (inner_plus_r ip z) | exact (fun r v => inner_scalar_r ip r z v)]. Qed.

  Lemma isbounded_inner (z : V) : IsBounded ip (ip z).
  Proof. exact (tr (inner_norm ip z; (inner_norm_nonneg ip z, inner_abs_le_norm ip z))). Qed.

  Lemma inner_ext (u v : V) (h : forall y, ip u y = ip v y) : u = v.
  Proof.
    apply (minus_cancel ip). apply (inner_self_zero ip).
    rewrite (inner_plus_l ip), (inner_neg_l ip), (h (u - v)). ring_paths.
  Qed.

End Inner.
