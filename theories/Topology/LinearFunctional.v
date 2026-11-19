(** Continuous linear functionals on a real inner product space. A
    linear functional is a module homomorphism into the reals
    ([IsModuleHom] of Algebra/ModuleHom); it is bounded
    ([IsBounded f]) when [|f v| ≤ c ‖v‖] for some [c ≥ 0]. A bounded
    linear functional is continuous, and a continuous one is bounded:
    continuity at [0] gives an [r] with [|f y| < 1] for [‖y‖ < r], and
    scaling [v] to norm [r / 2] gives [|f v| ≤ (2 / r) ‖v‖]. The
    kernel of a bounded linear functional, Algebra/KernelImage's as a
    proposition, is a closed submodule. Each [ip z] is a bounded linear
    functional, by Cauchy-Schwarz, and a vector is determined by its
    inner products ([inner_ext]).

    Original; the statements are the textbook ones (Kreyszig,
    Introductory Functional Analysis with Applications, sections 2.7
    and 2.8, theorem 2.7-9 and the kernel of 2.7-10), with Mathlib's
    [ContinuousLinearMap] and [AddMonoidHomClass.continuous_of_bound]
    (at 56a00585, Analysis/Normed/Group/Uniform: a homomorphism with
    [‖f x‖ ≤ C ‖x‖] is continuous; Mathlib has no
    [LinearMap.continuous_of_bound]) read for the shapes.

    Contents:
    1. The kernel
    2. Bounded functionals are continuous
    3. Continuous functionals are bounded
    4. The kernel is closed
    5. Inner products as functionals

    Layer: Topology.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Group OrderedRing CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Dist.
From Quince.Algebra Require Import KernelImage Module ModuleHom Submodule.
From Quince.Numbers Require Import Linarith.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import Space FilterLimit Metric MetricLimit RealMetric Compact
  InnerNorm MetricClosed.

Local Open Scope hierarchy_scope.

(** Side conditions of [cfield_paths] from positivity hypotheses. *)
Ltac nonzero :=
  repeat split; first [apply Rlt_neq; assumption | exact (Rlt_neq _ Rlt_0_2)].

(** A small bound used twice below. *)
Lemma mult_lt_of_lt_div `{lem : ExcludedMiddle} `{ua : Univalence}
    (c a d : R) (hc : 0 ≤ c) (ha : 0 < a) (hd : d < a / (c + 1))
  : c * d < a.
Proof.
  assert (h1 : 0 < c + 1) by linarith.
  pose proof (Rmult_le_compat_l _ _ _ hc (Rlt_le_incl _ _ hd)) as h.
  pose proof (Rdiv_pos _ _ ha h1) as h2.
  assert (e : c * (a / (c + 1)) = a - a / (c + 1))
    by (cfield_paths; exact (Rlt_neq _ h1)).
  rewrite e in h. linarith.
Qed.

(** * 1. The kernel *)

Section Linear.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} `{!IsLeftModule R V}.

  Context (f : V -> R) `{!IsModuleHom (R := R) f}.

  (** The kernel, [KernelImage]'s as a proposition. *)

  Definition kernel_hprop `{ua : Univalence}
      : V -> HProp := fun v => Build_HProp (kernel (eB := 0) f v).

  Example kernel_hprop_at `{ua : Univalence}
      (v : V) : kernel_hprop v = Build_HProp (f v = 0) := idpath.

  Global Instance issubmodule_kernel_hprop `{ua : Univalence} : IsSubmodule (R := R) kernel_hprop
    := issubmodule_kernel f.

End Linear.

Section Functional.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsInnerProduct V ip}.

  Definition IsBounded `{lem : ExcludedMiddle} `{ua : Univalence} (f : V -> R) : Type
    := merely {c : R & prod (0 ≤ c) (forall v : V, Rabs (f v) ≤ c * inner_norm ip v)}.

  Context (f : V -> R) `{!IsModuleHom (R := R) f}.

  Lemma functional_dist `{lem : ExcludedMiddle} `{ua : Univalence}
      (c : R) (hb : forall v : V, Rabs (f v) ≤ c * inner_norm ip v)
    (x y : V)
    : Rdist (f x) (f y) ≤ c * inner_dist ip x y.
  Proof. unfold Rdist, inner_dist. rewrite <- (modulehom_minus f). exact (hb _). Qed.

  (** * 2. Bounded functionals are continuous *)

  Context `{Funext}.

  #[local] Instance open_V `{lem : ExcludedMiddle} `{ua : Univalence}
      : Open V := open_metric (inner_dist ip).
  #[local] Existing Instance open_R.

  Theorem continuous_of_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
      (b : IsBounded f) : IsContinuous f.
  Proof.
    apply (continuous_of_continuous_at (inner_dist ip) f). intro x.
    apply (snd (continuous_at_metric_iff (inner_dist ip) Rdist f x)). intros e he.
    strip_truncations. destruct b as [c [hc hb]].
    refine (tr (e / (c + 1); (Rdiv_pos _ _ he (ltac:(linarith) : 0 < c + 1), fun y hy => _))).
    exact (Rle_lt_trans _ _ _ (functional_dist c hb x y) (mult_lt_of_lt_div c e _ hc he hy)).
  Qed.

  (** * 3. Continuous functionals are bounded *)

  Theorem bounded_of_continuous `{lem : ExcludedMiddle} `{ua : Univalence}
      (cf : IsContinuous f) : IsBounded f.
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
          by (unfold t; cfield_paths; nonzero).
        rewrite e0.
        pose proof (Rdiv_pos _ _ hr Rlt_0_2). linarith. }
      pose proof (h (scalar t v) hy) as hv.
      unfold Rdist in hv. rewrite (modulehom_zero f), (modulehom_scalar f) in hv. unfold scalar, scalar_self in hv.
      assert (e1 : 0 - t * f v = - (t * f v)) by cring_paths. rewrite e1 in hv.
      rewrite Rabs_Ropp, Rabs_mult, (Rabs_pos_eq t (Rlt_le_incl _ _ ht)) in hv.
      refine (Rle_rewrite_l (_ : 2 * inner_norm ip v / r * (t * Rabs (f v)) = _)
                (Rle_rewrite_r (_ : 2 * inner_norm ip v / r * 1 = _)
                   (Rmult_le_compat_l _ _ _ _ (Rlt_le_incl _ _ hv)))).
      + unfold t. cfield_paths. nonzero.
      + cfield_paths. nonzero.
      + exact (Rlt_le_incl _ _ (Rdiv_pos _ _ (Rmult_lt_0_compat _ _ Rlt_0_2 l) hr)).
    - rewrite (inner_norm_zero_eq ip v e^), (modulehom_zero f), Rabs_R0.
      refine (Rle_rewrite_r (_ : 0 = _) (Rle_refl 0)). rewrite (inner_norm_zero ip). cring_paths.
    - elim (Rlt_not_le _ _ g (inner_norm_nonneg ip v)).
  Qed.

  (** * 4. The kernel is closed *)

  Theorem closed_kernel `{lem : ExcludedMiddle} `{ua : Univalence}
      (b : IsBounded f) : closed (kernel_hprop f).
  Proof. exact (closed_level_eq (inner_dist ip) f (continuous_of_bounded b) 0). Qed.

End Functional.

(** * 5. Inner products as functionals *)

Section Inner.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsInnerProduct V ip}.

  Global Instance ismodulehom_inner (z : V) : IsModuleHom (R := R) (ip z).
  Proof. split; [exact (inner_plus_r ip z) | exact (fun r v => inner_scalar_r ip r z v)]. Qed.

  Lemma isbounded_inner `{lem : ExcludedMiddle} `{ua : Univalence} (z : V) : IsBounded ip (ip z).
  Proof. exact (tr (inner_norm ip z; (inner_norm_nonneg ip z, inner_abs_le_norm ip z))). Qed.

  Lemma inner_ext `{lem : ExcludedMiddle} `{ua : Univalence}
      (u v : V) (h : forall y, ip u y = ip v y) : u = v.
  Proof.
    apply (group_eq_of_op_inv (op := plus)). apply (inner_self_zero ip).
    rewrite (inner_plus_l ip), (inner_neg_l ip), (h (u - v)). cring_paths.
  Qed.

End Inner.
