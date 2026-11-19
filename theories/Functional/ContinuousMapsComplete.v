(** The continuous maps [C(X, F)] from a compact metric space into a Banach module are
    complete for the sup norm ([iscomplete_cmap], [isbanachmodule_cmap]). The real and complex
    [C(X)] are cases ([isbanach_cmap_R], [isbanachmodule_cmap_C]), and so is Axler's
    [C([a, b])] ([isbanach_c_interval]).

    A Cauchy sequence [u] of maps is Cauchy at each point, since [‖f x‖ ≤ ‖f‖], and its
    pointwise limit is data, since limits are unique, so no choice enters. Past the Cauchy
    index for [e] every value is within [e] of the limit ([cmap_lim_uniform]), a bound that
    passes to the limit by Topology/ClosedLimit's [dist_le_of_lim]. So the convergence is
    uniform, and this uniform limit of continuous maps is continuous ([continuous_cmap_lim]):
    near [x] the limit is within [e/4] of one continuous term at both points.

    Original; J. Lebl, *Basic Analysis II*, version 6.3, Corollaries 11.2.8 and 11.2.9,
    p. 148, for the statements and the route: 11.2.8, a uniform limit of continuous maps
    between metric spaces is continuous, only for the limit of a Cauchy sequence of
    [C(X, F)] in the sup norm, [X] compact; 11.2.9 for any Banach module in place of [C].
    And S. Axler, *Measure, Integration & Real Analysis*, Springer GTM 282 (2020), author's
    PDF dated 12 June 2026, 6.38, p. 165, for [C([0, 1])].

    Contents:
    1. The pointwise limit
    2. Completeness
    3. Examples

    Layer: Functional.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Truncations.Core Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Subsets Ring.
From Quince.Reals Require Import Axioms Derived Inequalities Abs Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Analysis Require Import Sequences Complex ComplexModulus.
From Quince.Topology Require Import Space FilterConstructions FilterLimit Metric MetricLimit
  CompleteMetric ClosedLimit Compact ContinuousMap CompactInterval CompactSubspace.
From Quince.Functional Require Import Normed NormedInstances ContinuousNormed ContinuousMaps.

Local Open Scope hierarchy_scope.

(** * 1. The pointwise limit *)

Section Limit.

  Context `{Funext} {K : Type} `{IsRing K} (abs : K -> R) `{!IsAbsValue abs}.

  Context {X : Type} (dX : X -> X -> R) `{!IsMetric dX}
    {F : Type} `{Plus F, Zero F, Neg F, Scalar K F} (nF : F -> R) `{!IsNormedModule F abs nF}
    (cX : @IsCompact X (open_metric dX) ⊤).

  #[local] Instance open_X : Open X := open_metric dX.
  #[local] Instance open_F : Open F := open_metric (norm_dist nF).

  Local Notation C := (CMap dX nF).
  Local Notation nC := (sup_norm abs dX nF cX).

  Lemma cmap_diff_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (f g : C) (x : X) : nF (f x - g x) ≤ nC (f - g).
  Proof. exact (sup_norm_ge abs dX nF cX (f - g) x). Qed.

  Lemma cmap_pointwise_cauchy `{lem : ExcludedMiddle} `{ua : Univalence}
      (u : nat -> C) (c : IsCauchy (norm_dist nC) u) (x : X)
    : IsCauchy (norm_dist nF) (fun n => u n x).
  Proof.
    intros e he. pose proof (c e he) as h. strip_truncations. destruct h as [N h].
    exact (tr (N; fun m n hm hn => Rle_lt_trans _ _ _ (cmap_diff_le (u m) (u n) x) (h m n hm hn))).
  Qed.

  Definition cmap_lim `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsComplete0 : !IsComplete (norm_dist nF)} (u : nat -> C) (c : IsCauchy (norm_dist nC) u)
      (x : X) : F
    := (lim_complete (norm_dist nF) (fun n => u n x) (cmap_pointwise_cauchy u c x)).1.

  Definition cmap_lim_is_lim `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsComplete0 : !IsComplete (norm_dist nF)} (u : nat -> C) (c : IsCauchy (norm_dist nC) u)
      (x : X)
    : @is_lim _ _ (open_metric (norm_dist nF)) (fun n => u n x) eventually (cmap_lim u c x)
    := (lim_complete (norm_dist nF) (fun n => u n x) (cmap_pointwise_cauchy u c x)).2.

  (** The convergence is uniform. *)
  Lemma cmap_lim_uniform `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsComplete0 : !IsComplete (norm_dist nF)} (u : nat -> C) (c : IsCauchy (norm_dist nC) u)
      (e : R) (he : 0 < e)
    : merely {N : nat & forall n x, (N <= n)%nat -> nF (u n x - (cmap_lim u c) x) ≤ e}.
  Proof.
    pose proof (c e he) as h. strip_truncations. destruct h as [N h].
    refine (tr (N; fun n x hn => _)).
    refine (dist_le_of_lim (norm_dist nF) (fun m => u m x) _ (u n x) (cmap_lim_is_lim u c x) N _
              (fun m hm => _)).
    exact (Rlt_le_incl _ _ (Rle_lt_trans _ _ _ (cmap_diff_le (u n) (u m) x) (h n m hn hm))).
  Qed.

  (** Lebl's 11.2.8, for this sequence only: the uniform limit is continuous. *)
  Lemma continuous_cmap_lim `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsComplete0 : !IsComplete (norm_dist nF)} (u : nat -> C) (c : IsCauchy (norm_dist nC) u)
      : IsContinuous (cmap_lim u c).
  Proof.
    apply (snd (continuous_normed_iff abs dX nF _)). intros x e he.
    assert (p : 0 < e / 4) by linarith.
    pose proof (cmap_lim_uniform u c _ p) as h. strip_truncations. destruct h as [N h].
    pose proof (fst (continuous_normed_iff abs dX nF (u N)) (cmap_continuous (u N)) x _ p) as k.
    strip_truncations. destruct k as [r [hr k]]. refine (tr (r; (hr, fun y hy => _))).
    pose proof (h N x (leq_refl N)) as h1. pose proof (h N y (leq_refl N)) as h2.
    pose proof (k y hy) as h3.
    pose proof (normed_minus_split abs nF (cmap_lim u c x) (u N x) (cmap_lim u c y)) as t1.
    pose proof (normed_minus_split abs nF (u N x) (u N y) (cmap_lim u c y)) as t2.
    rewrite (normed_minus_sym abs nF (cmap_lim u c x) (u N x)) in t1.
    linarith.
  Qed.

  Definition cmap_limit `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsComplete0 : !IsComplete (norm_dist nF)} (u : nat -> C) (c : IsCauchy (norm_dist nC) u)
      : C := Build_ContinuousMap X F _ _ (cmap_lim u c) (continuous_cmap_lim u c).

  (** A Cauchy sequence converges in the sup norm to its pointwise limit. *)
  Theorem cmap_limit_is_lim `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsComplete0 : !IsComplete (norm_dist nF)} (u : nat -> C) (c : IsCauchy (norm_dist nC) u)
      : @is_lim _ _ (open_metric (norm_dist nC)) u eventually (cmap_limit u c).
  Proof.
    apply (snd (is_lim_sequence_metric_iff (norm_dist nC) u (cmap_limit u c))). intros e he.
    pose proof (Rhalf_pos e he) as h2.
    pose proof (cmap_lim_uniform u c _ h2) as h. strip_truncations. destruct h as [N h].
    refine (tr (N; fun n hn => _)).
    refine (Rle_lt_trans _ (e / 2) _ _ (Rhalf_lt_self e he)).
    apply (sup_norm_least abs dX nF cX); [exact (Rlt_le_incl _ _ h2) | intro x].
    cbn. rewrite (normed_minus_sym abs nF). exact (h n x hn).
  Qed.

End Limit.

(** * 2. Completeness *)

Global Instance iscomplete_cmap `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {K : Type} `{IsRing K} (abs : K -> R)
  `{!IsAbsValue abs} {X : Type} (dX : X -> X -> R) `{!IsMetric dX}
  {F : Type} `{Plus F, Zero F, Neg F, Scalar K F} (nF : F -> R) `{!IsNormedModule F abs nF}
  (cX : @IsCompact X (open_metric dX) ⊤) `{!IsComplete (norm_dist nF)}
  : IsComplete (norm_dist (sup_norm abs dX nF cX))
  := fun u c => tr (cmap_limit abs dX nF cX u c; cmap_limit_is_lim abs dX nF cX u c).

(** Lebl's 11.2.9, for any Banach module. *)
Global Instance isbanachmodule_cmap `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {K : Type} `{IsRing K} (abs : K -> R)
  `{!IsAbsValue abs} {X : Type} (dX : X -> X -> R) `{!IsMetric dX}
  {F : Type} `{Plus F, Zero F, Neg F, Scalar K F} (nF : F -> R) `{!IsNormedModule F abs nF}
  `{!IsComplete (norm_dist nF)} (cX : @IsCompact X (open_metric dX) ⊤)
  : IsBanachModule (CMap dX nF) abs (sup_norm abs dX nF cX).
Proof.
  constructor.
  - exact (isnormedmodule_cmap abs dX nF cX).
  - exact (iscomplete_cmap abs dX nF cX).
Qed.

(** * 3. Examples *)

(** The real [C(X)] is a real Banach space. *)
Example isbanach_cmap_R `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {X : Type} (dX : X -> X -> R) `{!IsMetric dX}
  (cX : @IsCompact X (open_metric dX) ⊤)
  : IsBanach (CMap dX Rabs) (sup_norm Rabs dX Rabs cX)
  := isbanachmodule_cmap Rabs dX Rabs cX.

(** Lebl's 11.2.9: the complex [C(X)] is a complex Banach space. *)
Example isbanachmodule_cmap_C `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {X : Type} (dX : X -> X -> R) `{!IsMetric dX}
  (cX : @IsCompact X (open_metric dX) ⊤)
  : IsBanachModule (K := C) (CMap dX Cmod) Cmod (sup_norm Cmod dX Cmod cX)
  := isbanachmodule_cmap Cmod dX Cmod cX.

(** Axler's 6.38: [C([a, b])], over the closed interval as a subspace of [R]. *)
Definition compact_c_interval `{lem : ExcludedMiddle} `{ua : Univalence} (a b : R)
  : @IsCompact _ (open_metric (sub_dist Rdist (closed_interval a b))) ⊤
  := compact_subspace Rdist (closed_interval a b) (compact_interval a b).

Example isbanach_c_interval `{lem : ExcludedMiddle} `{ua : Univalence} `{Funext} (a b : R)
  : IsBanach (CMap (sub_dist Rdist (closed_interval a b)) Rabs)
      (sup_norm Rabs _ Rabs (compact_c_interval a b))
  := isbanach_cmap_R _ (compact_c_interval a b).
