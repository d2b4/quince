(** Step functions on [R], finite sums [Σ cₖ χ_(aₖ, bₖ)] of indicators
    of open intervals, as [step_fun] of a list of triples. Lists add the
    functions ([step_fun_app]) and scale them ([step_fun_scale]). The
    indicator of a finite union of open intervals is a step function
    ([rind_interval_union]): [χ_(U ∪ V) = χ_U + χ_V - χ_(U ∩ V)], and the
    meet of a union of intervals with [(a, b)] is the union of the
    intervals [(max, min)], so induction on the number of intervals.

    A step function is bounded by [(Σ |cₖ|) χ_K], [K] the union of the
    [[aₖ, bₖ)], of finite measure ([step_fun_bound]), so in [Lᵖ] of
    Lebesgue measure for [0 < p] ([islp_step_fun], by LpIndicatorBound).

    Original, following Axler, *Measure, Integration & Real Analysis*
    (Springer GTM 282, 2020; author's PDF dated 12 June 2026),
    Definition 3.46 (p. 97), which allows intervals of any kind; open
    intervals suffice here. Distinct from Probability/StepApprox's
    [step_fn], a function on a grid of rays.

    Contents:
    1. Step functions
    2. The bound by an indicator, and [Lᵖ]
    3. Examples

    Layer: Measure.
    Dependencies: LpIndicatorBound, IntervalApprox, LpIntegrable,
    IndicatorReal, LebesgueIntervals, LebesgueInterval, LebesgueBorel,
    Measure, MeasurableReal, MeasurableMap, Borel, SigmaAlgebra,
    ExtendedReal, IntervalLength; Topology Space, Metric, RealMetric;
    Numbers Linarith; Reals Axioms, Derived, Ring, Order, Inequalities,
    Abs, AbsTriangle, Dist, MinMax; Hierarchy Operations, Notations,
    Orders, Subsets, Projective, List; HoTT Basics, Types, Truncations,
    ExcludedMiddle, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Subsets Projective List.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle Dist
  MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Topology Require Import Space Metric RealMetric.
From Quince.Measure Require Import IntervalLength ExtendedReal SigmaAlgebra MeasurableMap Borel
  MeasurableReal Measure LebesgueBorel LebesgueInterval LebesgueIntervals IndicatorReal
  LpIntegrable IntervalApprox LpIndicatorBound.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance open_R.

(** * 1. Step functions *)

Section Step.

  Context `{Univalence} `{ExcludedMiddle}.

  (** The step function [Σ cₖ χ_(aₖ, bₖ)] of a list of triples
      [(cₖ, (aₖ, bₖ))]. *)
  Fixpoint step_fun (l : list (R * (R * R))) (x : R) : R
    := match l with
       | nil => 0
       | (c, (a, b)) :: l => c * rind (open_interval a b) x + step_fun l x
       end.

  Lemma step_fun_app (l l' : list (R * (R * R))) (x : R)
    : step_fun (app l l') x = step_fun l x + step_fun l' x.
  Proof.
    induction l as [| [c [a b]] l IH]; cbn.
    - ring_paths.
    - rewrite IH. ring_paths.
  Qed.

  (** Every coefficient multiplied by [k]. *)
  Definition step_scale (k : R) (l : list (R * (R * R))) : list (R * (R * R))
    := list_map (fun q => (k * fst q, snd q)) l.

  Lemma step_fun_scale (k : R) (l : list (R * (R * R))) (x : R)
    : step_fun (step_scale k l) x = k * step_fun l x.
  Proof.
    induction l as [| [c [a b]] l IH]; cbn.
    - ring_paths.
    - change (k * c * rind (open_interval a b) x + step_fun (step_scale k l) x
              = k * (c * rind (open_interval a b) x + step_fun l x)).
      rewrite IH. ring_paths.
  Qed.

  Lemma measurable_open_interval (a b : R) : is_measurable (open_interval a b).
  Proof. pose proof (istopology_metric Rdist). exact (borel_open _ (open_open_interval a b)). Qed.

  Global Instance measurable_step_fun (l : list (R * (R * R))) : IsMeasurableMap (step_fun l).
  Proof.
    induction l as [| [c [a b]] l IH]; cbn.
    - exact (measurable_real_const 0).
    - pose proof (measurable_rind (open_interval a b) (measurable_open_interval a b)).
      exact _.
  Qed.

  Lemma leq_succ_not_leq (n N : nat) (l : (n <= S N)%nat) (nl : ~ (n <= N)%nat) : n = S N.
  Proof. exact (leq_antisym l (fst gt_iff_not_leq nl)). Qed.

  (** The indicator of a finite union of open intervals is a step
      function: [interval_union I (S N)] is [interval_union I N] joined
      with [I (S N)], and their meet the union of the intervals
      [I n ∩ I (S N)]. *)
  Theorem rind_interval_union (N : nat) (I : nat -> R * R)
    : {l : list (R * (R * R)) & forall x, rind (interval_union I N) x = step_fun l x}.
  Proof.
    revert I. induction N as [| N IH]; intro I.
    - refine ([(1, I 0%nat)]; fun x => _).
      change (rind (interval_union I 0) x
              = 1 * rind (open_interval (fst (I 0%nat)) (snd (I 0%nat))) x + 0).
      rewrite Rmult_1_l, Rplus_0_r. apply rind_ext.
      + intro w. strip_truncations. destruct w as [[n l] w].
        destruct n as [| n]. 2: destruct (not_lt_zero_r _ l).
        exact w.
      + intro w. exact (tr ((0%nat; leq_refl 0); w)).
    - destruct (IH I) as [lA eA].
      pose (J := fun n => (Rmax (fst (I n)) (fst (I (S N))), Rmin (snd (I n)) (snd (I (S N))))).
      destruct (IH J) as [lB eB].
      refine (app lA ((1, I (S N)) :: step_scale (-1) lB); fun x => _).
      rewrite step_fun_app.
      change (rind (interval_union I (S N)) x
              = step_fun lA x + (1 * rind (open_interval (fst (I (S N))) (snd (I (S N)))) x
                                 + step_fun (step_scale (-1) lB) x)).
      rewrite step_fun_scale, <- eA, <- eB.
      rewrite (rind_ext (interval_union I (S N))
                 (interval_union I N ⊔ open_interval (fst (I (S N))) (snd (I (S N)))) x).
      1: rewrite rind_join.
      1: rewrite (rind_ext (interval_union I N ⊓ open_interval (fst (I (S N))) (snd (I (S N))))
                   (interval_union J N) x).
      1: ring_paths.
      + intros [u [w1 w2]]. strip_truncations. destruct u as [[n l] [v1 v2]].
        exact (tr ((n; l); (Rmax_lub_lt _ _ _ v1 w1, Rmin_glb_lt _ _ _ v2 w2))).
      + intro u. strip_truncations. destruct u as [[n l] [v1 v2]]. cbn in v1, v2.
        pose proof (Rmax_l (fst (I n)) (fst (I (S N)))).
        pose proof (Rmax_r (fst (I n)) (fst (I (S N)))).
        pose proof (Rmin_l (snd (I n)) (snd (I (S N)))).
        pose proof (Rmin_r (snd (I n)) (snd (I (S N)))).
        split. 1: refine (tr ((n; l); _)).
        all: split; linarith.
      + intro u. strip_truncations. destruct u as [[n l] w].
        destruct (dec (n <= N)%nat) as [l' | l'].
        * exact (tr (inl (tr ((n; l'); w)))).
        * refine (tr (inr _)).
          exact (transport (fun k => open_interval (fst (I k)) (snd (I k)) x)
                   (leq_succ_not_leq n N l l') w).
      + intro u. strip_truncations. destruct u as [u | w].
        * strip_truncations. destruct u as [[n l] w]. exact (tr ((n; leq_succ_r l); w)).
        * exact (tr ((S N; leq_refl _); w)).
  Qed.

End Step.

(** * 2. The bound by an indicator, and [Lᵖ] *)

Section Bounds.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  (** The union of the intervals [[aₖ, bₖ)] of a step function, of finite
      measure, and the sum of the [|cₖ|]. *)
  Fixpoint step_support (l : list (R * (R * R))) : R -> HProp
    := match l with
       | nil => ⊥
       | (c, (a, b)) :: l => ico a b ⊔ step_support l
       end.

  Fixpoint step_mass (l : list (R * (R * R))) : R
    := match l with
       | nil => 0
       | (c, (a, b)) :: l => Rabs c + step_mass l
       end.

  Lemma step_mass_nonneg (l : list (R * (R * R))) : 0 ≤ step_mass l.
  Proof.
    induction l as [| [c [a b]] l IH]; cbn.
    - exact (Rle_refl 0).
    - pose proof (Rabs_pos c). linarith.
  Qed.

  Lemma measurable_step_support (l : list (R * (R * R))) : is_measurable (step_support l).
  Proof.
    induction l as [| [c [a b]] l IH]; cbn.
    - exact (@SigmaAlgebra.measurable_bot R _ _).
    - exact (SigmaAlgebra.measurable_join _ _ (measurable_ico a b) IH).
  Qed.

  Lemma step_support_finite (l : list (R * (R * R))) : lebesgue (step_support l) <> infty.
  Proof.
    induction l as [| [c [a b]] l IH]; cbn.
    - rewrite (emeasure_bot (mu := lebesgue)). intro e. exact (inl_ne_inr _ _ e).
    - refine (finite_le _ _ (emeasure_join_le lebesgue _ _ (measurable_ico a b)
                                (measurable_step_support l)) _).
      exact (finite_plus _ _ (lebesgue_ico_finite a b) IH).
  Qed.

  Lemma step_fun_bound (l : list (R * (R * R))) (x : R)
    : Rabs (step_fun l x) ≤ step_mass l * rind (step_support l) x.
  Proof.
    induction l as [| [c [a b]] l IH]; cbn.
    - assert (e : 0 * rind ⊥ x = 0) by ring_paths. rewrite Rabs_R0, e. exact (Rle_refl 0).
    - pose proof (rind_mono (open_interval a b) (ico a b ⊔ step_support l) x
                    (fun w => tr (n := -1) (inl ((Rlt_le_incl _ _ (fst w), snd w) : ico a b x))))
        as r1.
      pose proof (rind_mono (step_support l) (ico a b ⊔ step_support l) x
                    (fun w => tr (n := -1) (inr w))) as r2.
      pose proof (Rabs_pos c). pose proof (step_mass_nonneg l).
      refine (Rle_trans _ _ _ (Rabs_triang _ _) _).
      rewrite Rabs_mult, (Rabs_pos_eq (rind _ x) (rind_nonneg _ x)).
      pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos c) r1).
      pose proof (Rmult_le_compat_l _ _ _ (step_mass_nonneg l) r2).
      rewrite Rmult_plus_distr_r. linarith.
  Qed.

  Global Instance islp_step_fun (p : R) (hp : 0 < p) (l : list (R * (R * R)))
    : IsLp lebesgue p (step_fun l)
    := islp_of_rind_bound p hp (step_fun l) (step_mass l) (step_mass_nonneg l) (step_support l)
         (measurable_step_support l) (step_support_finite l) (step_fun_bound l).

End Bounds.

(** * 3. Examples *)

Section Examples.

  Context `{Univalence} `{ExcludedMiddle}.

  Example step_fun_nil (x : R) : step_fun nil x = 0 := idpath.

  Example step_fun_one (c a b x : R)
    : step_fun [(c, (a, b))] x = c * rind (open_interval a b) x + 0
    := idpath.

  Example step_scale_one (k c a b : R) : step_scale k [(c, (a, b))] = [(k * c, (a, b))]
    := idpath.

  Example step_support_one (c a b : R) : step_support [(c, (a, b))] = ico a b ⊔ ⊥
    := idpath.

  Example step_mass_one (c a b : R) : step_mass [(c, (a, b))] = Rabs c + 0 := idpath.

  (** The indicator of a single open interval is the step function of
      [[(1, (a, b))]]. *)
  Example step_fun_interval (a b x : R)
    : step_fun [(1, (a, b))] x = rind (open_interval a b) x.
  Proof. cbn. rewrite Rmult_1_l. exact (Rplus_0_r _). Qed.

End Examples.
