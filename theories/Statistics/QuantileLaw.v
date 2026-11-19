(** A probability measure with a given distribution function. For [G]
    nondecreasing and right-continuous, with limits [0] at [-∞] and [1]
    at [+∞], the quantile [G⁻(u) = inf {t | u ≤ G t}] of [u ∈ (0, 1)]
    ([quantile]) satisfies [G⁻(u) ≤ t ⟺ u ≤ G t]
    ([quantile_le], [le_of_quantile_le]): one way because [t] is in the
    set, the other because [u ≤ G s] for every [s > t] and [G] is
    right-continuous. So the preimage of each ray under [G⁻] is an
    interval inside [(0, 1)], and [G⁻] is measurable
    ([measurable_quantile]); under the uniform law on [(0, 1)] the
    preimage of [(-∞, t]] has probability [G t], so the law of [G⁻] has
    distribution function [G] ([quantile_law_distribution]). No
    extension of a premeasure is needed.

    Original; textbook statements. The route is the hint's step 6 for
    Lévy's continuity theorem.

    Contents:
    1. Bounds on G
    2. The quantile
    3. Measurability
    4. The law of the quantile
    5. Examples

    Layer: Statistics.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Subsets Projective CompleteField.
From Quince.Reals Require Import Axioms Derived Order Inequalities Dist Completeness.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitOrder IntervalCover.
From Quince.Measure Require Import SigmaAlgebra Borel MeasurableMap MeasurableReal IntervalLength
  StepFunction.
From Quince.Probability Require Import ProbabilityMeasure RandomVariable DistributionFunction
  UnitUniform.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section QuantileLaw.

  Context (G : R -> R) (hm : forall s t, s ≤ t -> G s ≤ G t).

  (** * 1. Bounds on G *)

  Lemma quantile_G_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (hlo : Un_cv (fun n => G (- INR n)) 0) (t : R) : 0 ≤ G t.
  Proof.
    pose proof (archimedes (- t)) as a. strip_truncations. destruct a as [k a].
    refine (Un_cv_le_const _ _ _ (Un_cv_shift _ _ k hlo) _).
    intros n. apply hm. rewrite INR_add. pose proof (INR_nonneg n). linarith.
  Qed.

  Lemma quantile_G_le_one `{lem : ExcludedMiddle} `{ua : Univalence}
      (hhi : Un_cv (fun n => G (INR n)) 1) (t : R) : G t ≤ 1.
  Proof.
    pose proof (archimedes t) as a. strip_truncations. destruct a as [k a].
    refine (Un_cv_ge_const _ _ _ (Un_cv_shift _ _ k hhi) _).
    intros n. apply hm. rewrite INR_add. pose proof (INR_nonneg n). linarith.
  Qed.

  (** * 2. The quantile *)

  (** [inf {t | u ≤ G t}], as [- sup {r | u ≤ G (- r)}]. *)
  Lemma quantile_spec `{lem : ExcludedMiddle} `{ua : Univalence}
      (hlo : Un_cv (fun n => G (- INR n)) 0) (hhi : Un_cv (fun n => G (INR n)) 1)
      (u : R) (p : open_interval 0 1 u)
    : {q : R & ((forall t, u ≤ G t -> q ≤ t)
               * (forall e, 0 < e -> merely {t : R & ((u ≤ G t) * (t < q + e))%type}))%type}.
  Proof.
    destruct p as [p0 p1].
    pose (E := fun r : R => Build_HProp (u ≤ G (- r))).
    assert (bE : bound E).
    { pose proof (hlo u p0) as h. strip_truncations. destruct h as [N h].
      pose proof (Rdist_lt_bounds _ _ _ (h N (leq_refl N))) as [_ hN].
      refine (tr (INR N; _)). intros r er.
      destruct (Rle_lt_dec r (INR N)) as [l|l]; [exact l|].
      assert (m : G (- r) ≤ G (- INR N)) by (apply hm; linarith).
      cbn in er. linarith. }
    assert (nE : merely {r : R & E r}).
    { assert (e1 : 0 < 1 - u) by linarith.
      pose proof (hhi _ e1) as h. strip_truncations. destruct h as [N h].
      pose proof (Rdist_lt_bounds _ _ _ (h N (leq_refl N))) as [hN _].
      refine (tr (- INR N; _)). cbn. rewrite Ropp_involutive. linarith. }
    destruct (completeness E bE nE) as [m [ub least]].
    refine (- m; (_, _)).
    - intros t ht. assert (et : E (- t)) by (cbn; rewrite Ropp_involutive; exact ht).
      pose proof (ub _ et). linarith.
    - intros e he. pose proof (lub_approx E m e (ub, least) he) as h.
      strip_truncations. destruct h as [r [er lr]].
      refine (tr (- r; (er, _))). linarith.
  Qed.

  Definition quantile `{lem : ExcludedMiddle} `{ua : Univalence}
      (hlo : Un_cv (fun n => G (- INR n)) 0) (hhi : Un_cv (fun n => G (INR n)) 1) (u : R) : R
    := match LEM (open_interval 0 1 u) _ with
       | inl p => (quantile_spec hlo hhi u p).1
       | inr _ => 0
       end.

  Lemma quantile_out `{lem : ExcludedMiddle} `{ua : Univalence}
      (hlo : Un_cv (fun n => G (- INR n)) 0) (hhi : Un_cv (fun n => G (INR n)) 1)
      (u : R) (np : ~ open_interval 0 1 u) : quantile hlo hhi u = 0.
  Proof.
    unfold quantile. destruct (LEM (open_interval 0 1 u) _) as [p|_]; [contradiction (np p)|].
    reflexivity.
  Qed.

  Lemma quantile_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (hlo : Un_cv (fun n => G (- INR n)) 0) (hhi : Un_cv (fun n => G (INR n)) 1)
      (u t : R) (p : open_interval 0 1 u) (h : u ≤ G t) : quantile hlo hhi u ≤ t.
  Proof.
    unfold quantile. destruct (LEM (open_interval 0 1 u) _) as [p'|np]; [|contradiction (np p)].
    exact (fst (quantile_spec hlo hhi u p').2 t h).
  Qed.

  (** [u ≤ G s] for every [s > t], and [G] is right-continuous at [t]. *)
  Lemma le_of_quantile_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (hr : forall t, Un_cv (fun n => G (t + / INR (S n))) (G t))
      (hlo : Un_cv (fun n => G (- INR n)) 0) (hhi : Un_cv (fun n => G (INR n)) 1)
      (u t : R) (p : open_interval 0 1 u) (h : quantile hlo hhi u ≤ t) : u ≤ G t.
  Proof.
    unfold quantile in h.
    destruct (LEM (open_interval 0 1 u) _) as [p'|np]; [|contradiction (np p)].
    pose proof (snd (quantile_spec hlo hhi u p').2) as ap. revert h ap.
    generalize (quantile_spec hlo hhi u p').1. intros q h ap.
    refine (Un_cv_ge_const _ _ _ (hr t) _). intros n.
    pose proof (Rinv_pos _ (INR_S_pos n)) as d.
    assert (e : 0 < t + / INR n.+1 - q) by linarith.
    pose proof (ap _ e) as a. strip_truncations. destruct a as [s [us ls]].
    refine (Rle_trans _ _ _ us (hm _ _ _)). linarith.
  Qed.

  (** * 3. Measurability *)

  (** The preimage of [(-∞, t]] is [(0, G t] ∩ (0, 1)], with the
      complement of [(0, 1)] when [0 ≤ t]. *)
  Global Instance measurable_quantile `{lem : ExcludedMiddle} `{ua : Univalence}
      (hr : forall t, Un_cv (fun n => G (t + / INR (S n))) (G t))
      (hlo : Un_cv (fun n => G (- INR n)) 0) (hhi : Un_cv (fun n => G (INR n)) 1)
      : IsMeasurableMap (quantile hlo hhi).
  Proof.
    apply measurable_real_of_le. intros t.
    pose proof (measurable_open_interval 0 1) as mo.
    pose proof (measurable_real_le idmap (G t)) as mr.
    pose proof (measurable_meet _ _ mo mr) as mm.
    destruct (Rle_lt_dec 0 t) as [z|z].
    - refine (measurable_iff _ _ (measurable_join _ _ mm (measurable_compl _ mo)) _).
      intros u. split.
      + intros j. strip_truncations. destruct j as [[p r]|np].
        * exact (quantile_le hlo hhi u t p r).
        * change (quantile hlo hhi u ≤ t). rewrite (quantile_out hlo hhi u np). exact z.
      + intros q. destruct (LEM (open_interval 0 1 u) _) as [p|np].
        * exact (tr (inl (p, (le_of_quantile_le hr hlo hhi) u t p q))).
        * exact (tr (inr np)).
    - refine (measurable_iff _ _ mm _).
      intros u. split.
      + intros [p r]. exact (quantile_le hlo hhi u t p r).
      + intros q. destruct (LEM (open_interval 0 1 u) _) as [p|np].
        * exact (p, (le_of_quantile_le hr hlo hhi) u t p q).
        * change (quantile hlo hhi u ≤ t) in q. rewrite (quantile_out hlo hhi u np) in q. linarith.
  Qed.

  (** * 4. The law of the quantile *)

  Context `{HasTrChoice 0 nat}.

  Global Instance isprobabilitymeasure_quantile_law `{lem : ExcludedMiddle} `{ua : Univalence}
      (hr : forall t, Un_cv (fun n => G (t + / INR (S n))) (G t))
      (hlo : Un_cv (fun n => G (- INR n)) 0) (hhi : Un_cv (fun n => G (INR n)) 1)
    : IsProbabilityMeasure (law unit_uniform (quantile hlo hhi))
    := let i := measurable_quantile hr hlo hhi in isprobabilitymeasure_law unit_uniform (quantile hlo hhi).

  Theorem quantile_law_distribution `{lem : ExcludedMiddle} `{ua : Univalence}
      (hr : forall t, Un_cv (fun n => G (t + / INR (S n))) (G t))
      (hlo : Un_cv (fun n => G (- INR n)) 0) (hhi : Un_cv (fun n => G (INR n)) 1) (t : R)
    : distribution_function (law unit_uniform (quantile hlo hhi)) t = G t.
  Proof.
    pose proof (measurable_quantile hr hlo hhi).
    rewrite distribution_function_law.
    apply unit_uniform_squeeze; [exact (quantile_G_nonneg hlo t) | exact (quantile_G_le_one hhi t) | |].
    - intros u p q. apply (quantile_le hlo hhi); [| exact (Rlt_le_incl _ _ q)].
      exact (p, Rlt_le_trans _ _ _ q (quantile_G_le_one hhi t)).
    - intros u p q s. exact (le_of_quantile_le hr hlo hhi u t (p, q) s).
  Qed.

  (** * 5. Examples *)

  (** Outside [(0, 1)] the quantile is [0]. *)
  Example quantile_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      (hlo : Un_cv (fun n => G (- INR n)) 0) (hhi : Un_cv (fun n => G (INR n)) 1)
      : quantile hlo hhi 0 = 0.
  Proof. apply (quantile_out hlo hhi). intros [p _]. exact (Rlt_irrefl 0 p). Qed.

  Example quantile_one `{lem : ExcludedMiddle} `{ua : Univalence}
      (hlo : Un_cv (fun n => G (- INR n)) 0) (hhi : Un_cv (fun n => G (INR n)) 1)
      : quantile hlo hhi 1 = 0.
  Proof. apply (quantile_out hlo hhi). intros [_ p]. exact (Rlt_irrefl 1 p). Qed.

  (** The law of the quantile gives [(-∞, t]] probability [G t]. *)
  Example quantile_law_ray `{lem : ExcludedMiddle} `{ua : Univalence}
      (hr : forall t, Un_cv (fun n => G (t + / INR (S n))) (G t))
      (hlo : Un_cv (fun n => G (- INR n)) 0) (hhi : Un_cv (fun n => G (INR n)) 1) (t : R)
    : law unit_uniform (quantile hlo hhi) (fun x => Build_HProp (x ≤ t)) = G t
    := (distribution_function_at _ t)^ @ (quantile_law_distribution hr hlo hhi) t.

End QuantileLaw.
