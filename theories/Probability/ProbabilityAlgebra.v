(** Algebra of convergence in probability. One lemma carries most of
    it ([close_off]): if [P (B n) → 0] and off [B n] the distance
    [|f n - g n|] is at most [c |f' n - g' n|], then [f n] and [g n]
    are close in probability when [f' n] and [g' n] are, since
    [|f n - g n| > η] lies in [B n] or in [|f' n - g' n| > η / c]. From
    it: sequences equal off such events are close ([close_off_eq]);
    sums of sequences tending to [0] in probability tend to [0]
    ([converges_in_probability_plus_zero]); a sequence tending to [0]
    times one tending to a constant [b₀] tends to [0], off
    [|b n - b₀| > 1] ([converges_in_probability_mult_zero]); and, with
    the clipped inverse [inv_clip h = / max h ½], [g n → 1] gives
    [inv_clip (g n) → 1], as [|inv_clip h - 1| ≤ 2 |h - 1|] everywhere
    ([converges_in_probability_inv_clip]). Events whose probabilities
    tend to [1] have complements whose probabilities tend to [0]
    ([prob_compl_cv]), and unions of two events whose probabilities
    tend to [0] do too ([prob_join_cv]).

    Original, over ConvergenceInProbability; tools for step 4 of the
    route in the repository's hints for section 22, "Maximum likelihood
    (b)".

    Contents:
    1. Events of vanishing probability
    2. Closeness off such events
    3. Sums, products and the clipped inverse
    4. Examples

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders Subsets DecField CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Archimedean Abs AbsTriangle Dist
  MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitAlgebra LimitOrder.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal MeasurableInverse
  Measure MeasureMonotone FiniteMeasure.
From Quince.Probability Require Import ProbabilityMeasure ConvergenceInProbability.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** The inverse of [max h ½]: [/ h] for [h ≥ ½], and [2] below. *)
Definition inv_clip `{lem : ExcludedMiddle} `{ua : Univalence} (h : R) : R := / Rmax h (/ 2).

(** [|/ max h ½ - 1| ≤ 2 |h - 1|]: for [h ≥ ½], [|1/h - 1| = |1 - h| / h];
    below, [|2 - 1| = 1 < 2 |h - 1|]. *)
Lemma inv_clip_dist `{lem : ExcludedMiddle} `{ua : Univalence}
    (h : R) : Rdist (inv_clip h) 1 ≤ 2 * Rdist h 1.
Proof.
  assert (h2 : 0 < / 2) by exact (Rinv_pos _ Rlt_0_2).
  assert (i2 : / / 2 = 2) by exact (Rinv_involutive_pos _ Rlt_0_2).
  pose proof (Rhalf_sum 1) as hs.
  assert (e3 : Rabs (1 - h) = Rabs (h - 1)) by (rewrite <- Rabs_Ropp; apply ap; cring_paths).
  unfold inv_clip, Rdist. destruct (Rle_lt_dec (/ 2) h) as [l | l].
  - rewrite (Rmax_left _ _ l).
    assert (hp : 0 < h) by linarith.
    assert (hz : h <> 0) by (intro z; rewrite z in hp; exact (Rlt_irrefl 0 hp)).
    assert (e : / h - 1 = (1 - h) * / h).
    { assert (e1 : (1 - h) * / h = / h - h / h) by cring_paths.
      rewrite e1, (Rinv_l h hz). reflexivity. }
    rewrite e, Rabs_mult, (Rabs_pos_eq (/ h) (Rlt_le_incl _ _ (Rinv_pos _ hp))).
    assert (le2 : / h ≤ 2) by (rewrite <- i2; exact (Rinv_le_contravar _ _ h2 l)).
    rewrite e3, (Rmult_comm 2). exact (Rmult_le_compat_l _ _ _ (Rabs_pos _) le2).
  - rewrite (Rmax_right _ _ (Rlt_le_incl _ _ l)), i2.
    assert (e : 2 - 1 = 1) by cring_paths. rewrite e, Rabs_R1.
    pose proof (Rle_abs (1 - h)) as k. rewrite e3 in k. linarith.
Qed.

Section ProbabilityAlgebra.

  (** * 1. Events of vanishing probability *)

  Lemma prob_compl_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (E : nat -> X -> HProp) (mE : forall n, is_measurable (E n))
    (pE : Un_cv (fun n => P (E n)) 1)
    : Un_cv (fun n => P (complement (E n))) 0.
  Proof.
    pose proof (CV_minus _ _ _ _ (Un_cv_const 1) pE) as c. cbv beta in c.
    assert (z : 1 - 1 = 0) by cring_paths. rewrite z in c.
    refine (Un_cv_ext _ _ _ _ c). intro n. exact (prob_compl P (E n) (mE n))^.
  Qed.

  Lemma prob_join_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (A B : nat -> X -> HProp) (mA : forall n, is_measurable (A n))
    (mB : forall n, is_measurable (B n)) (pA : Un_cv (fun n => P (A n)) 0)
    (pB : Un_cv (fun n => P (B n)) 0)
    : Un_cv (fun n => P (join (A n) (B n))) 0.
  Proof.
    pose proof (CV_plus _ _ _ _ pA pB) as c. rewrite Rplus_0_r in c.
    refine (Un_cv_squeeze _ _ _ 0 (Un_cv_const 0) c _ _).
    - intro n. exact (measure_nonneg _ (measurable_join _ _ (mA n) (mB n))).
    - intro n. exact (prob_join_le P _ _ (mA n) (mB n)).
  Qed.

  (** * 2. Closeness off such events *)

  Theorem close_off `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (f g f' g' : nat -> X -> R) `{forall n, IsMeasurableMap (f n)}
    `{forall n, IsMeasurableMap (g n)} `{forall n, IsMeasurableMap (f' n)}
    `{forall n, IsMeasurableMap (g' n)} (c : R) (hc : 0 < c)
    (B : nat -> X -> HProp) (mB : forall n, is_measurable (B n)) (pB : Un_cv (fun n => P (B n)) 0)
    (hle : forall n x, ~ B n x -> Rdist (f n x) (g n x) ≤ c * Rdist (f' n x) (g' n x))
    (cl : close_in_probability P f' g')
    : close_in_probability P f g.
  Proof.
    intros eta he.
    assert (hec : 0 < eta / c) by exact (Rdiv_pos _ _ he hc).
    pose (F := fun n => level_gt (fun x => Rdist (f' n x) (g' n x)) (eta / c)).
    assert (mF : forall n, is_measurable (F n)) by (intro n; exact (measurable_far _ _ _ _ _)).
    refine (Un_cv_squeeze _ _ _ 0 (Un_cv_const 0) (prob_join_cv P F B mF mB (cl _ hec) pB) _ _).
    - intro n. exact (measure_nonneg _ (measurable_far _ _ _ _ eta)).
    - intro n.
      refine (measure_mono P _ _ (measurable_far _ _ _ _ eta) (measurable_join _ _ (mF n) (mB n)) _).
      intros x hx. destruct (LEM (B n x) _) as [b | b].
      + exact (tr (inr b)).
      + apply tr, inl. change (eta / c < Rdist (f' n x) (g' n x)).
        pose proof (hle n x b) as k. change (eta < Rdist (f n x) (g n x)) in hx.
        apply (Rmult_lt_reg_l c _ _ hc).
        assert (e : c * (eta / c) = eta).
        { assert (cz : c <> 0) by (intro z; rewrite z in hc; exact (Rlt_irrefl 0 hc)).
          assert (e1 : c * (eta / c) = (c / c) * eta) by cring_paths.
          rewrite e1, (Rinv_l c cz). cring_paths. }
        rewrite e. exact (Rlt_le_trans _ _ _ hx k).
  Qed.

  (** Sequences equal off events of vanishing probability are close. *)
  Corollary close_off_eq `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (f g : nat -> X -> R) `{forall n, IsMeasurableMap (f n)}
    `{forall n, IsMeasurableMap (g n)}
    (B : nat -> X -> HProp) (mB : forall n, is_measurable (B n)) (pB : Un_cv (fun n => P (B n)) 0)
    (heq : forall n x, ~ B n x -> f n x = g n x)
    : close_in_probability P f g.
  Proof.
    intros eta he.
    refine (Un_cv_squeeze _ _ _ 0 (Un_cv_const 0) pB _ _).
    - intro n. exact (measure_nonneg _ (measurable_far _ _ _ _ eta)).
    - intro n. refine (measure_mono P _ _ (measurable_far _ _ _ _ eta) (mB n) _).
      intros x hx. destruct (LEM (B n x) _) as [b | b]; [exact b |].
      change (eta < Rdist (f n x) (g n x)) in hx. rewrite (heq n x b) in hx.
      unfold Rdist in hx. assert (z : g n x - g n x = 0) by cring_paths.
      rewrite z, Rabs_R0 in hx. exact (Empty_rec (Rlt_irrefl 0 (Rlt_trans _ _ _ he hx))).
  Qed.

  (** * 3. Sums, products and the clipped inverse *)

  Theorem converges_in_probability_plus_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (a b : nat -> X -> R)
    `{forall n, IsMeasurableMap (a n)} `{forall n, IsMeasurableMap (b n)}
    (ca : converges_in_probability P a (fun _ => 0)) (cb : converges_in_probability P b (fun _ => 0))
    : converges_in_probability P (fun n x => a n x + b n x) (fun _ => 0).
  Proof.
    intros eta he.
    assert (h2 : 0 < eta / 2) by exact (Rhalf_pos _ he).
    pose (A := fun n => level_gt (fun x => Rdist (a n x) 0) (eta / 2)).
    pose (B := fun n => level_gt (fun x => Rdist (b n x) 0) (eta / 2)).
    assert (mA : forall n, is_measurable (A n)) by (intro n; exact (measurable_far _ _ _ _ _)).
    assert (mB : forall n, is_measurable (B n)) by (intro n; exact (measurable_far _ _ _ _ _)).
    pose proof (fun n => measurable_real_plus (a n) (b n)) as mab.
    refine (Un_cv_squeeze _ _ _ 0 (Un_cv_const 0) (prob_join_cv P A B mA mB (ca _ h2) (cb _ h2)) _ _).
    - intro n. exact (measure_nonneg _ (measurable_far _ _ _ _ eta)).
    - intro n.
      refine (measure_mono P _ _ (measurable_far _ _ _ _ eta) (measurable_join _ _ (mA n) (mB n)) _).
      intros x hx. change (eta < Rdist (a n x + b n x) 0) in hx.
      assert (t : Rdist (a n x + b n x) 0 ≤ Rdist (a n x) 0 + Rdist (b n x) 0).
      { unfold Rdist. assert (e : a n x + b n x - 0 = (a n x - 0) + (b n x - 0)) by cring_paths.
        rewrite e. exact (Rabs_triang _ _). }
      pose proof (Rhalf_sum eta) as hs.
      destruct (Rle_lt_dec (Rdist (a n x) 0) (eta / 2)) as [l | l].
      + apply tr, inr. change (eta / 2 < Rdist (b n x) 0). linarith.
      + exact (tr (inl l)).
  Qed.

  Theorem converges_in_probability_mult_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (a b : nat -> X -> R)
    `{forall n, IsMeasurableMap (a n)} `{forall n, IsMeasurableMap (b n)} (b0 : R)
    (ca : converges_in_probability P a (fun _ => 0)) (cb : converges_in_probability P b (fun _ => b0))
    : converges_in_probability P (fun n x => a n x * b n x) (fun _ => 0).
  Proof.
    pose proof (fun n => measurable_real_mult (a n) (b n)) as mab.
    assert (hc : 0 < 1 + Rabs b0) by (pose proof (Rabs_pos b0); linarith).
    refine (close_off P _ _ a (fun _ _ => 0) (1 + Rabs b0) hc
              (fun n => level_gt (fun x => Rdist (b n x) b0) 1) (fun n => measurable_far _ _ _ _ 1)
              (cb 1 Rlt_0_1) _ ca).
    intros n x nb. assert (l : Rdist (b n x) b0 ≤ 1).
    { destruct (Rle_lt_dec (Rdist (b n x) b0) 1) as [l | l]; [exact l | exact (Empty_rec (nb l))]. }
    unfold Rdist in *.
    assert (e : a n x * b n x - 0 = (a n x - 0) * b n x) by cring_paths. rewrite e, Rabs_mult.
    assert (bb : Rabs (b n x) ≤ 1 + Rabs b0).
    { pose proof (Rabs_triang (b n x - b0) b0) as t.
      assert (e2 : b n x - b0 + b0 = b n x) by cring_paths. rewrite e2 in t. linarith. }
    rewrite (Rmult_comm (1 + Rabs b0)). exact (Rmult_le_compat_l _ _ _ (Rabs_pos _) bb).
  Qed.

  Global Instance measurable_inv_clip `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (g : X -> R) `{!IsMeasurableMap g}
    : IsMeasurableMap (fun x => inv_clip (g x)).
  Proof.
    exact (measurable_real_inv (fun x => Rmax (g x) (/ 2))
             (IsMeasurableMap0 := measurable_real_max g (fun _ => / 2))).
  Qed.

  Theorem converges_in_probability_inv_clip `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (g : nat -> X -> R) `{forall n, IsMeasurableMap (g n)}
    (cg : converges_in_probability P g (fun _ => 1))
    : converges_in_probability P (fun n x => inv_clip (g n x)) (fun _ => 1).
  Proof.
    refine (close_off P _ _ g (fun _ _ => 1) 2 Rlt_0_2 (fun _ => ⊥) (fun _ => measurable_bot) _
              (fun n x _ => inv_clip_dist (g n x)) cg).
    rewrite measure_bot. exact (Un_cv_const 0).
  Qed.

End ProbabilityAlgebra.

(** * 4. Examples *)

(** [inv_clip 1 = 1]. *)
Example inv_clip_one `{lem : ExcludedMiddle} `{ua : Univalence} : inv_clip 1 = 1.
Proof.
  unfold inv_clip. rewrite Rmax_left.
  - exact (decfield_inv_one (A := R)).
  - pose proof (Rhalf_sum 1). pose proof (Rinv_pos _ Rlt_0_2). linarith.
Qed.
