(** Uniqueness in the Riesz–Markov theorem on [[0, 1]]. If two
    probability measures [P] and [Q] on the reals give the same
    [E[f ∘ clamp 0 1]] for every [f] continuous on [[0, 1]], their
    distribution functions agree on [[0, 1)]
    ([riesz_markov_distribution]): for [0 ≤ t < b ≤ 1],
    [1_{x ≤ t} ≤ ramp t b (clamp 0 1 x) ≤ 1_{x ≤ b}], so
    [F_P t ≤ E_P[ramp t b ∘ clamp] = E_Q[ramp t b ∘ clamp] ≤ F_Q b], and
    [F_Q] is right-continuous. When both measures give [[0, 1]] full
    mass, so that [F t = 0] for [t < 0] and [F 1 = 1], the distribution
    functions agree everywhere and the measures on every Borel set
    ([riesz_markov_unique]). So [rm_measure L] is the only such measure
    representing [L] ([rm_measure_unique]).

    Original. The statement is the uniqueness in van Neerven,
    Functional Analysis (arXiv 2112.11166v8), Theorem 4.2, p. 127, read
    for this file, for [X = [0, 1]], a positive functional with
    [L 1 = 1] and measures on the reals with full mass on [[0, 1]]; the
    proof there goes through Lusin approximation, and the route through
    ramps and distribution functions is written here.

    Contents:
    1. Ramps of the clamp between two indicators
    2. Distribution functions on [[0, 1)]
    3. Uniqueness
    4. Examples

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Projective.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import MinMax.
From Quince.Reals Require Import Clamp.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity.
From Quince.Analysis Require Import ExtremeValue.
From Quince.Analysis Require Import LimitOrder.
From Quince.Analysis Require Import SubstitutionOn.
From Quince.Measure Require Import Borel.
From Quince.Measure Require Import IndicatorReal.
From Quince.Probability Require Import ProbabilityMeasure.
From Quince.Probability Require Import LebesgueExpectation.
From Quince.Probability Require Import DistributionFunction.
From Quince.Probability Require Import DistributionUnique.
From Quince.Probability Require Import Ramp.
From Quince.Probability Require Import WeakConvergence.
From Quince.Functional Require Import PositiveFunctional.
From Quince.Functional Require Import RieszMarkov.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. Ramps of the clamp between two indicators *)

Section Indicators.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} (t b : R) (t0 : 0 ≤ t) (tb : t < b)
    (b1 : b ≤ 1).

  Lemma rind_le_ramp_clamp (x : R) : rind (ray_le t) x ≤ ramp t b (clamp 0 1 x).
  Proof.
    destruct (Rle_lt_dec x t) as [h | h].
    - rewrite (rind_in _ x h).
      assert (c : clamp 0 1 x ≤ t).
      { rewrite <- (clamp_id 0 1 t t0 ltac:(linarith)). exact (clamp_mono 0 1 x t h). }
      rewrite (ramp_left t b tb _ c). exact (Rle_refl 1).
    - rewrite (rind_out _ x (fun k => Rlt_not_le _ _ h k)). exact (ramp_nonneg t b _).
  Qed.

  Lemma ramp_clamp_le_rind (x : R) : ramp t b (clamp 0 1 x) ≤ rind (ray_le b) x.
  Proof.
    destruct (Rle_lt_dec x b) as [h | h].
    - rewrite (rind_in _ x h). exact (ramp_le_one t b _).
    - assert (c : b ≤ clamp 0 1 x).
      { rewrite <- (clamp_id 0 1 b ltac:(linarith) b1).
        exact (clamp_mono 0 1 b x (Rlt_le_incl _ _ h)). }
      rewrite (ramp_right t b tb _ c). exact (rind_nonneg _ x).
  Qed.

End Indicators.

(** * 2. Distribution functions on [[0, 1)] *)

Section Distribution.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  Let g (t b : R) : R -> R := fun x => ramp t b (clamp 0 1 x).

  Let continuity_pt_g (t b x : R) : continuity_pt (g t b) x
    := continuity_pt_clamped (ramp t b) 0 1 ltac:(linarith) (continuous_on_ramp t b) x.

  Lemma ramp_clamp_between (P : (R -> HProp) -> R) `{!IsProbabilityMeasure P}
      (t b : R) (t0 : 0 ≤ t) (tb : t < b) (b1 : b ≤ 1)
    : (distribution_function P t ≤ expectation P (g t b))
      * (expectation P (g t b) ≤ distribution_function P b).
  Proof.
    pose proof (measurable_continuous_R (g t b) (continuity_pt_g t b)).
    pose proof (integrable_bounded P (g t b) 1 (fun x => unit_clamp_abs _)).
    pose proof (integrable_prind P (ray_le t) (borel_ray_le t)).
    pose proof (integrable_prind P (ray_le b) (borel_ray_le b)).
    split.
    - refine (Rle_rewrite_l (expectation_rind P (ray_le t) (borel_ray_le t)) _).
      exact (expectation_mono P _ _ (rind_le_ramp_clamp t b t0 tb b1)).
    - refine (Rle_rewrite_r (expectation_rind P (ray_le b) (borel_ray_le b)) _).
      exact (expectation_mono P _ _ (ramp_clamp_le_rind t b t0 tb b1)).
  Qed.

  Context (P Q : (R -> HProp) -> R) `{!IsProbabilityMeasure P} `{!IsProbabilityMeasure Q}.

  Lemma distribution_le_of_clamp
      (h : forall f, continuous_on f 0 1
                     -> expectation P (fun x => f (clamp 0 1 x))
                        = expectation Q (fun x => f (clamp 0 1 x)))
      (t : R) (t0 : 0 ≤ t) (t1 : t < 1)
    : distribution_function P t ≤ distribution_function Q t.
  Proof.
    refine (Un_cv_ge_const _ _ _ (distribution_right_continuous Q t) _). intros n.
    pose proof (Rinv_pos _ (INR_S_pos n)) as hn.
    set (b := Rmin (t + / INR (S n)) ((t + 1) / 2)).
    assert (tb : t < b) by (refine (Rmin_case (fun y => t < y) _ _ _ _); cbn; linarith).
    assert (b1 : b ≤ 1) by (refine (Rle_trans _ _ _ (Rmin_r _ _) _); linarith).
    refine (Rle_trans _ _ _ (fst (ramp_clamp_between P t b t0 tb b1)) _).
    rewrite (h (ramp t b) (continuous_on_ramp t b)).
    refine (Rle_trans _ _ _ (snd (ramp_clamp_between Q t b t0 tb b1)) _).
    exact (distribution_mono Q _ _ (Rmin_l _ _)).
  Qed.

End Distribution.

(** Two probability measures giving the same [E[f ∘ clamp 0 1]] for
    every [f] continuous on [[0, 1]] have the same distribution function
    on [[0, 1)]. *)
Theorem riesz_markov_distribution `{lem : ExcludedMiddle} `{ua : Univalence}
    (P Q : (R -> HProp) -> R) `{!IsProbabilityMeasure P} `{!IsProbabilityMeasure Q}
    (h : forall f, continuous_on f 0 1
                   -> expectation P (fun x => f (clamp 0 1 x))
                      = expectation Q (fun x => f (clamp 0 1 x)))
    (t : R) (t0 : 0 ≤ t) (t1 : t < 1)
  : distribution_function P t = distribution_function Q t.
Proof.
  apply Rle_antisym.
  - exact (distribution_le_of_clamp P Q h t t0 t1).
  - exact (distribution_le_of_clamp Q P (fun f hf => (h f hf)^) t t0 t1).
Qed.

(** * 3. Uniqueness *)

(** With full mass on [[0, 1]], the two measures agree on every Borel
    set. *)
Theorem riesz_markov_unique `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
    (P Q : (R -> HProp) -> R) `{!IsProbabilityMeasure P} `{!IsProbabilityMeasure Q}
    (P0 : forall t, t < 0 -> distribution_function P t = 0)
    (P1 : distribution_function P 1 = 1)
    (Q0 : forall t, t < 0 -> distribution_function Q t = 0)
    (Q1 : distribution_function Q 1 = 1)
    (h : forall f, continuous_on f 0 1
                   -> expectation P (fun x => f (clamp 0 1 x))
                      = expectation Q (fun x => f (clamp 0 1 x)))
    (U : R -> HProp) (mU : measurable_R U)
  : P U = Q U.
Proof.
  refine (measure_eq_of_distribution P Q _ U mU). intros t.
  assert (one : forall S `{!IsProbabilityMeasure S}, distribution_function S 1 = 1 ->
                  1 ≤ t -> distribution_function S t = 1).
  { intros S ? S1 ht. apply Rle_antisym; [exact (distribution_le_one S t) |].
    rewrite <- S1. exact (distribution_mono S _ _ ht). }
  destruct (Rle_lt_dec 0 t) as [t0 | t0].
  - destruct (Rle_lt_dec 1 t) as [t1 | t1].
    + exact (one P _ P1 t1 @ (one Q _ Q1 t1)^).
    + exact (riesz_markov_distribution P Q h t t0 t1).
  - exact (P0 t t0 @ (Q0 t t0)^).
Qed.

(** [rm_measure L] is the only probability measure with full mass on
    [[0, 1]] that represents [L]. *)
Corollary rm_measure_unique `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
    (L : (R -> R) -> R) `{!IsUnitPositive L}
    (Q : (R -> HProp) -> R) `{!IsProbabilityMeasure Q}
    (Q0 : forall t, t < 0 -> distribution_function Q t = 0)
    (Q1 : distribution_function Q 1 = 1)
    (hQ : forall f, continuous_on f 0 1 -> L f = expectation Q (fun x => f (clamp 0 1 x)))
    (U : R -> HProp) (mU : measurable_R U)
  : Q U = rm_measure L U.
Proof.
  refine (riesz_markov_unique Q (rm_measure L) Q0 Q1 _ _ _ U mU).
  - intros t ht. exact (rm_measure_distribution L t @ rm_dist_below L t ht).
  - exact (rm_measure_distribution L 1 @ rm_dist_above L 1 (Rle_refl _)).
  - intros f hf. exact ((hQ f hf)^ @ riesz_markov_unit L f hf).
Qed.

(** * 4. Examples *)

(** The hypotheses on [Q] hold for [rm_measure L] itself, below [0]. *)
Example rm_measure_below `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
    (L : (R -> R) -> R) `{!IsUnitPositive L}
  : distribution_function (rm_measure L) (- 1) = 0.
Proof. exact (rm_measure_distribution L (- 1) @ rm_dist_below L (- 1) ltac:(linarith)). Qed.
