(** Distribution functions. The distribution function of a probability
    measure [Q] on the Borel reals is [t ↦ Q (-∞, t]]; that of a random
    variable is the distribution function of its law, [t ↦ P (f ≤ t)].
    Under Univalence and [ExcludedMiddle] it takes values in [[0, 1]],
    is monotone, is right-continuous, along [t + 1 / (n + 1)], and tends
    to [0] along [-n] and to [1] along [n]. Monotonicity and right
    continuity hold for every finite measure.

    Original; Folland, *Real Analysis*, section 1.5 (the distribution
    function of a finite Borel measure) and section 10.1, for the
    statements. The limits are taken along sequences, as
    Analysis/Sequences states limits; the continuity and limits of the
    measure from Measure/MeasureContinuity give each of them.

    Contents:
    1. The distribution function
    2. Bounds and monotonicity
    3. Right continuity
    4. Limits at infinity

    Layer: Probability.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations HPropLattice CompleteLattice Subsets CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Archimedean.
From Quince.Analysis Require Import Sequences.
From Quince.Measure Require Import SigmaAlgebra FiniteMeasure MeasureMonotone MeasureContinuity
  Borel.
From Quince.Probability Require Import ProbabilityMeasure RandomVariable.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. The distribution function *)

Definition distribution_function `{ua : Univalence}
    (Q : (R -> HProp) -> R) (t : R) : R := Q (ray_le t).

Example distribution_function_at `{ua : Univalence} (Q : (R -> HProp) -> R) (t : R)
  : distribution_function Q t = Q (fun x => Build_HProp (x ≤ t)) := idpath.

Example distribution_function_law `{ua : Univalence}
    {X : Type} (P : (X -> HProp) -> R) (f : X -> R) (t : R)
  : distribution_function (law P f) t = P (fun x => Build_HProp (f x ≤ t)) := idpath.

Section Distribution.

  Context (Q : (R -> HProp) -> R).

  Let F `{ua : Univalence} := distribution_function Q.

  (** * 2. Bounds and monotonicity *)

  Lemma distribution_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure Q} (t : R) : 0 ≤ F t.
  Proof. exact (measure_nonneg _ (borel_ray_le t)). Qed.

  Lemma distribution_le_one `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure Q} (t : R) : F t ≤ 1.
  Proof. exact (prob_le_one Q _ (borel_ray_le t)). Qed.

  Theorem distribution_mono `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsFiniteMeasure0 : !IsFiniteMeasure Q} (s t : R) (p : s ≤ t) : F s ≤ F t.
  Proof.
    exact (measure_mono Q _ _ (borel_ray_le s) (borel_ray_le t)
             (fun x q => Rle_trans x s t q p)).
  Qed.

  (** * 3. Right continuity *)

  Lemma inv_INR_S_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) : / INR (S (S n)) ≤ / INR (S n).
  Proof. exact (Rinv_le_contravar _ _ (INR_S_pos n) (INR_le _ _ (leq_succ_r (leq_refl _)))). Qed.

  Theorem distribution_right_continuous `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsFiniteMeasure0 : !IsFiniteMeasure Q} (t : R)
    : Un_cv (fun n => F (t + / INR (S n))) (F t).
  Proof.
    pose (U := fun n => ray_le (t + / INR (S n))).
    refine (transport (Un_cv _) _
              (measure_continuous_above Q U (fun n => borel_ray_le _) _)).
    - apply (measure_ext Q).
      + intros x a. destruct (Rle_lt_dec x t) as [le | lt]; [exact le |].
        pose proof (archimedes_inv (x - t) (Rlt_minus_pos _ _ lt)) as m.
        strip_truncations. destruct m as [N q]. apply Empty_rec.
        refine (Rlt_not_le _ _ _ (a N)).
        refine (Rlt_rewrite_l _ (Rlt_rewrite_r _ (Rplus_lt_compat_l t _ _ q))); cring_paths.
      + intros x le n. exact (Rle_trans _ _ _ le
          (Rle_plus_nonneg _ _ (Rlt_le_incl _ _ (Rinv_pos _ (INR_S_pos n))))).
    - intros n x le. exact (Rle_trans _ _ _ le (Rplus_le_compat_l t _ _ (inv_INR_S_le n))).
  Qed.

  (** * 4. Limits at infinity *)

  Theorem distribution_lim_neg `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure Q} : Un_cv (fun n => F (- INR n)) 0.
  Proof.
    pose (U := fun n => ray_le (- INR n)).
    refine (transport (Un_cv _) _
              (measure_continuous_above Q U (fun n => borel_ray_le _) _)).
    - refine (_ @ measure_bot (mu := Q)). apply (measure_ext Q).
      + intros x a. pose proof (archimedes (- x)) as m. strip_truncations.
        destruct m as [n q]. refine (Rlt_not_le _ _ _ (a n)).
        refine (Rlt_rewrite_l _ (Rlt_rewrite_r _ (Ropp_lt_contravar _ _ q))); cring_paths.
      + intros x e. destruct e.
    - intros n x le.
      exact (Rle_trans _ _ _ le (Ropp_le_contravar _ _ (INR_le _ _ (leq_succ_r (leq_refl _))))).
  Qed.

  Theorem distribution_lim_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure Q} : Un_cv (fun n => F (INR n)) 1.
  Proof.
    pose (U := fun n => ray_le (INR n)).
    refine (transport (Un_cv _) _
              (measure_continuous_below Q U (fun n => borel_ray_le _) _)).
    - refine (_ @ probability_top (P := Q)). apply (measure_ext Q).
      + intros x _. exact tt.
      + intros x _. pose proof (archimedes x) as m. strip_truncations.
        destruct m as [n q]. exact (tr (n; Rlt_le_incl _ _ q)).
    - intros n x le. exact (Rle_trans _ _ _ le (INR_le _ _ (leq_succ_r (leq_refl _)))).
  Qed.

End Distribution.
