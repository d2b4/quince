(** The sign of a real number: [1] above [0], [-1] below it, [0] at it, as a difference of two
    real indicators. It is measurable and odd, and bounded by [1].

    Original over [Measure/IndicatorReal] and [Measure/MeasurableReal]. No text is followed.

    Contents:
    1. The sign
    2. Examples

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Notations Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity.
From Quince.Measure Require Import MeasurableMap Borel MeasurableReal IndicatorReal.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section RealSign.

  (** * 1. The sign *)

  Definition real_pos_part `{lem : ExcludedMiddle} (u : R) : R := rind (level_gt (fun v => v) 0) u.

  Definition real_neg_part `{lem : ExcludedMiddle} (u : R) : R := rind (level_lt (fun v => v) 0) u.

  Definition real_sign `{lem : ExcludedMiddle} (u : R) : R := real_pos_part u - real_neg_part u.

  Lemma real_sign_pos `{lem : ExcludedMiddle} `{ua : Univalence}
    (u : R) (h : 0 < u) : real_sign u = 1.
  Proof.
    unfold real_sign, real_pos_part, real_neg_part.
    rewrite (rind_in (level_gt (fun v => v) 0) u h),
      (rind_out (level_lt (fun v => v) 0) u (fun l => Rlt_irrefl _ (Rlt_trans _ _ _ l h))).
    cring_paths.
  Qed.

  Lemma real_sign_neg `{lem : ExcludedMiddle} `{ua : Univalence}
    (u : R) (h : u < 0) : real_sign u = -1.
  Proof.
    unfold real_sign, real_pos_part, real_neg_part.
    rewrite (rind_out (level_gt (fun v => v) 0) u (fun l => Rlt_irrefl _ (Rlt_trans _ _ _ l h))),
      (rind_in (level_lt (fun v => v) 0) u h).
    cring_paths.
  Qed.

  Lemma real_sign_zero `{lem : ExcludedMiddle} `{ua : Univalence} : real_sign 0 = 0.
  Proof.
    unfold real_sign, real_pos_part, real_neg_part.
    rewrite (rind_out (level_gt (fun v => v) 0) 0 (Rlt_irrefl _)),
      (rind_out (level_lt (fun v => v) 0) 0 (Rlt_irrefl _)).
    cring_paths.
  Qed.

  (** The three cases of the order, for a sign. *)
  Local Lemma real_sign_cases `{lem : ExcludedMiddle} `{ua : Univalence}
    (P : R -> Type) (u : R) (hp : 0 < u -> P u) (hn : u < 0 -> P u)
    (hz : u = 0 -> P u) : P u.
  Proof.
    destruct (Rle_lt_dec 0 u) as [a | b]; [| exact (hn b)].
    destruct (Rle_lt_dec u 0) as [c | d]; [exact (hz (Rle_antisym _ _ c a)) | exact (hp d)].
  Qed.

  Lemma real_sign_opp `{lem : ExcludedMiddle} `{ua : Univalence}
    (u : R) : real_sign (- u) = - real_sign u.
  Proof.
    refine (real_sign_cases (fun v => real_sign (- v) = - real_sign v) u _ _ _); intros h.
    - rewrite (real_sign_pos u h), (real_sign_neg (- u) ltac:(linarith)). cring_paths.
    - rewrite (real_sign_neg u h), (real_sign_pos (- u) ltac:(linarith)). cring_paths.
    - assert (e : - u = 0) by (rewrite h; cring_paths).
      rewrite e, h, real_sign_zero. cring_paths.
  Qed.

  Lemma real_sign_abs `{lem : ExcludedMiddle} `{ua : Univalence} (u : R) : Rabs (real_sign u) ≤ 1.
  Proof.
    pose proof Rlt_0_1 as p1.
    refine (real_sign_cases (fun v => Rabs (real_sign v) ≤ 1) u _ _ _); intros h.
    - rewrite (real_sign_pos u h), Rabs_R1. exact (Rle_refl _).
    - rewrite (real_sign_neg u h), Rabs_Ropp, Rabs_R1. exact (Rle_refl _).
    - rewrite h, real_sign_zero, Rabs_R0. exact (Rlt_le_incl _ _ p1).
  Qed.

  Global Instance measurable_real_sign `{lem : ExcludedMiddle} `{ua : Univalence}
    : IsMeasurableMap real_sign.
  Proof.
    pose proof (measurable_of_continuity_pt (fun v => v) continuity_pt_id) as m.
    pose proof (measurable_rind _ (measurable_real_gt (fun v => v) 0)) as m1.
    pose proof (measurable_rind _ (measurable_real_lt (fun v => v) 0)) as m2.
    exact (measurable_real_plus _ _ (IsMeasurableMap1 := measurable_real_opp _)).
  Qed.

End RealSign.

(** * 2. Examples *)

Section Examples.

  Example real_pos_part_at_one `{lem : ExcludedMiddle} `{ua : Univalence} : real_pos_part 1 = 1.
  Proof. exact (rind_in (level_gt (fun v => v) 0) 1 Rlt_0_1). Qed.

  Example real_neg_part_at_one `{lem : ExcludedMiddle} `{ua : Univalence} : real_neg_part 1 = 0.
  Proof.
    exact (rind_out (level_lt (fun v => v) 0) 1 (fun l => Rlt_irrefl _ (Rlt_trans _ _ _ l Rlt_0_1))).
  Qed.

  Example real_sign_at_one `{lem : ExcludedMiddle} `{ua : Univalence} : real_sign 1 = 1.
  Proof. exact (real_sign_pos 1 Rlt_0_1). Qed.

End Examples.
