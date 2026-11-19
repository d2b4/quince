(** The square root is measurable: [√x ≤ t] is [x ≤ t²] for [t ≥ 0] and never holds for [t < 0].

    Original over [Analysis/Sqrt] and [Measure/MeasurableReal].

    Contents:
    1. The square root, measurable

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sqrt.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal.

Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. The square root, measurable *)

Section SqrtMeasurable.

  Context {X : Type} `{IsSigmaAlgebra X}.

  (** [√x ≤ t] is [x ≤ t²] for [t ≥ 0] and never holds for [t < 0]. *)
  Lemma measurable_sqrt (f : X -> R) `{!IsMeasurableMap f}
    : IsMeasurableMap (fun x => sqrt (f x)).
  Proof.
    apply measurable_real_of_le. intros t.
    destruct (Rle_lt_dec 0 t) as [ht | ht].
    - refine (measurable_ext (preimage f (ray_le (t * t))) _ _ _ (IsMeasurableMap0 _ (borel_ray_le _))).
      + intros x q; cbn in *. destruct (Rle_lt_dec (f x) 0) as [l | l].
        * assert (s : sqrt (f x) = 0).
          { unfold sqrt. destruct (Rlt_trichotomy 0 (f x)) as [[a | a] | a];
              [destruct (Rlt_not_le _ _ a l) | reflexivity | reflexivity]. }
          rewrite s. exact ht.
        * rewrite <- (sqrt_square t ht). exact (sqrt_le_mono _ _ (Rlt_le_incl _ _ l) q).
      + intros x q; cbn in *. destruct (Rle_lt_dec (f x) 0) as [l | l].
        * pose proof (Rmult_le_pos _ _ ht ht). linarith.
        * rewrite <- (sqrt_sqrt (f x) (Rlt_le_incl _ _ l)).
          pose proof (Rmult_le_compat_l _ _ _ (sqrt_pos (f x)) q).
          pose proof (Rmult_le_compat_r _ _ _ ht q). linarith.
    - refine (measurable_ext ⊥ _ (fun _ e => Empty_rec e) _ measurable_bot).
      intros x q; cbn in q. pose proof (sqrt_pos (f x)). linarith.
  Qed.

End SqrtMeasurable.

End Classical.
