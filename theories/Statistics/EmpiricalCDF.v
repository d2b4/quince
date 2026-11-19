(** The empirical distribution function and its strong law at one
    point. For random variables [f k], the share of [f 0 x, …, f n x] in
    a Borel set [B] is [sample_freq B f n x]; at [B = (-∞, t]] it is the
    empirical distribution function [Fₙ(t)] ([ecdf]), and at
    [B = (-∞, t)] its left version [Fₙ(t-)] ([ecdf_left]).

    For pairwise independent identically distributed [f k], Etemadi's
    strong law applied to the indicators [1_B ∘ f k] gives
    [sample_freq B f n x → P(f 0 ∈ B)] off a null event
    ([sample_freq_cv]); so [Fₙ(t) → F(t)] and [Fₙ(t-) → F(t-)] almost
    surely at each [t] ([ecdf_point], [ecdf_left_point]), with [F(t-)]
    Probability/DistributionQuantile's [left_distribution]: the first step
    of the proof of the Glivenko–Cantelli theorem
    (Statistics/GlivenkoCantelli). The bounds of section 3 are the
    orderings that proof uses: [Fₙ] is nondecreasing, in [[0, 1]], and
    [Fₙ(s) ≤ Fₙ(t-)] for [s < t].

    Original, following Gentle, *Theory of Statistics* (the author's
    PDF ©2000–2025), the proof of Theorem 1.71 (printed p. 136), which
    takes the strong law at each fixed [x] for [Fₙ(x)] and [Fₙ(x-)].

    Contents:
    1. The empirical distribution function
    2. The strong law at one point
    3. Bounds
    4. Examples

    Layer: Statistics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Subsets RangeSum CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel IndicatorReal AlmostEverywhere.
From Quince.Probability Require Import ProbabilityMeasure RandomVariable Independence
  LebesgueExpectation DistributionFunction DistributionQuantile Etemadi NullEvents.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. The empirical distribution function *)

(** The share of [f 0 x, …, f n x] in [B]. *)
Definition sample_freq `{lem : ExcludedMiddle} `{ua : Univalence}
    {X : Type} (B : R -> HProp) (f : nat -> X -> R)
  (n : nat) (x : X) : R
  := sum_range (fun k => rind B (f k x)) (S n) * / INR (S n).

(** [Fₙ(t)], the share of the sample at most [t]. *)
Definition ecdf `{lem : ExcludedMiddle} `{ua : Univalence}
    {X : Type} (f : nat -> X -> R) (n : nat) (t : R) (x : X) : R
  := sample_freq (ray_le t) f n x.

(** [Fₙ(t-)], the share of the sample below [t]. *)
Definition ecdf_left `{lem : ExcludedMiddle} `{ua : Univalence}
    {X : Type} (f : nat -> X -> R) (n : nat) (t : R) (x : X)
  : R
  := sample_freq (ray_lt t) f n x.

(** * 2. The strong law at one point *)

Section Sample.

  (** Off a null event, the share of the sample in [B] converges to
      [P(f 0 ∈ B)]. *)
  Theorem sample_freq_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (f : nat -> X -> R)
      (hm : forall k, IsMeasurableMap (f k))
      (hind : forall i j, i <> j -> IndependentRV P (f i) (f j))
      (hlaw : forall k, law P (f k) = law P (f 0%nat)) (B : R -> HProp) (mB : measurable_R B)
    : ae (pmeasure P) (fun x => Un_cv (fun n => sample_freq B f n x) (law P (f 0%nat) B)).
  Proof.
    pose proof (measurable_rind B mB) as mg.
    assert (hi : forall i j, i <> j
                 -> IndependentRV P (fun x => rind B (f i x)) (fun x => rind B (f j x))).
    { intros i j ne A C mA mC. exact (hind i j ne _ _ (mg A mA) (mg C mC)). }
    assert (hl : forall k, law P (fun x => rind B (f k x)) = law P (fun x => rind B (f 0%nat x))).
    { intro k. exact (ap (fun Q => fun U => Q (preimage (rind B) U)) (hlaw k)). }
    pose proof (measurable_preimage (f := f 0%nat) B mB) as m0.
    pose proof (integrable_prind P _ m0) as i0.
    refine (ae_mono _ _ _ _ (etemadi P (fun k x => rind B (f k x)) _ hi hl)). intros x cv.
    exact (transport (Un_cv _) (expectation_rind P _ m0) cv).
  Qed.

  (** [Fₙ(t) → F(t)] almost surely. *)
  Corollary ecdf_point `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (f : nat -> X -> R)
      (hm : forall k, IsMeasurableMap (f k))
      (hind : forall i j, i <> j -> IndependentRV P (f i) (f j))
      (hlaw : forall k, law P (f k) = law P (f 0%nat)) (t : R)
    : ae (pmeasure P) (fun x => Un_cv (fun n => ecdf f n t x) (distribution_function (law P (f 0%nat)) t)).
  Proof. exact (sample_freq_cv P f hm hind hlaw (ray_le t) (borel_ray_le t)). Qed.

  (** [Fₙ(t-) → F(t-)] almost surely. *)
  Corollary ecdf_left_point `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (f : nat -> X -> R)
      (hm : forall k, IsMeasurableMap (f k))
      (hind : forall i j, i <> j -> IndependentRV P (f i) (f j))
      (hlaw : forall k, law P (f k) = law P (f 0%nat)) (t : R)
    : ae (pmeasure P) (fun x => Un_cv (fun n => ecdf_left f n t x) (left_distribution (law P (f 0%nat)) t)).
  Proof. exact (sample_freq_cv P f hm hind hlaw (ray_lt t) (borel_ray_lt t)). Qed.

End Sample.

(** * 3. Bounds *)

Section Bounds.

  Lemma sample_freq_mono `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (f : nat -> X -> R) (n : nat) (x : X) (B C : R -> HProp) (h : forall y, B y -> C y)
    : sample_freq B f n x ≤ sample_freq C f n x.
  Proof.
    apply Rmult_le_compat_r; [exact (Rlt_le_incl _ _ (Rinv_pos _ (INR_S_pos n))) |].
    apply sum_range_le. intros k _. exact (rind_mono B C _ (h _)).
  Qed.

  Lemma sample_freq_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (f : nat -> X -> R) (n : nat) (x : X) (B : R -> HProp) : 0 ≤ sample_freq B f n x.
  Proof.
    apply Rmult_le_pos; [| exact (Rlt_le_incl _ _ (Rinv_pos _ (INR_S_pos n)))].
    apply sum_range_nonneg. intros k _. exact (rind_nonneg _ _).
  Qed.

  Lemma sample_freq_le_one `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (f : nat -> X -> R) (n : nat) (x : X) (B : R -> HProp) : sample_freq B f n x ≤ 1.
  Proof.
    pose proof (sum_range_le (fun k => rind B (f k x)) (fun _ => 1) (S n)
                  (fun k _ => rind_le_one _ _)) as s.
    rewrite sum_range_const, Rmult_1_r, <- INR_of_nat in s.
    pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ (INR_S_pos n))) s) as m.
    unfold sample_freq. refine (Rle_trans _ _ _ m (Rle_of_eq _ _ _)).
    cfield_paths. exact (Rlt_neq _ (INR_S_pos n)).
  Qed.

  Lemma ecdf_mono `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (f : nat -> X -> R) (n : nat) (x : X)
      (s t : R) (p : s ≤ t) : ecdf f n s x ≤ ecdf f n t x.
  Proof. exact (sample_freq_mono f n x _ _ (fun y q => Rle_trans _ _ _ q p)). Qed.

  Lemma ecdf_le_left `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (f : nat -> X -> R) (n : nat) (x : X)
      (s t : R) (p : s < t) : ecdf f n s x ≤ ecdf_left f n t x.
  Proof. exact (sample_freq_mono f n x _ _ (fun y q => Rle_lt_trans _ _ _ q p)). Qed.

End Bounds.

(** * 4. Examples *)

(** One draw: the share is the indicator of the first. *)
Example sample_freq_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    {X : Type} (B : R -> HProp) (f : nat -> X -> R) (x : X)
  : sample_freq B f 0 x = (0 + rind B (f 0%nat x)) * / INR 1 := idpath.

Example ecdf_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    {X : Type} (f : nat -> X -> R) (t : R) (x : X)
  : ecdf f 0 t x = (0 + rind (fun y => Build_HProp (y ≤ t)) (f 0%nat x)) * / INR 1 := idpath.

Example ecdf_left_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    {X : Type} (f : nat -> X -> R) (t : R) (x : X)
  : ecdf_left f 0 t x = (0 + rind (fun y => Build_HProp (y < t)) (f 0%nat x)) * / INR 1
  := idpath.
