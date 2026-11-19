(** McDiarmid's bounded-differences inequality with the sharp constant.
    For an independent sequence [f] of variables in a measurable space
    [Z] (real random variables are the case [Z := R]), a point [z0] of
    [Z], and a measurable [g : (nat -> Z) -> R] that reads only
    the coordinates below [n] and changes by at most [c i > 0] when
    coordinate [i] alone changes,
    [P (g (f ·) - E g (f ·) ≥ t) ≤ e^{-2t² / Σ_{i<n} c_i²}]. Each step
    of the Doob martingale multiplies the moment generating function by
    at most [e^{λ² c_k² / 8}] (Probability/McDiarmidIncrement's
    [mgf_step]); by induction [g (f ·) - E g (f ·)] is sub-Gaussian
    with proxy [Σ c_i² / 4] ([mcdiarmid_subgaussian]), and its tail
    bound is the theorem ([mcdiarmid_at]). The point [z0] only bounds
    [g]; the tail is a proposition and a probability space is merely
    inhabited (ProbabilityMeasure's [probability_merely]), so
    [mcdiarmid] takes [z0] from the sample.

    Original, following van Handel, Probability in High Dimension (APC
    550 notes, Princeton, version of 2016-12-21), section 3.2,
    Theorem 3.11 (p. 52), both its sub-Gaussian bound and its tail, the
    tail for [t ≥ 0]; it assumes [c i > 0] for every [i] (and
    [Σ_{i<n} c_i² > 0] for the tail), which the theorem does not. The
    proof's use of Corollary 3.9 (p. 51) is replaced by the step in
    Probability/McDiarmidIncrement, for the Doob martingale only.

    Contents:
    1. McDiarmid's inequality

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations RangeSum Projective CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp HoeffdingBound.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ProductSigma SequenceSigma
  MeasurableReal.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation MarkovIntegral
  Independence SubGaussian DoobProcess McDiarmid McDiarmidIncrement.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_prod.
#[local] Existing Instance issigmaalgebra_prod.
#[local] Existing Instance measurable_seq.
#[local] Existing Instance issigmaalgebra_seq.

Section Sharp.

  Context `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R) {Z : Type}
    `{IsSigmaAlgebra Z} (f : nat -> X -> Z) (hm : forall k, IsMeasurableMap (f k))
    (hi : IndependentSeq P f) (n : nat) (c : nat -> R) (g : (nat -> Z) -> R)
    (gn : forall y y', (forall j, (j < n)%nat -> y j = y' j) -> g y = g y') (hc : forall k, 0 < c k).

  Local Notation mu := (pmeasure P).
  Local Notation D := (doob P f g).
  Local Notation EZ := (expectation P (fun w => g (sample f w))).


  (** * 1. McDiarmid's inequality *)

  Local Notation width m := (sum_range (fun k => c k * c k) m).

  (** The bounds below go through [g]'s value at a constant sequence
      [z0]. *)
  Section Point.

  Context (z0 : Z).

  Local Notation gB := (Rabs (g (fun _ => z0)) + sum_range c n).

  Theorem mcdiarmid_mgf `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (mg : IsMeasurableMap g)
      (gc : forall i y y', (forall j, j <> i -> y j = y' j) -> Rabs (g y - g y') ≤ c i)
      (lam : R) (m : nat)
    : expectation P (fun x => exp (lam * (D m x - EZ))) ≤ exp (lam * lam * (width m / 4) / 2).
  Proof.
    induction m as [| m IH].
    - assert (q : (fun x => exp (lam * (D 0 x - EZ))) = (fun _ : X => 1)).
      { apply path_forall. intros x. rewrite (doob_zero P f g x).
        assert (z : lam * (EZ - EZ) = 0) by cring_paths. rewrite z. exact exp_0. }
      rewrite q, (expectation_const P).
      assert (z : lam * lam * (width 0 / 4) / 2 = 0).
      { change (lam * lam * (0 / 4) / 2 = 0). cring_paths. }
      rewrite z, exp_0. exact (Rle_refl _).
    - refine (Rle_trans _ _ _ (mgf_step P f hm hi z0 n c g mg gn gc hc m lam) _).
      refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (exp_pos _)) IH) _).
      rewrite <- exp_plus.
      assert (z : lam * lam * (c m * c m / 4) / 2 + lam * lam * (width m / 4) / 2
                  = lam * lam * (width (S m) / 4) / 2).
      { change (width (S m)) with (width m + c m * c m). cring_paths. }
      rewrite z. exact (Rle_refl _).
  Qed.

  Lemma deviation_end `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (x : X) : deviation P f g x = D n x - EZ.
  Proof. unfold deviation. rewrite (doob_end P f n g gn x). reflexivity. Qed.

  Local Instance measurable_deviation `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (mg : IsMeasurableMap g)
      (gc : forall i y y', (forall j, j <> i -> y j = y' j) -> Rabs (g y - g y') ≤ c i)
      : IsMeasurableMap (deviation P f g).
  Proof.
    rewrite (path_forall _ _ deviation_end).
    exact (measurable_real_plus _ _ (IsMeasurableMap0 := measurable_doob P f hm z0 n c g mg gn gc n)).
  Qed.

  Theorem mcdiarmid_subgaussian `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (mg : IsMeasurableMap g)
      (gc : forall i y y', (forall j, j <> i -> y j = y' j) -> Rabs (g y - g y') ≤ c i)
      : SubGaussian P (deviation P f g) (width n / 4).
  Proof.
    intros lam. rewrite (path_forall _ _ deviation_end).
    pose proof (measurable_exp_scal lam (fun x => D n x - EZ)
                  (IsMeasurableMap0 := measurable_real_plus _ _
                     (IsMeasurableMap0 := measurable_doob P f hm z0 n c g mg gn gc n))) as m.
    refine (integrable_between P _ 0 (exp (lam * (- gB - EZ)) + exp (lam * (gB - EZ))) _,
            (mcdiarmid_mgf mg gc) lam n).
    intros x. pose proof (doob_at_bounded P f hm z0 n c g mg gn gc n (sample f x)).
    pose proof (Rle_abs (D n x)). pose proof (Rle_abs (- D n x)). rewrite Rabs_Ropp in *.
    split; [exact (Rlt_le_incl _ _ (exp_pos _)) |]. apply exp_between; unfold doob in *; linarith.
  Qed.

  Theorem mcdiarmid_at `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (mg : IsMeasurableMap g)
      (gc : forall i y y', (forall j, j <> i -> y j = y' j) -> Rabs (g y - g y') ≤ c i)
      (hw : 0 < width n) (t : R) (ht : 0 ≤ t)
    : P (ge_event (deviation P f g) t) ≤ exp (- (2 * (t * t)) / width n).
  Proof.
    assert (p4 : (0 : R) < 4) by linarith.
    assert (h4 : 0 < width n / 4) by exact (Rmult_lt_0_compat _ _ hw (Rinv_pos _ p4)).
    pose proof (measurable_deviation mg gc).
    pose proof (subgaussian_tail P _ _ h4 (mcdiarmid_subgaussian mg gc) t ht) as q.
    assert (z : - (t * t) / (2 * (width n / 4)) = - (2 * (t * t)) / width n).
    { cfield_paths. repeat split; first [exact (Rlt_neq _ hw) | apply Rlt_neq;
        repeat apply Rmult_lt_0_compat; first [exact Rlt_0_2 | exact p4]]. }
    rewrite z in q. exact q.
  Qed.

  End Point.

  (** McDiarmid's inequality: [P (g (f ·) - E g (f ·) ≥ t) ≤ e^{-2t² / Σ c_i²}].
      The tail is a proposition and [X] is merely inhabited, so [z0]
      may be taken from the sample. *)
  Theorem mcdiarmid `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (mg : IsMeasurableMap g)
      (gc : forall i y y', (forall j, j <> i -> y j = y' j) -> Rabs (g y - g y') ≤ c i)
      (hw : 0 < width n) (t : R) (ht : 0 ≤ t)
    : P (ge_event (deviation P f g) t) ≤ exp (- (2 * (t * t)) / width n).
  Proof.
    pose proof (probability_merely P) as x. strip_truncations.
    exact (mcdiarmid_at (f 0%nat x) mg gc hw t ht).
  Qed.

End Sharp.
