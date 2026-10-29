(** McDiarmid's bounded-differences inequality with the sharp constant.
    For an independent sequence [f] and a measurable [g] that reads only
    the coordinates below [n] and changes by at most [c i > 0] when
    coordinate [i] alone changes,
    [P (g (f ·) - E g (f ·) ≥ t) ≤ e^{-2t² / Σ_{i<n} c_i²}]. Each step
    of the Doob martingale multiplies the moment generating function by
    at most [e^{λ² c_k² / 8}] (Probability/McDiarmidIncrement's
    [mgf_step]); by induction [g (f ·) - E g (f ·)] is sub-Gaussian
    with proxy [Σ c_i² / 4] ([mcdiarmid_subgaussian]), and its tail
    bound is the theorem ([mcdiarmid]).

    Original, following van Handel, Probability in High Dimension (APC
    550 notes, Princeton, version of 2016-12-21), section 3.2,
    Corollary 3.9 and Theorem 3.11 (p. 52).

    Contents:
    1. McDiarmid's inequality

    Layer: Probability.
    Dependencies: McDiarmid, McDiarmidIncrement, DoobProcess,
    SubGaussian, Independence, MarkovIntegral, LebesgueExpectation,
    ProbabilityMeasure; Measure MeasurableReal, SequenceSigma,
    ProductSigma, MeasurableMap, Borel, SigmaAlgebra; Analysis Exp,
    HoeffdingBound; Numbers Linarith; Reals Axioms, Derived, Ring,
    Order, Inequalities, Abs; Hierarchy Operations, Notations, RangeSum,
    Projective; HoTT Basics, Types, Truncations, ExcludedMiddle,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations RangeSum Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs.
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

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (f : nat -> X -> R) (hm : forall k, IsMeasurableMap (f k)) (hi : IndependentRVSeq P f)
    (n : nat) (c : nat -> R) (g : (nat -> R) -> R)
    (mg : IsMeasurableMap g)
    (gn : forall y y', (forall j, (j < n)%nat -> y j = y' j) -> g y = g y')
    (gc : forall i y y', (forall j, j <> i -> y j = y' j) -> Rabs (g y - g y') ≤ c i)
    (hc : forall k, 0 < c k).

  Local Notation mu := (pmeasure P).
  Local Notation gB := (Rabs (g (fun _ => 0)) + sum_range c n).
  Local Notation Z := (doob P f g).
  Local Notation EZ := (expectation P (fun w => g (sample f w))).


  (** * 1. McDiarmid's inequality *)

  Local Notation width m := (sum_range (fun k => c k * c k) m).

  Theorem mcdiarmid_mgf (lam : R) (m : nat)
    : expectation P (fun x => exp (lam * (Z m x - EZ))) ≤ exp (lam * lam * (width m / 4) / 2).
  Proof.
    induction m as [| m IH].
    - assert (q : (fun x => exp (lam * (Z 0 x - EZ))) = (fun _ : X => 1)).
      { apply path_forall. intros x. rewrite (doob_zero P f g x).
        assert (z : lam * (EZ - EZ) = 0) by ring_paths. rewrite z. exact exp_0. }
      rewrite q, (expectation_const P).
      assert (z : lam * lam * (width 0 / 4) / 2 = 0).
      { change (lam * lam * (0 / 4) / 2 = 0). ring_paths. }
      rewrite z, exp_0. exact (Rle_refl _).
    - refine (Rle_trans _ _ _ (mgf_step P f hm hi n c g mg gn gc hc m lam) _).
      refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (exp_pos _)) IH) _).
      rewrite <- exp_plus.
      assert (z : lam * lam * (c m * c m / 4) / 2 + lam * lam * (width m / 4) / 2
                  = lam * lam * (width (S m) / 4) / 2).
      { change (width (S m)) with (width m + c m * c m). ring_paths. }
      rewrite z. exact (Rle_refl _).
  Qed.

  Lemma deviation_end (x : X) : deviation P f g x = Z n x - EZ.
  Proof. unfold deviation. rewrite (doob_end P f n g gn x). reflexivity. Qed.

  Local Instance measurable_deviation : IsMeasurableMap (deviation P f g).
  Proof.
    rewrite (path_forall _ _ deviation_end).
    exact (measurable_real_plus _ _ (IsMeasurableMap0 := measurable_doob P f hm n c g mg gn gc n)).
  Qed.

  Theorem mcdiarmid_subgaussian : SubGaussian P (deviation P f g) (width n / 4).
  Proof.
    intros lam. rewrite (path_forall _ _ deviation_end).
    pose proof (measurable_exp_scal lam (fun x => Z n x - EZ)
                  (IsMeasurableMap0 := measurable_real_plus _ _
                     (IsMeasurableMap0 := measurable_doob P f hm n c g mg gn gc n))) as m.
    refine (integrable_between P _ 0 (exp (lam * (- gB - EZ)) + exp (lam * (gB - EZ))) _,
            mcdiarmid_mgf lam n).
    intros x. pose proof (doob_at_bounded P f hm n c g mg gn gc n (sample f x)).
    pose proof (Rle_abs (Z n x)). pose proof (Rle_abs (- Z n x)). rewrite Rabs_Ropp in *.
    split; [exact (Rlt_le_incl _ _ (exp_pos _)) |]. apply exp_between; unfold doob in *; linarith.
  Qed.

  (** McDiarmid's inequality: [P (g (f ·) - E g (f ·) ≥ t) ≤ e^{-2t² / Σ c_i²}]. *)
  Theorem mcdiarmid (hw : 0 < width n) (t : R) (ht : 0 ≤ t)
    : P (ge_event (deviation P f g) t) ≤ exp (- (2 * (t * t)) / width n).
  Proof.
    assert (p4 : (0 : R) < 4) by linarith.
    assert (h4 : 0 < width n / 4) by exact (Rmult_lt_0_compat _ _ hw (Rinv_pos _ p4)).
    pose proof (subgaussian_tail P _ _ h4 mcdiarmid_subgaussian t ht) as q.
    assert (z : - (t * t) / (2 * (width n / 4)) = - (2 * (t * t)) / width n).
    { field_paths. repeat split; first [exact (Rlt_Req_neq' _ hw) | apply Rlt_Req_neq';
        repeat apply Rmult_lt_0_compat; first [exact Rlt_0_2 | exact p4]]. }
    rewrite z in q. exact q.
  Qed.

End Sharp.
