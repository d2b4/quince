(** Bernstein's inequality for plug-in means, with a generative model as
    in [MDP/SampleComplexity]: at a state-action pair [(x, a)], when
    [|g| ≤ K] and the true model's variance of [g] at [(x, a)] is at most
    [v], with [v > 0] and [L ≥ 0], the plug-in mean of [g] is
    [√(2 v L / N) + 4 K L / (3 N)] or more from the true one with
    probability at most [2 e^{-L}]. The draws [g (Y k)] less their mean
    are independent, centred, bounded by [2K], and have variance at most
    [v]. [MDP/SampleComplexityBernstein]'s [prob_dev_bernstein] is the
    case of a rule's backup target, and [MDP/OptimalSampleComplexity]
    uses the case of the optimal value's target at every pair.

    Original, following Azar, Munos and Kappen, "Minimax PAC bounds on
    the sample complexity of reinforcement learning with a generative
    model", Machine Learning 91(3), 2013, read in the authors'
    manuscript hal-00831875v1: lemma 5 (p. 12), Bernstein's inequality
    for the plug-in model's next-state means.

    Contents:
    1. Bernstein's inequality for one pair
    2. Examples

    Layer: MDP.
    Dependencies: PluginMean, SampleComplexity, Pmf, PmfExpectation,
    PmfVariance; Probability BernsteinInequality, Hoeffding, SubGaussian,
    Independence, LebesgueExpectation, ProbabilityMeasure; Measure
    SigmaAlgebra, MeasurableMap, Borel; Analysis Exp, Sqrt; Numbers
    Linarith; Reals Axioms, Derived, Ring, Order, Inequalities, Abs,
    AbsTriangle; Hierarchy Operations, Notations, Orders, RangeSum; HoTT
    Basics, Types, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders RangeSum.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Sqrt.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence
  SubGaussian Hoeffding BernsteinInequality.
From Quince.MDP Require Import Pmf PmfExpectation PmfVariance SampleComplexity PluginMean.
Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
Section PairBernstein.

  Context `{Univalence} `{ExcludedMiddle} {Ω : Type} `{IsSigmaAlgebra Ω}
    (P : (Ω -> HProp) -> R) `{!IsProbabilityMeasure P}.

  Context {X : Type} {A : X -> Type} (t : forall s, A s -> Pmf X).

  Context (n : nat) (Y : forall s, A s -> nat -> Ω -> X)
    (hYm : forall s a (g : X -> R) k, IsMeasurableMap (fun ω => g (Y s a k ω)))
    (hYi : forall s a (g : X -> R), IndependentRVSeq P (fun k ω => g (Y s a k ω)))
    (hYe : forall s a (g : X -> R) k,
           expectation P (fun ω => g (Y s a k ω)) = pmf_expect (t s a) g).

  Local Notation N := (INR (S n)).

  (** * 1. Bernstein's inequality for one pair *)

  Theorem prob_pair_mean_dev_bernstein (g : X -> R) (x : X) (a : A x) (K : R) (hK : 0 ≤ K)
    (hg : forall y, Rabs (g y) ≤ K) (v L : R) (hv : pmf_variance (t x a) g ≤ v)
    (hv0 : 0 < v) (hL : 0 ≤ L)
    : P (abs_ge_event (pair_mean_dev t n Y g x a)
           (sqrt (2 * v * L / N) + 4 * K * L / (3 * N)))
      ≤ 2 * exp (- L).
  Proof.
    rewrite (abs_ge_pair_mean_dev P t n Y hYe g x a).
    (** The centred draws are [h (Y k)] for one function [h]. *)
    set (c := pmf_expect (t x a) g).
    set (h := fun y => g y - c).
    set (f := fun k ω => h (Y x a k ω)).
    assert (ef : centred_sum P (fun k ω => g (Y x a k ω)) (S n)
                 = fun ω => sum_range (fun k => f k ω) (S n)).
    { apply path_forall. intro ω. unfold centred_sum. apply fold_range_ext. intros k _.
      unfold f, h. rewrite (hYe x a g k). reflexivity. }
    rewrite ef.
    pose proof (INR_S_pos n) as hN.
    assert (hc : Rabs c ≤ K) by exact (pmf_expect_abs_bound _ _ _ hg).
    assert (hf : forall k ω, Rabs (f k ω) ≤ K + K).
    { intros k ω. unfold f, h. refine (Rle_trans _ _ _ (Rabs_triang _ _) _).
      rewrite Rabs_Ropp. pose proof (hg (Y x a k ω)). linarith. }
    assert (h0 : forall k, expectation P (f k) = 0).
    { intro k. unfold f. rewrite (hYe x a h k). unfold h.
      rewrite pmf_expect_minus, pmf_expect_const. change (c - c = 0). ring_paths. }
    (** Each draw has variance at most [v]. *)
    assert (hs : bernstein_variance P f (S n) ≤ N * v).
    { unfold bernstein_variance.
      assert (e : sum_range (fun k => expectation P (fun ω => f k ω * f k ω)) (S n)
                  = sum_range (fun _ => pmf_variance (t x a) g) (S n)).
      { apply fold_range_ext. intros k _. unfold f.
        exact (hYe x a (fun y => h y * h y) k). }
      rewrite e, sum_range_const, <- INR_of_nat.
      apply Rmult_le_compat_l; [exact (Rlt_le_incl _ _ hN) | exact hv]. }
    assert (hNv : 0 < N * v) by exact (Rmult_lt_0_compat _ _ hN hv0).
    (** [N] times the radius is [a + cc] with [a² = 2 L N v]. *)
    set (a' := N * sqrt (2 * v * L / N)).
    assert (ha0 : 0 ≤ a') by exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ hN) (sqrt_pos _)).
    assert (ha2 : a' * a' = 2 * L * (N * v)).
    { unfold a'. set (q := sqrt (2 * v * L / N)).
      assert (hx : 0 ≤ 2 * v * L / N).
      { apply Rmult_le_pos; [| exact (Rlt_le_incl _ _ (Rinv_pos _ hN))].
        apply Rmult_le_pos; [| exact hL]. apply Rmult_le_pos; [linarith | linarith]. }
      assert (hq : q * q = 2 * v * L / N) by exact (sqrt_sqrt _ hx).
      transitivity (N * N * (q * q)); [ring_paths |]. rewrite hq.
      field_paths. apply Rlt_Req_neq'. exact hN. }
    set (cc := 4 * K * L / 3).
    assert (h3 : (0 : R) < 3) by linarith.
    assert (h2 : (0 : R) < 2) by linarith.
    assert (hcc : 0 ≤ cc).
    { unfold cc. apply Rmult_le_pos; [| exact (Rlt_le_incl _ _ (Rinv_pos _ h3))].
      apply Rmult_le_pos; [| exact hL]. apply Rmult_le_pos; linarith. }
    assert (eT : N * (sqrt (2 * v * L / N) + 4 * K * L / (3 * N)) = a' + cc).
    { unfold a', cc. field_paths.
      repeat split; apply Rlt_Req_neq'; first [exact h3 | exact hN]. }
    rewrite eT.
    refine (Rle_trans _ _ _ (bernstein_inequality_abs P f (fun k => hYm x a h k)
              (hYi x a h) (K + K) ltac:(linarith) hf h0 (S n) (N * v) hNv hs (a' + cc)
              ltac:(linarith)) _).
    clear ef hf h0 hs hYm hYi hYe hc hg.
    (** The exponent: [L D ≤ T² / 2], with room [a cc / 2]. *)
    set (T := a' + cc).
    set (D := N * v + (K + K) * T / 3).
    assert (hD : 0 < D).
    { unfold D. assert (0 ≤ (K + K) * T / 3).
      { apply Rmult_le_pos; [| exact (Rlt_le_incl _ _ (Rinv_pos _ h3))].
        apply Rmult_le_pos; unfold T; linarith. }
      linarith. }
    assert (e2 : L * (N * v) = a' * a' / 2).
    { rewrite ha2. field_paths. apply Rlt_Req_neq'. exact h2. }
    assert (eD : L * D = a' * a' / 2 + L * ((K + K) * T) / 3).
    { unfold D. rewrite <- e2. ring_paths. }
    assert (key : T * T / 2 - L * D = a' * cc / 2).
    { rewrite eD. unfold T, cc. field_paths.
      repeat split; apply Rlt_Req_neq'; first [exact h3 | exact h2]. }
    assert (hac : 0 ≤ a' * cc / 2).
    { apply Rmult_le_pos;
        [exact (Rmult_le_pos _ _ ha0 hcc) | exact (Rlt_le_incl _ _ (Rinv_pos _ h2))]. }
    assert (hLD : L ≤ T * T / 2 / D).
    { assert (u : L = L * D * / D) by (field_paths; apply Rlt_Req_neq'; exact hD).
      rewrite u. apply Rmult_le_compat_r; [exact (Rlt_le_incl _ _ (Rinv_pos _ hD)) | linarith]. }
    apply Rmult_le_compat_l; [linarith |]. apply exp_le.
    change (- (T * T / 2) / D) with (- (T * T / 2) * / D).
    rewrite (ltac:(ring_paths) : - (T * T / 2) * / D = - (T * T / 2 / D)). linarith.
  Qed.

End PairBernstein.

(** * 2. Examples *)

(** At [L = 0] the radius is [0], and the bound [2] says nothing. *)
Example pair_bernstein_radius_zero (n : nat) (v K : R)
  : sqrt (2 * v * 0 / INR (S n)) + 4 * K * 0 / (3 * INR (S n)) = 0.
Proof.
  rewrite (ltac:(ring_paths) : 2 * v * 0 / INR (S n) = 0), sqrt_0. ring_paths.
Qed.
