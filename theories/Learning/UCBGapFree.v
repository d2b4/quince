(** The gap-free pseudo-regret bound of UCB on a stochastic bandit with
    [K = k + 1] arms, each arm's rewards independent and
    [1]-sub-Gaussian about its mean [μ_i], and [Δ_i = μ_* - μ_i]: with
    [δ = 1/n²] and [n ≥ 2],
    [Σ_i Δ_i E T_i(n) ≤ 8 √(n K ln n) + 3 Σ_i Δ_i].

    Original, following Lattimore and Szepesvári, Bandit Algorithms
    (Cambridge University Press, 2020), authors' free online edition:
    Theorem 7.2 and its proof, p. 108 (read on the rendered page). For
    any threshold [Δ > 0], an arm with [Δ_i < Δ] costs at most
    [Δ E T_i(n)], and one with [Δ_i ≥ Δ] at most
    [3 Δ_i + 16 ln n / Δ_i ≤ 3 Δ_i + 16 ln n / Δ] by
    [UCBRegret.ucb_arm_regret]; the counts sum to [n]
    ([UCB.ucb_counts_sum]), so the pseudo-regret is at most
    [n Δ + 16 K ln n / Δ + 3 Σ_i Δ_i]. The book's choice
    [Δ = √(16 K ln n / n)] is written [4 √(n K ln n) / n] here. As in
    [UCBRegret], the bound is on the pseudo-regret, which the book
    equates with the regret by its Lemma 4.5 ([UCBDecomposition]).

    Contents:
    1. The pseudo-regret below and above a threshold
    2. Theorem 7.2, for the pseudo-regret

    Layer: Learning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Ln Sqrt.
From Quince.Combinatorics Require Import FiniteSum FiniteSumRing ListSum.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel Integrable IntegralLinear.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence
  SubGaussian.
From Quince.Learning Require Import ExploreCommit UCB UCBCounts UCBRegret.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** The side conditions [cfield_paths] leaves: numerals and the named
    nonzero hypotheses. *)
Local Ltac nonzero :=
  repeat split; try assumption; apply Rlt_neq;
  repeat first [apply Rmult_lt_0_compat | apply Rplus_lt_0_compat];
  first [exact Rlt_0_1 | assumption].

Section GapFree.

  Context {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R) (k : nat) (mu : Fin (S k) -> R)
    (best : Fin (S k)) (hbest : forall j, mu j ≤ mu best) (rw : Fin (S k) -> nat -> X -> R).

  (** * 1. The pseudo-regret below and above a threshold *)

  (** The expected count of arm [i] after [n] rounds. *)
  Local Notation ET n i
    := (expectation P (fun x => INR (ucb_counts (/ (INR n * INR n)) (table k rw x) n i))).

  (** The expected counts sum to [n]. *)
  Lemma expect_counts_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (mrw : forall i s, IsMeasurableMap (rw i s))
      (n : nat) : sum_fin (S k) (fun i => ET n i) = INR n.
  Proof.
    assert (hi : forall i, IsIntegrable (pmeasure P)
        (fun x => INR (ucb_counts (/ (INR n * INR n)) (table k rw x) n i))).
    { intro i. pose proof (measurable_count k (/ (INR n * INR n)) rw mrw n i).
      refine (integrable_bounded P _ (INR n) _). intro x.
      rewrite (Rabs_right _ (INR_nonneg _)). exact (INR_le _ _ (ucb_counts_le _ _ _ _)). }
    refine ((integral_sum_fin (pmeasure P) (S k) _ hi)^ @ _).
    refine (ap (expectation P) (path_forall _ _ (fun x => ucb_counts_sum _ _ n)) @ _).
    exact (expectation_const P _).
  Qed.

  (** One arm, for any threshold [D > 0]:
      [Δ_i E T_i(n) ≤ D E T_i(n) + 3 Δ_i + 16 ln n / D]. *)
  Lemma ucb_arm_threshold `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (mrw : forall i s, IsMeasurableMap (rw i s)) (hind : forall i, IndependentRVSeq P (rw i))
      (hsg : forall i s, SubGaussian P (fun x => rw i s x - mu i) 1)
      (n : nat) (hn : (1 < n)%nat) (D : R) (hD : 0 < D) (i : Fin (S k))
    : gap mu best i * ET n i ≤ D * ET n i + (3 * gap mu best i + 4 * 4 * ln (INR n) / D).
  Proof.
    set (G := gap mu best i). set (E := ET n i). set (L := ln (INR n)).
    assert (hE : 0 ≤ E) by exact (expectation_nonneg P _ (fun x => INR_nonneg _)).
    assert (hG : 0 ≤ G) by (unfold G, gap; pose proof (hbest i); linarith).
    assert (hL : 0 < L).
    { pose proof (INR_lt 1 n hn) as h. change (1 + 0 < INR n) in h.
      pose proof (ln_increasing 1 (INR n) Rlt_0_1 ltac:(linarith)) as h'.
      rewrite ln_1 in h'. exact h'. }
    assert (h4 : (0 : R) < 4) by (pose proof Rlt_0_1; linarith).
    assert (hLD : 0 ≤ 4 * 4 * L / D).
    { apply Rlt_le_incl.
      apply Rmult_lt_0_compat; [repeat apply Rmult_lt_0_compat; assumption | exact (Rinv_pos _ hD)]. }
    destruct (Rle_lt_dec D G) as [l | l].
    - assert (hg : 0 < G) by linarith.
      pose proof (ucb_arm_regret P k mu best rw mrw hind hsg n hn i hg) as hr. fold G E L in hr.
      assert (h1 : 4 * 4 * L / G ≤ 4 * 4 * L / D).
      { refine (Rmult_le_compat_l _ _ _ _ (Rinv_le_contravar _ _ hD l)).
        apply Rlt_le_incl. repeat apply Rmult_lt_0_compat; assumption. }
      assert (h2 : 0 ≤ D * E) by exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ hD) hE).
      linarith.
    - assert (h1 : G * E ≤ D * E) by exact (Rmult_le_compat_r _ _ _ hE (Rlt_le_incl _ _ l)).
      linarith.
  Qed.

  (** All arms, for any threshold [D > 0]:
      [Σ_i Δ_i E T_i(n) ≤ n D + 16 K ln n / D + 3 Σ_i Δ_i]. *)
  Theorem ucb_regret_threshold `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (mrw : forall i s, IsMeasurableMap (rw i s)) (hind : forall i, IndependentRVSeq P (rw i))
      (hsg : forall i s, SubGaussian P (fun x => rw i s x - mu i) 1)
      (n : nat) (hn : (1 < n)%nat) (D : R) (hD : 0 < D)
    : sum_fin (S k) (fun i => gap mu best i * ET n i)
      ≤ INR n * D + INR (S k) * (4 * 4 * ln (INR n) / D) + 3 * sum_fin (S k) (gap mu best).
  Proof.
    refine (Rle_trans _ _ _ (sum_fin_le _ _ _ (ucb_arm_threshold mrw hind hsg n hn D hD)) _).
    rewrite (sum_fin_plus _ (fun i => D * ET n i)), (sum_fin_plus _ (fun i => 3 * gap mu best i)).
    rewrite <- (sum_fin_mult_l D), <- (sum_fin_mult_l 3), sum_fin_const, (expect_counts_sum mrw),
      <- (INR_of_nat (S k)).
    refine (Rle_rewrite_l
              (x := INR n * D + INR (S k) * (4 * 4 * ln (INR n) / D)
                    + 3 * sum_fin (S k) (gap mu best)) _ (Rle_refl _)).
    cring_paths.
  Qed.

  (** * 2. Theorem 7.2, for the pseudo-regret *)

  (** Theorem 7.2, for the pseudo-regret: with [δ = 1/n²],
      [Σ_i Δ_i E T_i(n) ≤ 8 √(n K ln n) + 3 Σ_i Δ_i]. *)
  Theorem ucb_regret_gap_free `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (mrw : forall i s, IsMeasurableMap (rw i s)) (hind : forall i, IndependentRVSeq P (rw i))
      (hsg : forall i s, SubGaussian P (fun x => rw i s x - mu i) 1) (n : nat) (hn : (1 < n)%nat)
    : sum_fin (S k) (fun i => gap mu best i * ET n i)
      ≤ 8 * sqrt (INR n * INR (S k) * ln (INR n)) + 3 * sum_fin (S k) (gap mu best).
  Proof.
    set (N := INR n). set (K := INR (S k)). set (L := ln N).
    assert (hN : 1 < N).
    { pose proof (INR_lt 1 n hn) as h. change (1 + 0 < N) in h. linarith. }
    assert (hN0 : 0 < N) by linarith.
    assert (hL : 0 < L).
    { pose proof (ln_increasing 1 N Rlt_0_1 hN) as h. rewrite ln_1 in h. exact h. }
    assert (hK : 0 < K) by exact (INR_S_pos k).
    assert (hNKL : 0 < N * K * L) by (repeat apply Rmult_lt_0_compat; assumption).
    set (s := sqrt (N * K * L)).
    assert (hs0 : 0 < s) by exact (sqrt_lt_pos _ hNKL).
    assert (hss : s * s = N * K * L) by exact (sqrt_sqrt _ (Rlt_le_incl _ _ hNKL)).
    assert (h4 : (0 : R) < 4) by (pose proof Rlt_0_1; linarith).
    (* The book's [Δ = √(16 K ln n / n)]. *)
    set (D := 4 * s / N).
    assert (hD : 0 < D).
    { apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; assumption | exact (Rinv_pos _ hN0)]. }
    refine (Rle_trans _ _ _ (ucb_regret_threshold mrw hind hsg n hn D hD) _).
    pose proof (Rlt_neq _ hN0) as hN0'. pose proof (Rlt_neq _ hs0) as hs0'.
    assert (e1 : N * D = 4 * s) by (unfold D; cfield_paths; exact hN0').
    assert (e2 : K * (4 * 4 * L / D) = 4 * s).
    { unfold D. refine (_ @ (_ : 4 * (N * K * L) / s = 4 * s)).
      - cfield_paths. nonzero.
      - rewrite <- hss. cfield_paths. exact hs0'. }
    rewrite e1, e2.
    refine (Rle_rewrite_l (x := 8 * s + 3 * sum_fin (S k) (gap mu best)) _ (Rle_refl _)).
    cring_paths.
  Qed.

End GapFree.
