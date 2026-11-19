(** The pseudo-regret of UCB on a stochastic bandit with [k + 1]
    arms, each arm's rewards independent and [1]-sub-Gaussian about its
    mean [μ_i], and [Δ_i = μ_* - μ_i]: with [δ = 1/n²] and [n ≥ 2] (the
    book takes any horizon),
    [Σ_i Δ_i E T_i(n) ≤ 3 Σ_i Δ_i + Σ_{i : Δ_i > 0} 16 ln n / Δ_i].

    Original, following Lattimore and Szepesvári, Bandit Algorithms
    (Cambridge University Press, 2020), authors' free online edition:
    Theorem 7.1, p. 105, and the end of its proof, pp. 107-108 (read on
    the rendered pages). From (7.9) ([UCBTails.expect_count_le]) with
    [u = ⌈16 ln n / Δ_i²⌉] and [ε = Δ_i / 2], the book's choice with
    [c = 1/2]: [E T_i(n) ≤ u + 1 + 1/n ≤ 16 ln n / Δ_i² + 3]. Not the
    book's statement: the bound is on the pseudo-regret
    [Σ_i Δ_i E T_i(n)], which the book equates with the regret by its
    Lemma 4.5; [UCBDecomposition] proves that lemma for UCB.

    Contents:
    5. Theorem 7.1, for the pseudo-regret

    Layer: Learning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Ln Sqrt NatRound.
From Quince.Combinatorics Require Import FiniteSum FiniteSumRing ListSum.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence
  SubGaussian.
From Quince.Learning Require Import ExploreCommit UCB UCBCounts UCBTails.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 5. Theorem 7.1, for the pseudo-regret *)

(** The side conditions [cfield_paths] leaves: numerals and the named
    nonzero hypotheses. *)
Local Ltac nonzero :=
  repeat split; try assumption; apply Rlt_neq;
  repeat first [apply Rmult_lt_0_compat | apply Rplus_lt_0_compat];
  first [exact Rlt_0_1 | assumption].

Section Regret.

  (** One arm with [Δ_i > 0], [δ = 1/n²] and [u = ⌈16 ln n / Δ_i²⌉]:
      [Δ_i E T_i(n) ≤ 3 Δ_i + 16 ln n / Δ_i]. *)
  Lemma ucb_arm_regret `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (k : nat) (mu : Fin (S k) -> R)
      (best : Fin (S k)) (rw : Fin (S k) -> nat -> X -> R)
      (mrw : forall i s, IsMeasurableMap (rw i s)) (hind : forall i, IndependentRVSeq P (rw i))
      (hsg : forall i s, SubGaussian P (fun x => rw i s x - mu i) 1)
      (n : nat) (hn : (1 < n)%nat) (i : Fin (S k)) (hg : 0 < gap mu best i)
    : gap mu best i
        * expectation P (fun x => INR (ucb_counts (/ (INR n * INR n)) (table k rw x) n i))
      ≤ 3 * gap mu best i + 4 * 4 * ln (INR n) / gap mu best i.
  Proof.
    set (D := gap mu best i) in *.
    set (N := INR n).
    assert (h4 : (0 : R) < 4) by (pose proof Rlt_0_1; linarith).
    assert (hN : 1 < N).
    { pose proof (INR_lt 1 n hn) as h. change (1 + 0 < N) in h. linarith. }
    assert (hN0 : 0 < N) by linarith.
    pose proof (Rlt_neq _ hN0) as hN0'.
    pose proof (Rlt_neq _ hg) as hD0.
    assert (hl : 0 < ln N).
    { pose proof (ln_increasing 1 N Rlt_0_1 hN) as h. rewrite ln_1 in h. exact h. }
    assert (hNN : 0 < N * N) by exact (Rmult_lt_0_compat _ _ hN0 hN0).
    set (delta := / (N * N)).
    assert (hd : 0 < delta) by exact (Rinv_pos _ hNN).
    assert (hdN : delta * (N * N) = 1).
    { unfold delta. cfield_paths. exact hN0'. }
    assert (hd1 : delta ≤ 1).
    { assert (h1 : 1 ≤ N * N).
      { pose proof (Rmult_le_compat_l N 1 N (Rlt_le_incl _ _ hN0) (Rlt_le_incl _ _ hN)). linarith. }
      pose proof (Rmult_le_compat_l delta 1 (N * N) (Rlt_le_incl _ _ hd) h1). linarith. }
    assert (eln : 2 * ln (/ delta) = 4 * ln N).
    { rewrite (ln_Rinv _ hd). unfold delta. rewrite (ln_Rinv _ hNN), (ln_mult _ _ hN0 hN0).
      cring_paths. }
    (* The book's [u] with [c = 1/2]. *)
    set (x0 := 4 * 4 * ln N / (D * D)).
    assert (hDD : 0 < D * D) by exact (Rmult_lt_0_compat _ _ hg hg).
    assert (hx0 : 0 < x0).
    { unfold x0. apply Rmult_lt_0_compat; [| exact (Rinv_pos _ hDD)].
      apply Rmult_lt_0_compat; [| exact hl]. exact (Rmult_lt_0_compat _ _ h4 h4). }
    assert (eDx : D * D * x0 = 4 * 4 * ln N).
    { unfold x0. cfield_paths. exact hD0. }
    set (u := ceil_nat x0).
    pose proof (ceil_nat_ge x0) as hu1. fold u in hu1.
    assert (hu2 : INR u < x0 + 1).
    { apply ceil_nat_lt. linarith. }
    assert (hU : 0 < INR u) by linarith.
    assert (hu : (0 < u)%nat) by exact (INR_lt_inv 0 u hU).
    pose proof (Rlt_neq _ hU) as hU0.
    assert (hDu : 4 * 4 * ln N ≤ D * D * INR u).
    { rewrite <- eDx. exact (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hDD) hu1). }
    set (e := D / 2).
    assert (he : 0 ≤ e) by (unfold e; linarith).
    (* (7.8): [√(4 ln n / u) ≤ Δ_i / 2]. *)
    assert (hgap : sqrt (2 * ln (/ delta) / INR u) ≤ mu best - mu i - e).
    { assert (ee : mu best - mu i - e = D / 2).
      { unfold e, D, gap. cfield_paths. repeat split; positivity. }
      rewrite ee, <- (sqrt_square (D / 2)) by (unfold e in he; exact he).
      apply sqrt_le_mono.
      - rewrite eln. apply Rmult_le_pos; [| exact (Rlt_le_incl _ _ (Rinv_pos _ hU))].
        exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ h4) (Rlt_le_incl _ _ hl)).
      - rewrite eln.
        assert (q : D / 2 * (D / 2) - 4 * ln N / INR u
                    = (D * D * INR u - 4 * 4 * ln N) * / (4 * INR u)).
        { cfield_paths. nonzero. }
        assert (q' : 0 ≤ (D * D * INR u - 4 * 4 * ln N) * / (4 * INR u)).
        { apply Rmult_le_pos; [linarith |].
          exact (Rlt_le_incl _ _ (Rinv_pos _ (Rmult_lt_0_compat _ _ h4 hU))). }
        rewrite <- q in q'. linarith. }
    pose proof (expect_count_le P k mu rw mrw hind hsg delta hd hd1 best i n u
                  (leq_trans (leq_succ_r (leq_refl 1)) hn) hu e he hgap) as hE.
    (* [e^{-u Δ_i² / 8} ≤ 1/n²]. *)
    assert (hexp : exp (- (e * e) / (2 * / INR u)) ≤ delta).
    { assert (e1 : - (e * e) / (2 * / INR u) = - (D * D * INR u) / (2 * 4)).
      { unfold e. cfield_paths. nonzero. }
      assert (e2 : delta = exp (- (4 * 4 * ln N) / (2 * 4))).
      { assert (e3 : - (4 * 4 * ln N) / (2 * 4) = - ln (N * N)).
        { rewrite (ln_mult _ _ hN0 hN0). cfield_paths. nonzero. }
        rewrite e3, exp_Ropp, (exp_ln _ hNN). reflexivity. }
      rewrite e1, e2. apply exp_le. linarith. }
    assert (hT : expectation P (fun x => INR (ucb_counts delta (table k rw x) n i)) ≤ x0 + 3).
    { refine (Rle_trans _ _ _ hE _).
      assert (hNd : N * (N * delta) = 1) by (rewrite <- hdN; cring_paths).
      assert (hNe : N * exp (- (e * e) / (2 * / INR u)) ≤ 1).
      { refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hN0) hexp) _).
        assert (z : N * delta = / N) by (unfold delta; cfield_paths; exact hN0').
        rewrite z.
        pose proof (Rmult_le_compat_l (/ N) 1 N (Rlt_le_incl _ _ (Rinv_pos _ hN0))
                      (Rlt_le_incl _ _ hN)).
        assert (z' : / N * N = 1) by (cfield_paths; exact hN0'). linarith. }
      assert (s : N * (N * delta + exp (- (e * e) / (2 * / INR u)))
                  = N * (N * delta) + N * exp (- (e * e) / (2 * / INR u))) by cring_paths.
      fold N. rewrite s. linarith. }
    refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hg) hT) _).
    refine (Rle_rewrite_l (x := 3 * D + 4 * 4 * ln N / D) _ (Rle_refl _)).
    unfold x0. cfield_paths. exact hD0.
  Qed.

  (** Theorem 7.1, for the pseudo-regret: with [δ = 1/n²],
      [Σ_i Δ_i E T_i(n) ≤ 3 Σ_i Δ_i + Σ_{i : Δ_i > 0} 16 ln n / Δ_i]. *)
  Theorem ucb_regret `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (k : nat) (mu : Fin (S k) -> R)
      (best : Fin (S k)) (hbest : forall j, mu j ≤ mu best) (rw : Fin (S k) -> nat -> X -> R)
      (mrw : forall i s, IsMeasurableMap (rw i s)) (hind : forall i, IndependentRVSeq P (rw i))
      (hsg : forall i s, SubGaussian P (fun x => rw i s x - mu i) 1) (n : nat) (hn : (1 < n)%nat)
    : sum_fin (S k) (fun i => gap mu best i
          * expectation P (fun x => INR (ucb_counts (/ (INR n * INR n)) (table k rw x) n i)))
      ≤ 3 * sum_fin (S k) (gap mu best)
        + sum_fin (S k) (fun i => match Rle_lt_dec (gap mu best i) 0 with
                                  | inl _ => 0
                                  | inr _ => 4 * 4 * ln (INR n) / gap mu best i
                                  end).
  Proof.
    assert (pt : forall i, gap mu best i
          * expectation P (fun x => INR (ucb_counts (/ (INR n * INR n)) (table k rw x) n i))
        ≤ 3 * gap mu best i + match Rle_lt_dec (gap mu best i) 0 with
                              | inl _ => 0
                              | inr _ => 4 * 4 * ln (INR n) / gap mu best i
                              end).
    { intro i. destruct (Rle_lt_dec (gap mu best i) 0) as [l | l].
      - assert (z : gap mu best i = 0).
        { apply LinarithSound.linarith_eq; [exact l | unfold gap; pose proof (hbest i); linarith]. }
        rewrite z. refine (Rle_rewrite_l (x := 0) _ (Rle_rewrite_r (y := 0) _ (Rle_refl 0)));
          cring_paths.
      - exact (ucb_arm_regret P k mu best rw mrw hind hsg n hn i l). }
    refine (Rle_trans _ _ _ (sum_fin_le _ _ _ pt) _).
    rewrite sum_fin_plus, <- sum_fin_mult_l. exact (Rle_refl _).
  Qed.

End Regret.
