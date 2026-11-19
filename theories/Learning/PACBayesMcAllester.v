(** McAllester's PAC-Bayes bound for a finite class: for hypotheses
    [0, ..., N - 1] with losses in [[0, 1]], a prior [q > 0] on them,
    [m > 1] and [δ > 0], outside a set of samples of probability at
    most [δ], every posterior [p] (which may depend on the sample)
    satisfies
    [Σ_i p_i L_D(h_i) ≤ Σ_i p_i L_S(h_i) + √((D(p‖q) + ln (m/δ)) / (2 (m - 1)))].

    Original, following Shalev-Shwartz and Ben-David, *Understanding
    Machine Learning* (2014), authors' online copy, Theorem 31.1 and its
    proof, pp. 416-417; the book's remarks, p. 417, credit McAllester
    (1998) and cite his later papers, which are not read here. The book
    applies Exercise 31.1 to the two-sided gap [Δ = L_D - L_S], whose
    Hoeffding tail is one-sided; this file runs the proof with
    [Δ₊ = max(0, Δ)] instead, which has the one-sided tail
    [P(Δ₊ ≥ ε) ≤ e^{-2 m ε²}] ([gap_pos_tail], Chernoff on
    [PACBayesLinear.gap_subgaussian]), so that
    [ExpSquareTail.exp_square_tail] gives [E e^{2 (m - 1) Δ₊²} ≤ m]. Markov
    on [W = Σ_i q_i e^{2 (m - 1) Δ₊(i)²}] and the change of measure
    ([FiniteKL.donsker_varadhan]) bound [Σ_i p_i Δ₊(i)²]; Jensen
    ([jensen_pmf]) and [Δ ≤ Δ₊] finish. The statement is the book's for
    a finite class and a prior [q > 0], where the book has any class and
    prior; the rest is the map's row (c2).

    Contents:
    1. Jensen's inequality for a square
    2. The positive part of the gap
    3. McAllester's bound

    Layer: Learning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations RangeSum OrderedSquares CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs MinMax Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Ln Sqrt.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal Integrable
  IndicatorReal.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation MarkovIntegral
  SubGaussian Independence IndependentSample VarianceSum FiniteKL ExpSquareTail.
From Quince.Learning Require Import FiniteAgnostic PACBayesLinear.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** The side conditions [cfield_paths] leaves: numerals and the named
    nonzero hypotheses. *)
Local Ltac nonzero :=
  repeat split; try assumption; apply Rlt_neq;
  repeat first [apply Rmult_lt_0_compat | apply Rplus_lt_0_compat];
  first [exact Rlt_0_1 | assumption].

(** * 1. Jensen's inequality for a square *)

(** [(Σ_i p_i y_i)² ≤ Σ_i p_i y_i²] for a mass function [p], from
    [0 ≤ Σ_i p_i (y_i - μ)²] with [μ = Σ_i p_i y_i]. *)
Lemma jensen_pmf `{lem : ExcludedMiddle} `{ua : Univalence}
    (N : nat) (p y : nat -> R) (hp : IsPmf N p)
  : sum_range (fun i => p i * y i) N * sum_range (fun i => p i * y i) N
    ≤ sum_range (fun i => p i * (y i * y i)) N.
Proof.
  destruct hp as [hp sp].
  set (mu := sum_range (fun i => p i * y i) N).
  assert (h0 : 0 ≤ sum_range (fun i => p i * ((y i - mu) * (y i - mu))) N).
  { apply sum_range_nonneg. intros i hi. exact (Rmult_le_pos _ _ (hp i hi) (Rle_0_sqr _)). }
  assert (e : sum_range (fun i => p i * ((y i - mu) * (y i - mu))) N
              = sum_range (fun i => p i * (y i * y i)) N
                - ((mu + mu) * sum_range (fun i => p i * y i) N - mu * mu * sum_range p N)).
  { clearbody mu. rewrite !sum_range_mult_l, <- sum_range_minus, <- sum_range_minus.
    apply fold_range_ext. intros i _. cring_paths. }
  rewrite e, sp in h0. fold mu in h0. clear - lem ua h0. linarith.
Qed.

Section McAllester.

  (** * 2. The positive part of the gap *)

  (** [Δ₊(i) = max(0, L_D(h_i) - L_S(h_i))] on the first [m] points. *)
  Definition gap_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      {X Z : Type} {H : Measurable X} (P : (X -> HProp) -> R) (z : nat -> X -> Z)
      (loss : nat -> Z -> R) (i m : nat) (x : X) : R := Rmax 0 (risk_gap P z loss i m x).

  Example gap_pos_at `{lem : ExcludedMiddle} `{ua : Univalence}
      {X Z : Type} {H : Measurable X} (P : (X -> HProp) -> R) (z : nat -> X -> Z)
      (loss : nat -> Z -> R) (i m : nat) (x : X)
    : gap_pos P z loss i m x = Rmax 0 (risk P z loss i - emp_risk z loss i m x)
    := idpath.

  Lemma measurable_risk_gap `{lem : ExcludedMiddle} `{ua : Univalence}
      {X Z : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} {H1 : Measurable Z}
      (P : (X -> HProp) -> R) (z : nat -> X -> Z) (mz : forall k, IsMeasurableMap (z k))
      (loss : nat -> Z -> R) (mloss : forall i, IsMeasurableMap (loss i))
      (i m : nat) : IsMeasurableMap (risk_gap P z loss i m).
  Proof.
    unfold risk_gap, emp_risk, emp_sum.
    assert (mF : forall k, IsMeasurableMap (fun x => loss i (z k x))).
    { intros k. pose proof (mz k). pose proof (mloss i). exact (measurable_compose (z k) (loss i)). }
    pose proof (measurable_sum_range _ mF m). exact _.
  Qed.

  (** [0 ≤ Δ₊ ≤ 1]: the risk is at most [1] and the empirical risk is
      at least [0]. *)
  Lemma gap_pos_bounds `{lem : ExcludedMiddle} `{ua : Univalence}
      {X Z : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} {H1 : Measurable Z}
      (P : (X -> HProp) -> R) `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (z : nat -> X -> Z)
      (mz : forall k, IsMeasurableMap (z k)) (loss : nat -> Z -> R)
      (mloss : forall i, IsMeasurableMap (loss i))
      (hloss : forall i w, (0 ≤ loss i w) * (loss i w ≤ 1))
      (i m : nat) (hm : (0 < m)%nat) (x : X) : (0 ≤ (gap_pos P z loss) i m x) * (gap_pos P z loss i m x ≤ 1).
  Proof.
    split; [exact (Rmax_l _ _) |]. apply Rmax_lub; [exact (Rlt_le_incl _ _ Rlt_0_1) |].
    assert (hr : risk P z loss i ≤ 1).
    { unfold risk. pose proof (mz 0%nat). pose proof (mloss i).
      assert (mF : IsMeasurableMap (fun x => loss i (z 0%nat x)))
        by exact (measurable_compose (z 0%nat) (loss i)).
      assert (iF : IsIntegrable (pmeasure P) (fun x => loss i (z 0%nat x))).
      { refine (integrable_bounded P _ 1 _). intros w.
        rewrite (Rabs_pos_eq _ (fst (hloss i (z 0%nat w)))). exact (snd (hloss i (z 0%nat w))). }
      refine (Rle_trans _ _ _ (expectation_mono P _ (fun _ => 1)
                                 (fun w => snd (hloss i (z 0%nat w)))) _).
      rewrite expectation_const. 2: exact _. exact (Rle_refl _). }
    assert (he : 0 ≤ emp_risk z loss i m x).
    { unfold emp_risk. refine (Rmult_le_pos _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ (INR_pos m hm)))).
      unfold emp_sum. apply sum_range_nonneg. intros k _. exact (fst (hloss i (z k x))). }
    unfold risk_gap. linarith.
  Qed.

  (** Hoeffding's one-sided tail for [Δ₊]: [P(Δ₊ ≥ ε) ≤ e^{-2 m ε²}]. *)
  Lemma gap_pos_tail `{lem : ExcludedMiddle} `{ua : Univalence}
      {X Z : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} {H1 : Measurable Z}
      `{H2 : !IsSigmaAlgebra Z} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (z : nat -> X -> Z)
      (mz : forall k, IsMeasurableMap (z k)) (hi : IndependentSeq P z) (hl : IdenticalLaws P z)
      (loss : nat -> Z -> R) (mloss : forall i, IsMeasurableMap (loss i))
      (hloss : forall i w, (0 ≤ loss i w) * (loss i w ≤ 1))
      (i m : nat) (hm : (0 < m)%nat) (e : R) (he : 0 ≤ e)
    : P (ge_event (gap_pos P z loss i m) e) ≤ exp (- (2 * (INR m * (e * e)))).
  Proof.
    pose proof (measurable_risk_gap P z mz loss mloss i m).
    assert (mG : IsMeasurableMap (gap_pos P z loss i m)) by (unfold gap_pos; exact _).
    set (M := INR m). assert (hM : 0 < M) by exact (INR_pos m hm).
    destruct (Rle_lt_dec e 0) as [l | l].
    - (* [e = 0]: the bound is at least [1]. *)
      assert (q1 : e * e ≤ 0).
      { pose proof (Rmult_le_compat_l _ _ _ he l) as q.
        assert (z0 : e * 0 = 0) by cring_paths. rewrite z0 in q. exact q. }
      assert (q2 : M * (e * e) ≤ 0).
      { pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hM) q1) as q.
        assert (z0 : M * 0 = 0) by cring_paths. rewrite z0 in q. exact q. }
      refine (Rle_trans _ _ _ (prob_le_one P _ (measurable_ge_event _ e)) _).
      assert (q3 : exp 0 ≤ exp (- (2 * (M * (e * e))))) by (apply exp_le; linarith).
      rewrite exp_0 in q3. exact q3.
    - (* [e > 0]: [Δ₊ ≥ e] means [m Δ ≥ m e]; Chernoff at [λ = 4 e] on
         [m Δ], sub-Gaussian with proxy [m/4]. *)
      set (f := fun x => M * risk_gap P z loss i m x).
      assert (mf : IsMeasurableMap f) by (unfold f; exact _).
      assert (hsub : P (ge_event (gap_pos P z loss i m) e) ≤ P (ge_event f (M * e))).
      { rewrite <- (expectation_rind P _ (measurable_ge_event _ e)),
          <- (expectation_rind P _ (measurable_ge_event f (M * e))).
        pose proof (integrable_prind P _ (measurable_ge_event (gap_pos P z loss i m) e)).
        pose proof (integrable_prind P _ (measurable_ge_event f (M * e))).
        refine (expectation_mono P _ _ _). intros x. apply rind_mono. intros q.
        change (e ≤ (gap_pos P z loss) i m x) in q. change (M * e ≤ f x).
        assert (q' : e ≤ risk_gap P z loss i m x).
        { unfold gap_pos in q. destruct (Rle_lt_dec (risk_gap P z loss i m x) 0) as [r | r].
          - rewrite (Rmax_left _ _ r) in q. destruct (Rlt_not_le _ _ l q).
          - rewrite (Rmax_right _ _ (Rlt_le_incl _ _ r)) in q. exact q. }
        exact (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hM) q'). }
      refine (Rle_trans _ _ _ hsub _).
      set (lam := 4 * e).
      assert (hl0 : 0 ≤ lam) by (unfold lam; linarith).
      pose proof (gap_subgaussian P z mz hi hl loss mloss hloss i m hm lam) as [iE hE].
      pose proof (Rle_trans _ _ _ (chernoff P f lam (M * e) hl0) hE) as h.
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (exp_pos (- (lam * (M * e))))) h) as h'.
      assert (e1 : exp (- (lam * (M * e))) * (exp (lam * (M * e)) * P (ge_event f (M * e)))
                   = P (ge_event f (M * e))).
      { transitivity ((exp (lam * (M * e)) * exp (- (lam * (M * e)))) * P (ge_event f (M * e)));
          [cring_paths |].
        rewrite exp_mult_opp. cring_paths. }
      assert (e2 : exp (- (lam * (M * e))) * exp (lam * lam * (M / 4) / 2)
                   = exp (- (2 * (M * (e * e))))).
      { rewrite <- exp_plus. apply ap. unfold lam. cfield_paths. nonzero. }
      rewrite e1, e2 in h'. exact h'.
  Qed.

  (** * 3. McAllester's bound *)

  (** For a prior [q > 0] on [N] hypotheses, [m > 1] and [δ > 0]:
      outside a measurable set of probability at most [δ], every
      posterior [p] has
      [Σ p_i L_D(h_i) ≤ Σ p_i L_S(h_i) + √((D(p‖q) + ln (m/δ)) / (2 (m - 1)))]. *)
  Theorem pac_bayes_mcallester `{lem : ExcludedMiddle} `{ua : Univalence}
      {X Z : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} {H1 : Measurable Z}
      `{H2 : !IsSigmaAlgebra Z} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (z : nat -> X -> Z)
      (mz : forall k, IsMeasurableMap (z k)) (hi : IndependentSeq P z) (hl : IdenticalLaws P z)
      (loss : nat -> Z -> R) (mloss : forall i, IsMeasurableMap (loss i))
      (hloss : forall i w, (0 ≤ loss i w) * (loss i w ≤ 1)) (N m : nat) (hm : (1 < m)%nat)
    (q : nat -> R) (hq : forall i, (i < N)%nat -> 0 < q i) (sq : sum_range q N = 1)
    (delta : R) (hd : 0 < delta)
    : {B : X -> HProp & prod (is_measurable B) (prod (P B ≤ delta)
        (forall (x : X) (p : nat -> R), ~ B x -> IsPmf N p
         -> sum_range (fun i => p i * risk P z loss i) N
            ≤ sum_range (fun i => p i * emp_risk z loss i m x) N
              + sqrt ((kl_fin p q N + ln (INR m / delta)) / (2 * (INR m - 1)))))}.
  Proof.
    assert (hm0 : (0 < m)%nat) by exact (leq_trans (leq_succ_r (leq_refl 1)) hm).
    set (M := INR m). assert (hM : 0 < M) by exact (INR_pos m hm0).
    assert (hM1 : 1 < M)
      by (pose proof (INR_lt 1 m hm) as h; change (INR 1) with (1 + 0) in h; unfold M; linarith).
    set (a := 2 * (M - 1)). assert (ha : 0 < a) by (unfold a; linarith).
    pose (Y := fun i x => (gap_pos P z loss) i m x).
    pose (G := fun i x => a * (Y i x * Y i x)).
    (* [W = Σ_i q_i e^{2 (m - 1) Δ₊(i)²}], with [E W ≤ m] by Exercise 31.1. *)
    pose (W := fun x => sum_range (fun i => q i * exp (G i x)) N).
    assert (mY : forall i, IsMeasurableMap (Y i)).
    { intros i. pose proof (measurable_risk_gap P z mz loss mloss i m). unfold Y, gap_pos. exact _. }
    assert (mE : forall i, IsMeasurableMap (fun x => exp (G i x))).
    { intros i. pose proof (mY i). exact (measurable_exp_scal a (fun x => Y i x * Y i x)). }
    assert (iE : forall i, IsIntegrable (pmeasure P) (fun x => exp (G i x))).
    { intros i. refine (integrable_bounded P _ (exp a) _). intros x.
      rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ (exp_pos _))). apply exp_le.
      destruct (gap_pos_bounds P z mz loss mloss hloss i m hm0 x) as [y0 y1].
      assert (q1 : Y i x * Y i x ≤ 1)
        by (refine (Rle_trans _ (1 * 1) _ (mult_le_both _ _ _ _ y0 y0 y1 y1) _); linarith).
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ ha) q1) as q2.
      assert (z1 : a * 1 = a) by cring_paths. rewrite z1 in q2. exact q2. }
    assert (hEi : forall i, expectation P (fun x => exp (G i x)) ≤ M).
    { intros i. pose proof (mY i).
      exact (exp_square_tail P (Y i) (fun x => fst (gap_pos_bounds P z mz loss mloss hloss i m hm0 x))
               (fun x => snd (gap_pos_bounds P z mz loss mloss hloss i m hm0 x)) m hm (gap_pos_tail P z mz hi hl loss mloss hloss i m hm0)). }
    assert (intT : forall i, IsIntegrable (pmeasure P) (fun x => q i * exp (G i x))).
    { intros i. pose proof (iE i).
      exact (integrable_scal (pmeasure P) (q i) (fun x => exp (G i x))). }
    assert (intW : IsIntegrable (pmeasure P) W) by exact (integrable_sum_range P _ intT N).
    assert (hEW : expectation P W ≤ M).
    { unfold W. rewrite (expectation_sum_range P _ intT N).
      refine (Rle_trans _ (sum_range (fun i => q i * M) N) _ (sum_range_le _ _ _ _) _).
      - intros i hj. pose proof (mE i).
        rewrite (expectation_scal P (q i) (fun x => exp (G i x))).
        exact (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (hq i hj)) (hEi i)).
      - rewrite <- sum_range_mult_r, sq. refine (Rle_rewrite_l (x := M) _ (Rle_refl _)).
        cring_paths. }
    assert (hW0 : forall x, 0 ≤ W x).
    { intros x. apply sum_range_nonneg. intros i hj.
      exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ (hq i hj)) (Rlt_le_incl _ _ (exp_pos _))). }
    (* Markov's inequality at [t = m / δ]. *)
    set (t := M / delta).
    exists (ge_event W t). refine (measurable_ge_event W t, (_, _)).
    - pose proof (markov P W hW0 (ge_event W t) (measurable_ge_event W t) t (fun x h => h))
        as hmk.
      assert (hdc : 0 ≤ delta / M)
        by exact (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ hd (Rinv_pos _ hM))).
      pose proof (Rmult_le_compat_l _ _ _ hdc (Rle_trans _ _ _ hmk hEW)) as h.
      assert (e1 : delta / M * (t * P (ge_event W t)) = P (ge_event W t)).
      { unfold t. cfield_paths. split; apply Rlt_neq; assumption. }
      assert (e2 : delta / M * M = delta) by (cfield_paths; repeat split; positivity).
      rewrite e1, e2 in h. exact h.
    - (* The change of measure with [g_i = 2 (m - 1) Δ₊(i)²], then Jensen. *)
      intros x p hB hpp. pose proof hpp as [hp sp].
      assert (hWx : W x < t).
      { destruct (Rle_lt_dec t (W x)) as [l | l]; [destruct (hB l) | exact l]. }
      pose proof (tilt_pos q (fun i => G i x) N hq sq) as hWpos.
      pose proof (donsker_varadhan p q (fun i => G i x) N hp hq sp sq) as hdv.
      pose proof (ln_le _ _ hWpos (Rlt_le_incl _ _ hWx)) as hlt.
      change (sum_range (fun i => p i * G i x) N - kl_fin p q N
              ≤ ln (sum_range (fun i => q i * exp (G i x)) N)) in hdv.
      assert (eG : sum_range (fun i => p i * G i x) N
                   = a * sum_range (fun i => p i * (Y i x * Y i x)) N).
      { rewrite sum_range_mult_l. apply fold_range_ext. intros i _. unfold G. cring_paths. }
      rewrite eG in hdv.
      pose proof (jensen_pmf N p (fun i => Y i x) hpp) as hj.
      set (mu := sum_range (fun i => p i * Y i x) N) in *.
      set (S2 := sum_range (fun i => p i * (Y i x * Y i x)) N) in *.
      set (K := kl_fin p q N) in *. set (L := ln t) in *.
      assert (hS : a * S2 ≤ K + L).
      { change (ln (W x)) with (ln (sum_range (fun i => q i * exp (G i x)) N)) in hlt.
        linarith. }
      assert (hmu : mu * mu ≤ (K + L) / a).
      { pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ ha)) hS) as h.
        assert (e : / a * (a * S2) = S2) by (cfield_paths; repeat split; positivity).
        rewrite e in h. refine (Rle_trans _ _ _ hj (Rle_rewrite_r _ h)).
        cfield_paths. repeat split; positivity. }
      pose proof (abs_le_sqrt _ _ hmu) as hsq.
      assert (hd2 : sum_range (fun i => p i * risk P z loss i) N
                    - sum_range (fun i => p i * emp_risk z loss i m x) N ≤ mu).
      { rewrite <- sum_range_minus. apply sum_range_le. intros i hii.
        assert (e : p i * risk P z loss i - p i * emp_risk z loss i m x
                    = p i * risk_gap P z loss i m x) by (unfold risk_gap; cring_paths).
        rewrite e. exact (Rmult_le_compat_l _ _ _ (hp i hii) (Rmax_r _ _)). }
      pose proof (Rle_abs mu) as habs. clear - lem ua hsq hd2 habs. linarith.
  Qed.

End McAllester.
