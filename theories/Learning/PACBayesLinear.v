(** The linear PAC-Bayes bound for a finite class: for hypotheses
    [0, ..., N - 1] with losses in [[0, 1]], a prior [q > 0] on them,
    [λ > 0] and [δ > 0], outside a set of samples of probability at
    most [δ], every posterior [p] (which may depend on the sample)
    satisfies
    [Σ_i p_i L_D(h_i) ≤ Σ_i p_i L_S(h_i) + (D(p‖q) + ln (1/δ)) / (λ m) + λ/8].

    Original, following the route of Shalev-Shwartz and Ben-David,
    *Understanding Machine Learning* (2014), authors' online copy, the
    proof of Theorem 31.1, pp. 416-417: the change of measure
    ([FiniteKL.donsker_varadhan]) bounds every posterior's expression at
    once by [ln W], [W = Σ_i q_i e^{λ m (L_D(h_i) - L_S(h_i))}], and
    Markov's inequality bounds [W]. In place of the book's
    [2 (m - 1) Δ²] the exponent is linear in [Δ], so that Hoeffding's
    lemma ([Hoeffding.subgaussian_centred_sum]) gives
    [E e^{λ m Δ_i} ≤ e^{λ² m / 8}]; the bound and that exponent are this
    file's. McAllester, "A PAC-Bayesian tutorial with a dropout bound",
    arXiv 1307.2118v1, Theorem 2, p. 5, proved in appendix A, is another
    bound, through Bernoulli divergences in place of Hoeffding's lemma. The sample is that of
    [FiniteAgnostic]; the exceptional set is given explicitly.

    Contents:
    1. The gap and posteriors
    2. The moment generating function of the gap
    3. The linear PAC-Bayes bound

    Layer: Learning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations RangeSum CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Ln.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel Integrable.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence
  MarkovIntegral SubGaussian Hoeffding IndependentSample VarianceSum FiniteKL.
From Quince.Learning Require Import FiniteAgnostic.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** The side conditions [cfield_paths] leaves: numerals and the named
    nonzero hypotheses. *)
Local Ltac nonzero :=
  repeat split; try assumption; apply Rlt_neq;
  repeat first [apply Rmult_lt_0_compat | apply Rplus_lt_0_compat];
  first [exact Rlt_0_1 | assumption].

(** * 1. The gap and posteriors *)

(** A mass function on [{0, ..., N - 1}]. *)
Definition IsPmf (N : nat) (p : nat -> R) : Type
  := (forall i, (i < N)%nat -> 0 ≤ p i) * (sum_range p N = 1).

(** The point mass on the one hypothesis of a class of one. *)
Example ispmf_one `{ua : Univalence} : IsPmf 1 (fun _ => 1).
Proof.
  refine (fun i _ => Rlt_le_incl _ _ Rlt_0_1, _). change (0 + 1 = 1). cring_paths.
Qed.

Section PACBayes.

  (** The gap [L_D(h_i) - L_S(h_i)] on the first [m] points. *)
  Definition risk_gap `{lem : ExcludedMiddle} `{ua : Univalence}
      {X Z : Type} {H : Measurable X} (P : (X -> HProp) -> R) (z : nat -> X -> Z)
      (loss : nat -> Z -> R) (i m : nat) (x : X) : R := risk P z loss i - emp_risk z loss i m x.

  Example risk_gap_at `{lem : ExcludedMiddle} `{ua : Univalence}
      {X Z : Type} {H : Measurable X} (P : (X -> HProp) -> R) (z : nat -> X -> Z)
      (loss : nat -> Z -> R) (i m : nat) (x : X)
    : risk_gap P z loss i m x = risk P z loss i - emp_sum z loss i m x / INR m
    := idpath.

  (** * 2. The moment generating function of the gap *)

  (** [m (L_D(h_i) - L_S(h_i))] is minus Hoeffding's centred sum. *)
  Lemma scaled_gap `{lem : ExcludedMiddle} `{ua : Univalence}
      {X Z : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} {H1 : Measurable Z}
      `{H2 : !IsSigmaAlgebra Z} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (z : nat -> X -> Z)
      (mz : forall k, IsMeasurableMap (z k)) (hl : IdenticalLaws P z) (loss : nat -> Z -> R)
      (mloss : forall i, IsMeasurableMap (loss i)) (i m : nat) (hm : (0 < m)%nat) (x : X)
    : INR m * (risk_gap P z loss) i m x = - centred_sum P (fun k x => loss i (z k x)) m x.
  Proof.
    rewrite (centred_sum_loss P z mz hl loss mloss). unfold risk_gap, emp_risk.
    cfield_paths. exact (Rlt_neq _ (INR_pos m hm)).
  Qed.

  (** Hoeffding's lemma: [m (L_D(h_i) - L_S(h_i))] is sub-Gaussian with
      proxy [m / 4], so [E e^{λ m Δ_i} ≤ e^{λ² m / 8}]. *)
  Lemma gap_subgaussian `{lem : ExcludedMiddle} `{ua : Univalence}
      {X Z : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} {H1 : Measurable Z}
      `{H2 : !IsSigmaAlgebra Z} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (z : nat -> X -> Z)
      (mz : forall k, IsMeasurableMap (z k)) (hi : IndependentSeq P z) (hl : IdenticalLaws P z)
      (loss : nat -> Z -> R) (mloss : forall i, IsMeasurableMap (loss i))
      (hloss : forall i w, (0 ≤ loss i w) * (loss i w ≤ 1)) (i m : nat) (hm : (0 < m)%nat)
    : SubGaussian P (fun x => INR m * (risk_gap P z loss) i m x) (INR m / 4).
  Proof.
    pose (F := fun k x => loss i (z k x)).
    assert (mF : forall k, IsMeasurableMap (F k)).
    { intros k. pose proof (mz k). pose proof (mloss i). exact (measurable_compose (z k) (loss i)). }
    assert (iF : IndependentRVSeq P F)
      by exact (independent_seq_real P z hi (fun _ => loss i) (fun _ => mloss i)).
    assert (w : hoeffding_width (fun _ => 0) (fun _ => 1) m = INR m).
    { unfold hoeffding_width.
      transitivity (sum_range (fun _ : nat => 1) m).
      - apply ap011; [| reflexivity]. apply path_forall. intros k. cring_paths.
      - rewrite sum_range_const, <- INR_of_nat. cring_paths. }
    pose proof (subgaussian_centred_sum P F mF iF (fun _ => 0) (fun _ => 1) (fun _ => Rlt_0_1)
                  (fun k x => hloss i (z k x)) m) as hs.
    pose proof (subgaussian_opp P _ _ hs) as ho. rewrite w in ho.
    refine (transport (fun f => SubGaussian P f _)
              (path_forall _ _ (fun x => (scaled_gap P z mz hl loss mloss i m hm x)^)) _).
    exact ho.
  Qed.

  (** * 3. The linear PAC-Bayes bound *)

  (** For a prior [q > 0] on [N] hypotheses, [λ > 0] and [δ > 0]: outside
      a measurable set of probability at most [δ], every posterior [p]
      has [Σ p_i L_D(h_i) ≤ Σ p_i L_S(h_i) + (D(p‖q) + ln (1/δ))/(λ m) + λ/8]. *)
  Theorem pac_bayes_linear `{lem : ExcludedMiddle} `{ua : Univalence}
      {X Z : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} {H1 : Measurable Z}
      `{H2 : !IsSigmaAlgebra Z} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (z : nat -> X -> Z)
      (mz : forall k, IsMeasurableMap (z k)) (hi : IndependentSeq P z) (hl : IdenticalLaws P z)
      (loss : nat -> Z -> R) (mloss : forall i, IsMeasurableMap (loss i))
      (hloss : forall i w, (0 ≤ loss i w) * (loss i w ≤ 1)) (N m : nat) (hm : (0 < m)%nat)
    (q : nat -> R) (hq : forall i, (i < N)%nat -> 0 < q i) (sq : sum_range q N = 1)
    (lam : R) (hlam : 0 < lam) (delta : R) (hd : 0 < delta)
    : {B : X -> HProp & prod (is_measurable B) (prod (P B ≤ delta)
        (forall (x : X) (p : nat -> R), ~ B x -> IsPmf N p
         -> sum_range (fun i => p i * risk P z loss i) N
            ≤ sum_range (fun i => p i * emp_risk z loss i m x) N
              + (kl_fin p q N + ln (/ delta)) / (lam * INR m) + lam / 8))}.
  Proof.
    set (M := INR m). assert (hM : 0 < M) by exact (INR_pos m hm).
    set (c := exp (lam * lam * (M / 4) / 2)).
    pose (G := fun i x => lam * (M * (risk_gap P z loss) i m x)).
    (* [W = Σ_i q_i e^{λ m Δ_i}], with [E W ≤ e^{λ² m / 8}]. *)
    pose (W := fun x => sum_range (fun i => q i * exp (G i x)) N).
    assert (intT : forall i, IsIntegrable (pmeasure P) (fun x => q i * exp (G i x))).
    { intros i. pose proof (fst (gap_subgaussian P z mz hi hl loss mloss hloss i m hm lam)).
      exact (integrable_scal (pmeasure P) (q i) (fun x => exp (G i x))). }
    assert (intW : IsIntegrable (pmeasure P) W) by exact (integrable_sum_range P _ intT N).
    assert (hEW : expectation P W ≤ c).
    { unfold W. rewrite (expectation_sum_range P _ intT N).
      refine (Rle_trans _ (sum_range (fun i => q i * c) N) _ (sum_range_le _ _ _ _) _).
      - intros i hj. pose proof (fst (gap_subgaussian P z mz hi hl loss mloss hloss i m hm lam)).
        assert (mE : IsMeasurableMap (fun x => exp (G i x))) by (unfold G; exact _).
        rewrite (expectation_scal P (q i) (fun x => exp (G i x))).
        exact (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (hq i hj))
                 (snd (gap_subgaussian P z mz hi hl loss mloss hloss i m hm lam))).
      - rewrite <- sum_range_mult_r, sq. refine (Rle_rewrite_l (x := c) _ (Rle_refl _)).
        cring_paths. }
    assert (hW0 : forall x, 0 ≤ W x).
    { intros x. apply sum_range_nonneg. intros i hj.
      exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ (hq i hj)) (Rlt_le_incl _ _ (exp_pos _))). }
    assert (hc : 0 < c) by exact (exp_pos _).
    (* Markov's inequality at [t = e^{λ² m / 8} / δ]. *)
    set (t := c / delta).
    exists (ge_event W t). refine (measurable_ge_event W t, (_, _)).
    - pose proof (markov P W hW0 (ge_event W t) (measurable_ge_event W t) t (fun x h => h))
        as hmk.
      assert (hdc : 0 ≤ delta / c)
        by exact (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ hd (Rinv_pos _ hc))).
      pose proof (Rmult_le_compat_l _ _ _ hdc (Rle_trans _ _ _ hmk hEW)) as h.
      assert (e1 : delta / c * (t * P (ge_event W t)) = P (ge_event W t)).
      { unfold t. cfield_paths. split; apply Rlt_neq; assumption. }
      assert (e2 : delta / c * c = delta) by (cfield_paths; repeat split; positivity).
      rewrite e1, e2 in h. exact h.
    - (* The change of measure with [g_i = λ m Δ_i]. *)
      intros x p hB [hp sp].
      assert (hWx : W x < t).
      { destruct (Rle_lt_dec t (W x)) as [l | l]; [destruct (hB l) | exact l]. }
      pose proof (tilt_pos q (fun i => G i x) N hq sq) as hWpos.
      pose proof (donsker_varadhan p q (fun i => G i x) N hp hq sp sq) as hdv.
      pose proof (ln_le _ _ hWpos (Rlt_le_incl _ _ hWx)) as hlt.
      assert (et : ln t = lam * lam * (M / 4) / 2 + ln (/ delta)).
      { unfold t, c. rewrite (ln_mult _ _ (exp_pos _) (Rinv_pos _ hd)), ln_exp. reflexivity. }
      rewrite et in hlt.
      assert (e : sum_range (fun i => p i * G i x) N
                  = lam * M * (sum_range (fun i => p i * risk P z loss i) N
                               - sum_range (fun i => p i * emp_risk z loss i m x) N)).
      { rewrite <- sum_range_minus, sum_range_mult_l. apply fold_range_ext. intros i _.
        unfold G, risk_gap. cring_paths. }
      change (sum_range (fun i => p i * G i x) N - kl_fin p q N
              ≤ ln (sum_range (fun i => q i * exp (G i x)) N)) in hdv.
      rewrite e in hdv.
      set (A := sum_range (fun i => p i * risk P z loss i) N) in *.
      set (Bm := sum_range (fun i => p i * emp_risk z loss i m x) N) in *.
      set (K := kl_fin p q N) in *. set (L := ln (/ delta)) in *.
      assert (hS : lam * M * (A - Bm) ≤ K + L + lam * lam * (M / 4) / 2) by linarith.
      assert (hlm : 0 < lam * M) by exact (Rmult_lt_0_compat _ _ hlam hM).
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ hlm)) hS) as h.
      pose proof (Rlt_neq _ hlam) as hl0. pose proof (Rlt_neq _ hM) as hM0.
      assert (e1 : / (lam * M) * (lam * M * (A - Bm)) = A - Bm)
        by (cfield_paths; split; assumption).
      assert (e2 : / (lam * M) * (K + L + lam * lam * (M / 4) / 2)
                   = (K + L) / (lam * M) + lam / 8) by (cfield_paths; nonzero).
      rewrite e1, e2 in h. linarith.
  Qed.

End PACBayes.
