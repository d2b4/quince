(** Uniform convergence through the growth function, the end of the
    proof of Theorem 6.11 of Shalev-Shwartz and Ben-David. With
    GrowthDeviation's bound [√(2 ln (2T) / m)] on the sign average of
    one sample when at most [T] labellings of its [2m] points are
    realised ([signed_growth]), symmetrisation and the random signs of
    GhostSignAverage,
    [E sup_i |L_S(h_i) - L_D(h_i)| ≤ √(2 ln (2T) / m)]
    ([expected_dev_growth]), and Markov's inequality gives
    [P(sup_i |L_S(h_i) - L_D(h_i)| ≥ ε) ≤ √(2 ln (2T) / m) / ε]
    ([uc_growth]). Lemma 6.10 turns VC dimension [d] into
    [T = (2em/d)^d] ([uc_vcdim]). Outside the event
    [sup_i |L_S(h_i) - L_D(h_i)| ≥ ε/2], every empirical risk minimiser
    has risk within [ε] of every hypothesis ([erm_vcdim]): agnostic PAC
    learnability by ERM (Theorem 6.7, uniform convergence to 2). The
    constant is Massart's, not the book's (GrowthDeviation).

    Original; Shalev-Shwartz and Ben-David, *Understanding Machine
    Learning* (2014), authors' online copy, Theorem 6.11 (p. 75) and its
    proof (pp. 76-77), and Theorem 6.7 (pp. 72-73), for the statements.

    Contents:
    1. The expected deviation and Markov's inequality
    2. Finite VC dimension and ERM

    Layer: Learning.
    Dependencies: GrowthDeviation, GhostSignAverage, GhostSigns,
    SymmetrisationGhost, SymmetrisationBlock, Symmetrisation, SignMassart,
    SignAverage, VcDimension, SauerPolynomial, FiniteAgnostic; Probability
    MarkovIntegral, FiniteLebesgue, Independence, IndependentSample,
    Expectation, FiniteSpace, LebesgueExpectation, ProbabilityMeasure;
    Analysis Exp, Ln, Sqrt, FiniteMax; Combinatorics PatternCount,
    FiniteTypes, FiniteClosure, FiniteSum, FiniteSumTypes, FiniteSumRing,
    ListSum; Measure SequenceSigma, MeasurableExtended, IntegrableFinite,
    ExtendedSup, ExtendedSeries, IntegralScaling, IndicatorReal, Integrable,
    MeasurableReal, Measure, MeasurableMap, Borel, SigmaGenerated,
    SigmaAlgebra; Reals Axioms, Derived, Ring, Order, Inequalities, Abs,
    AbsTriangle, Archimedean, Pow; Numbers Linarith; Hierarchy Operations,
    Notations, HPropLattice, Subsets, RangeSum, FinSets, FinNat, Projective;
    HoTT Basics, Types, Truncations, ExcludedMiddle, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets RangeSum FinSets FinNat
  Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle Archimedean Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum FiniteTypes FiniteClosure FiniteSum FiniteSumTypes
  FiniteSumRing PatternCount.
From Quince.Measure Require Import SigmaAlgebra SigmaGenerated MeasurableMap Borel Measure
  MeasurableReal Integrable IndicatorReal ExtendedSeries IntegralScaling IntegrableFinite ExtendedSup
  MeasurableExtended SequenceSigma.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation FiniteSpace Expectation
  Independence IndependentSample FiniteLebesgue MarkovIntegral.
From Quince.Analysis Require Import Exp Ln Sqrt FiniteMax.
From Quince.Learning Require Import FiniteAgnostic SignAverage SignMassart Symmetrisation SymmetrisationGhost
  GhostSigns GhostSignAverage VcDimension SauerPolynomial GrowthDeviation.

Local Open Scope hierarchy_scope.

(** * 1. The expected deviation and Markov's inequality *)

Section Deviation.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X Z : Type} `{IsSigmaAlgebra X}
    `{IsSigmaAlgebra Z} (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (z : nat -> X -> Z) (mz : forall k, IsMeasurableMap (z k))
    (hi : IndependentSeq P z) (hl : IdenticalLaws P z)
    (err : nat -> Z -> HProp) (merr : forall i, is_measurable (err i)).

  Local Notation mu := (pmeasure P).
  #[local] Instance ismeasure_dev : IsMeasure mu := @ismeasure_pmeasure X _ _ P _.

  Local Notation risk01 := (risk P z (loss01 err)).
  Local Notation emp01 := (emp_risk z (loss01 err)).

  (** The ghost gap of Theorem 6.11 reads the gaps through [|·|]. *)
  Let mabs : @IsMeasurableMap R R measurable_R measurable_R Rabs
    := @measurable_real_abs _ _ R measurable_R issigmaalgebra_R idmap _.

  Let abs_unit (a : R) (h : Rabs a ≤ 1) : (0 ≤ Rabs a) * (Rabs a ≤ 1) := (Rabs_pos a, h).

  Section Size.

    Context (m : nat) (hm : (0 < m)%nat).

    Lemma unif_term_le (i : nat) (x : X) : Rabs (emp01 i m x - risk01 i) ≤ unif_dev P z (loss01 err) m x.
    Proof.
      refine (to_real_sup_ub (fun i => Rabs (emp01 i m x - risk01 i)) 1 (fun i => Rabs_pos _) _ i).
      intros k. destruct (emp_unit z (loss01 err) (loss01_unit err) m hm k x) as [a0 a1].
      destruct (risk_unit P z mz (loss01 err) (measurable_loss01 err merr) (loss01_unit err) k) as [b0 b1]. apply Rabs_le; linarith.
    Qed.

    Lemma unif_dev_unit (x : X) : (0 ≤ unif_dev P z (loss01 err) m x) * (unif_dev P z (loss01 err) m x ≤ 1).
    Proof.
      split; [exact (to_real_nonneg _) |]. refine (to_real_sup_le _ 1 (Rlt_le_incl _ _ Rlt_0_1) _).
      intros k. destruct (emp_unit z (loss01 err) (loss01_unit err) m hm k x) as [a0 a1].
      destruct (risk_unit P z mz (loss01 err) (measurable_loss01 err merr) (loss01_unit err) k) as [b0 b1]. apply Rabs_le; linarith.
    Qed.

    #[local] Instance integrable_unif_dev : IsIntegrable mu (unif_dev P z (loss01 err) m).
    Proof.
      refine (integrable_bounded P _ 1 _).
      2: { intros x. destruct (unif_dev_unit x) as [a0 a1]. rewrite (Rabs_pos_eq _ a0). exact a1. }
      exact (measurable_unif_dev P z mz (loss01 err) (measurable_loss01 err merr) m).
    Qed.

    (** (6.4) with Massart's constant:
        [E sup_i |L_S(h_i) - L_D(h_i)| ≤ √(2 ln (2T) / m)]. *)
    Theorem expected_dev_growth (T : R) (hT : GrowthBound err (m + m) T)
      : expectation P (unif_dev P z (loss01 err) m) ≤ sqrt (2 * ln (2 * T) / INR m).
    Proof.
      refine (Rle_trans _ _ _ (symmetrisation_ghost P z mz hi hl (loss01 err) (measurable_loss01 err merr)
                                 (loss01_unit err) m hm) _).
      change (expectation P (fun x => seq_gap (loss01 err) Rabs m (fun k => z k x)) ≤ sqrt (2 * ln (2 * T) / INR m)).
      rewrite (ghost_signed P z mz hi hl (loss01 err) (measurable_loss01 err merr) (loss01_unit err) Rabs mabs
                 abs_unit m hm).
      assert (hf : forall t : Fin m -> Bool, IsIntegrable mu (fun x => signed_dev z (loss01 err) Rabs m t x * sign_mass m)).
      { intros t. pose proof (measurable_signed_dev z mz (loss01 err) (measurable_loss01 err merr) Rabs mabs m hm t).
        refine (integrable_bounded P _ (sign_mass m) _). intros x. rewrite Rabs_mult.
        destruct (signed_dev_unit z (loss01 err) (loss01_unit err) Rabs abs_unit m hm t x) as [a0 a1].
        rewrite (Rabs_pos_eq _ (sign_mass_nonneg m)), (Rabs_pos_eq _ a0).
        refine (Rle_trans _ (1 * sign_mass m) _ (Rmult_le_compat_r _ _ _ (sign_mass_nonneg m) a1) _).
        rewrite Rmult_1_l. exact (Rle_refl _). }
      pose proof (integrable_fsum mu (fun t x => signed_dev z (loss01 err) Rabs m t x * sign_mass m) hf).
      rewrite <- (expectation_const P (sqrt (2 * ln (2 * T) / INR m))).
      refine (expectation_mono P _ _ _). intros x. exact (signed_growth err m hm (fun k => z k x) T hT).
    Qed.

    (** Theorem 6.11 with Massart's constant, in Markov's form:
        [P(sup_i |L_S(h_i) - L_D(h_i)| ≥ ε) ≤ √(2 ln (2T) / m) / ε]. *)
    Theorem uc_growth (T : R) (hT : GrowthBound err (m + m) T) (eps : R) (he : 0 < eps)
      : P (ge_event (unif_dev P z (loss01 err) m) eps) ≤ sqrt (2 * ln (2 * T) / INR m) / eps.
    Proof.
      pose proof (measurable_unif_dev P z mz (loss01 err) (measurable_loss01 err merr) m).
      pose proof (markov P (unif_dev P z (loss01 err) m) (fun x => fst (unif_dev_unit x)) _
                    (measurable_ge_event (unif_dev P z (loss01 err) m) eps) eps (fun x h => h)) as hk.
      pose proof (Rle_trans _ _ _ hk (expected_dev_growth T hT)) as h.
      apply (Rmult_le_reg_l eps); [exact he |].
      refine (Rle_trans _ _ _ h (Rle_rewrite_r _ (Rle_refl _))). field_paths. exact (Rlt_Req_neq' _ he).
    Qed.

    (** * 2. Finite VC dimension and ERM *)

    (** Outside an event of probability at most [√(2 ln (2T) / m) / (ε/2)],
        every empirical risk minimiser [h_j] has risk within [ε] of every
        [h_i] (Lemma 4.2 on an [ε/2]-representative sample). *)
    Theorem erm_growth (T : R) (hT : GrowthBound err (m + m) T) (eps : R) (he : 0 < eps)
      : {B : X -> HProp & prod (is_measurable B)
          (prod (P B ≤ sqrt (2 * ln (2 * T) / INR m) / (eps / 2))
            (forall (x : X) (j : nat), ~ B x -> (forall i, emp01 j m x ≤ emp01 i m x)
             -> forall i, risk01 j ≤ risk01 i + eps))}.
    Proof.
      assert (he2 : 0 < eps / 2) by exact (Rdiv_pos _ _ he Rlt_0_2).
      pose proof (measurable_unif_dev P z mz (loss01 err) (measurable_loss01 err merr) m).
      exists (ge_event (unif_dev P z (loss01 err) m) (eps / 2)).
      refine (measurable_ge_event _ _, (uc_growth T hT _ he2, _)).
      intros x j nb hmin i.
      assert (hlt : unif_dev P z (loss01 err) m x < eps / 2).
      { destruct (Rle_lt_dec (eps / 2) (unif_dev P z (loss01 err) m x)) as [l | l]; [elim (nb l) | exact l]. }
      refine (erm_of_representative (i + j) (fun k => emp01 k m x) risk01 eps
                (fun k _ => Rle_lt_trans _ _ _ (unif_term_le k x) hlt) j _ (fun k _ => hmin k) i _);
        exact _.
    Qed.

    Section VCdim.

      Context (d : nat) (hv : VCdimLe (err_bool err) d) (hd : (0 < d)%nat) (hdm : (d <= m + m)%nat).

      (** Uniform convergence for a class of VC dimension at most [d]. *)
      Corollary uc_vcdim (eps : R) (he : 0 < eps)
        : P (ge_event (unif_dev P z (loss01 err) m) eps)
          ≤ sqrt (2 * ln (2 * pow (exp 1 * INR (m + m) / INR d) d) / INR m) / eps.
      Proof. exact (uc_growth _ (growth_bound_of_vcdim err d hv (m + m) hd hdm) eps he). Qed.

      (** Agnostic PAC learnability by ERM for a class of VC dimension at
          most [d] (Theorem 6.7, 3 ⇒ 2). *)
      Corollary erm_vcdim (eps : R) (he : 0 < eps)
        : {B : X -> HProp & prod (is_measurable B)
            (prod (P B ≤ sqrt (2 * ln (2 * pow (exp 1 * INR (m + m) / INR d) d) / INR m) / (eps / 2))
              (forall (x : X) (j : nat), ~ B x -> (forall i, emp01 j m x ≤ emp01 i m x)
               -> forall i, risk01 j ≤ risk01 i + eps))}.
      Proof. exact (erm_growth _ (growth_bound_of_vcdim err d hv (m + m) hd hdm) eps he). Qed.

    End VCdim.

  End Size.

End Deviation.
