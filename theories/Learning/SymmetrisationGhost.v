(** Symmetrisation, the first step of the proofs of Theorem 6.11 and
    Lemma 26.2 of Shalev-Shwartz and Ben-David: the expected largest gap
    between empirical and true risk is at most the expected largest gap
    between the two empirical risks,
    [E sup_i |L_S(h_i) - L_D(h_i)| ≤ E sup_i |L_{S'}(h_i) - L_S(h_i)|]
    ([symmetrisation_ghost]).

    SymmetrisationBlock's expectations on a set [C] of the first block,
    split by the sign of [L_S(h_i) - L_D(h_i)], give
    [E[1_C |L_S(h_i) - L_D(h_i)|] ≤ E[1_C sup_j |L_{S'}(h_j) - L_S(h_j)|]]
    ([ec_adev]). For any family of functions of the first block bounded
    so on each of its sets, splitting again by which term is larger
    extends the bound to the maximum over [i ≤ n] ([ec_dmax]), and
    monotone convergence to the supremum over all [i]
    ([expectation_sup_block]); Representativeness applies it to the
    one-sided deviation [max (0, L_D(h_i) - L_S(h_i))].

    Original; Shalev-Shwartz and Ben-David, *Understanding Machine
    Learning* (2014), authors' online copy, proof of Theorem 6.11,
    pp. 76-77 (equations (6.4) and (6.5)), for the statement.

    Contents:
    1. One hypothesis
    2. A supremum of functions of the block

    Layer: Learning.
    Dependencies: SymmetrisationBlock, Symmetrisation, FiniteAgnostic; Probability
    IndependentProduct, SampleBlock, VarianceSum, Independence, IndependentSample,
    LebesgueExpectation, ProbabilityMeasure; Measure
    Integral, Integrable, IntegrableFinite, IntegralScaling,
    MeasurableExtended, ExtendedSup, ExtendedSeries, ExtendedArith,
    ExtendedReal, IndicatorReal, MeasurableReal, SigmaGenerated,
    FiniteMeasure, Measure, MeasurableMap, Borel, SigmaAlgebra; Analysis
    SquareSums; Reals Axioms, Derived, Ring, Order, Inequalities, Abs,
    AbsTriangle, MinMax; Numbers Linarith; Hierarchy Operations,
    Notations, Orders, HPropLattice, Subsets, RangeSum, Projective; HoTT
    Basics, Types, Truncations, ExcludedMiddle, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice Subsets RangeSum Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import SquareSums.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel Measure FiniteMeasure SigmaGenerated
  MeasurableReal Integral Integrable IndicatorReal ExtendedReal ExtendedArith ExtendedSeries IntegralScaling
  IntegrableFinite ExtendedSup MeasurableExtended.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence IndependentSample
  VarianceSum SampleBlock IndependentProduct.
From Quince.Learning Require Import FiniteAgnostic Symmetrisation SymmetrisationBlock.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance measurable_ennreal.

Section Ghost.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X Z : Type} `{IsSigmaAlgebra X}
    `{IsSigmaAlgebra Z} (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (z : nat -> X -> Z) (mz : forall k, IsMeasurableMap (z k))
    (hi : IndependentSeq P z) (hl : IdenticalLaws P z)
    (loss : nat -> Z -> R) (mloss : forall i, IsMeasurableMap (loss i))
    (hloss : forall i w, (0 ≤ loss i w) * (loss i w ≤ 1))
    (m : nat) (hm : (0 < m)%nat).

  Local Notation mu := (pmeasure P).
  Local Notation riskl := (risk P z loss).
  Local Notation emp := (emp_risk z loss).
  Local Notation ghost_risk := (ghost_risk z loss).
  Local Notation ghost_dev := (ghost_dev z loss).
  Local Notation unif_dev := (unif_dev P z loss).

  (** The σ-algebra of the first [m] points. *)
  Local Notation G := (measurable_generated (block_event z m)).

  (** [E[1_C h]]. *)
  Local Notation EC C h := (expectation P (fun x => rind C x * h x)).

  #[local] Instance measurable_emp_at (i : nat) : IsMeasurableMap (emp i m)
    := measurable_emp z mz loss mloss i m.
  #[local] Instance measurable_ghost_risk_at (i : nat) : IsMeasurableMap (ghost_risk i m)
    := measurable_ghost_risk z mz loss mloss i m.
  #[local] Instance measurable_ghost_dev_at : IsMeasurableMap (ghost_dev m)
    := measurable_ghost_dev z mz loss mloss m.

  (** * 1. One hypothesis *)

  Definition adev (i : nat) (x : X) : R := Rabs (emp i m x - riskl i).

  Example adev_at (i : nat) (x : X) : adev i x = Rabs (emp i m x - riskl i) := idpath.

  Lemma adev_unit (i : nat) (x : X) : (0 ≤ adev i x) * (adev i x ≤ 1).
  Proof.
    destruct (emp_unit z loss hloss m hm i x) as [a0 a1].
    destruct (risk_unit P z mz loss mloss hloss i) as [b0 b1].
    split; [exact (Rabs_pos _) | apply Rabs_le; linarith].
  Qed.

  Lemma measurable_dev_block (i : nat) : @IsMeasurableMap X R G _ (fun x => emp i m x - riskl i).
  Proof.
    pose proof (issigmaalgebra_generated (block_event z m)) as sG.
    pose proof (measurable_emp_block z loss mloss m i) as me.
    exact (@measurable_real_plus _ _ X G sG _ _ me (measurable_real_const (H1 := G) _)).
  Qed.

  Lemma measurable_adev_block (i : nat) : @IsMeasurableMap X R G _ (adev i).
  Proof.
    pose proof (issigmaalgebra_generated (block_event z m)) as sG.
    pose proof (measurable_dev_block i) as md.
    exact (transport (@IsMeasurableMap X R G _) (path_forall _ _ (fun x => (Rabs_Rmax _)^))
             (@measurable_real_max _ _ X G sG _ _ md (@measurable_real_opp _ _ X G sG _ md))).
  Qed.

  #[local] Instance measurable_adev (i : nat) : IsMeasurableMap (adev i).
  Proof. unfold adev. exact _. Qed.

  Lemma ghost_dev_abs (x : X) : Rabs (ghost_dev m x) ≤ 1.
  Proof. exact (unit_abs _ (ghost_dev_unit z loss hloss m hm x)). Qed.

  (** [E[1_C |L_S(h_i) - L_D(h_i)|] ≤ E[1_C sup_j |L_{S'}(h_j) - L_S(h_j)|]]. *)
  Lemma ec_adev (C : X -> HProp) (gC : G C) (i : nat) : EC C (adev i) ≤ EC C (ghost_dev m).
  Proof.
    pose proof (measurable_of_block z mz m C gC) as mC.
    set (h := fun x => emp i m x - riskl i).
    pose proof (measurable_dev_block i) as mhG.
    assert (mh : IsMeasurableMap h) by (unfold h; exact _).
    pose proof (fun x => unit_abs _ (adev_unit i x)) as ba.
    rewrite (ec_split P C mC h (adev i) ba), (ec_split P C mC h (ghost_dev m) ghost_dev_abs).
    pose proof (block_cut_le z m C gC h mhG) as g1. pose proof (block_cut_gt z m C gC h mhG) as g2.
    pose proof (measurable_of_block z mz m _ g1) as m1. pose proof (measurable_of_block z mz m _ g2) as m2.
    pose proof (fun x => ghost_term_le z loss hloss m hm i x) as tl.
    assert (bd : forall c, (Rabs c ≤ 1) -> forall x, Rabs (c * (emp i m x - ghost_risk i m x)) ≤ 1).
    { intros c hc x. refine (mult_unit_le _ _ hc _). rewrite Rabs_minus_sym.
      exact (snd (ghost_term_unit z loss hloss m hm i x)). }
    assert (bd' : forall c, (Rabs c ≤ 1) -> forall x, Rabs (c * (emp i m x - riskl i)) ≤ 1).
    { intros c hc x. refine (mult_unit_le _ _ hc _). rewrite <- (Rabs_Rabsolu (emp i m x - riskl i)).
      exact (unit_abs _ (adev_unit i x)). }
    assert (n1 : Rabs (- (1 : R)) ≤ 1) by (rewrite Rabs_Ropp, Rabs_R1; exact (Rle_refl _)).
    assert (p1 : Rabs (1 : R) ≤ 1) by (rewrite Rabs_R1; exact (Rle_refl _)).
    apply Rplus_le_compat.
    - assert (e1 : forall x, (C ⊓ preimage h (ray_le 0)) x -> adev i x = - (1 : R) * (emp i m x - riskl i)).
      { intros x [_ l]. unfold adev. rewrite (Rabs_left1 _ l). unfold h. ring_paths. }
      rewrite (ec_congr P _ _ _ e1), (ec_emp_ghost P z mz hi hl loss mloss hloss m hm _ g1 i).
      refine (ec_le P _ m1 _ _ (bd _ n1) ghost_dev_abs _). intros x _.
      assert (q : - (1 : R) * (emp i m x - ghost_risk i m x) = ghost_risk i m x - emp i m x)
        by ring_paths.
      rewrite q. pose proof (Rle_abs (ghost_risk i m x - emp i m x)). pose proof (tl x). linarith.
    - assert (e2 : forall x, (C ⊓ level_gt h 0) x -> adev i x = 1 * (emp i m x - riskl i)).
      { intros x [_ l]. unfold adev. unfold level_gt, h in l. cbn in l.
        rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ l)). ring_paths. }
      rewrite (ec_congr P _ _ _ e2), (ec_emp_ghost P z mz hi hl loss mloss hloss m hm _ g2 i).
      refine (ec_le P _ m2 _ _ (bd _ p1) ghost_dev_abs _). intros x _.
      rewrite Rmult_1_l. pose proof (Rle_abs (emp i m x - ghost_risk i m x)) as r.
      rewrite Rabs_minus_sym in r. pose proof (tl x). linarith.
  Qed.

  (** * 2. A supremum of functions of the block *)

  Section Family.

    (** A family [d] of functions of the first block, with values in
        [[0, 1]], each below [F] in expectation on every set of the block. *)
    Context (d : nat -> X -> R) (hd : forall i x, (0 ≤ d i x) * (d i x ≤ 1))
      (md : forall i, @IsMeasurableMap X R G _ (d i)) (md' : forall i, IsMeasurableMap (d i))
      (F : X -> R) `{!IsMeasurableMap F} (hF : forall x, (0 ≤ F x) * (F x ≤ 1))
      (ec : forall i C, G C -> EC C (d i) ≤ EC C F).

    #[local] Existing Instance md'.

    (** [max_{i ≤ n} d_i]. *)
    Fixpoint dmax (n : nat) (x : X) : R
      := match n with
         | O => d 0 x
         | S n => Rmax (dmax n x) (d (S n) x)
         end.

    Example dmax_one (x : X) : dmax 1 x = Rmax (d 0 x) (d 1 x) := idpath.

    Lemma dmax_unit (n : nat) (x : X) : (0 ≤ dmax n x) * (dmax n x ≤ 1).
    Proof.
      induction n as [| n IH]; [exact (hd 0 x) |].
      destruct IH as [a0 a1]. destruct (hd (S n) x) as [b0 b1]. split.
      - exact (Rle_trans _ _ _ a0 (Rmax_l _ _)).
      - exact (Rmax_lub _ _ _ a1 b1).
    Qed.

    #[local] Instance measurable_dmax (n : nat) : IsMeasurableMap (dmax n).
    Proof. induction n as [| n IH]; cbn; exact _. Qed.

    Lemma measurable_dmax_block (n : nat) : @IsMeasurableMap X R G _ (dmax n).
    Proof.
      pose proof (issigmaalgebra_generated (block_event z m)) as sG.
      induction n as [| n IH]; [exact (md 0) |].
      exact (@measurable_real_max _ _ X G sG _ _ IH (md (S n))).
    Qed.

    Lemma ec_dmax (n : nat) : forall C, G C -> EC C (dmax n) ≤ EC C F.
    Proof.
      pose proof (fun x => unit_abs _ (hF x)) as bF.
      induction n as [| n IH]; intros C gC; [exact (ec 0 C gC) |].
      pose proof (measurable_of_block z mz m C gC) as mC.
      pose proof (issigmaalgebra_generated (block_event z m)) as sG.
      set (h := fun x => d (S n) x - dmax n x).
      assert (mhG : @IsMeasurableMap X R G _ h).
      { exact (@measurable_real_plus _ _ X G sG _ _ (md (S n))
                 (@measurable_real_opp _ _ X G sG _ (measurable_dmax_block n))). }
      assert (mh : IsMeasurableMap h) by (unfold h; exact _).
      pose proof (fun x => unit_abs _ (dmax_unit (S n) x)) as bS.
      rewrite (ec_split P C mC h (dmax (S n)) bS), (ec_split P C mC h F bF).
      pose proof (block_cut_le z m C gC h mhG) as g1. pose proof (block_cut_gt z m C gC h mhG) as g2.
      apply Rplus_le_compat.
      - assert (e1 : forall x, (C ⊓ preimage h (ray_le 0)) x -> dmax (S n) x = dmax n x).
        { intros x [_ l]. cbn. apply Rmax_left. unfold h in l. cbn in l. linarith. }
        rewrite (ec_congr P _ _ _ e1). exact (IH _ g1).
      - assert (e2 : forall x, (C ⊓ level_gt h 0) x -> dmax (S n) x = d (S n) x).
        { intros x [_ l]. cbn. apply Rmax_right. unfold level_gt, h in l. cbn in l. linarith. }
        rewrite (ec_congr P _ _ _ e2). exact (ec (S n) _ g2).
    Qed.

    Lemma le_dmax (i : nat) (x : X) : d i x ≤ dmax i x.
    Proof. destruct i as [| i]; [exact (Rle_refl _) | exact (Rmax_r _ _)]. Qed.

    (** The supremum of the family is the supremum of the finite maxima. *)
    Lemma sup_dmax (x : X)
      : sup_seq (fun i => of_real (d i x)) = sup_seq (fun n => of_real (dmax n x)).
    Proof.
      apply (antisymmetry (≤)).
      - apply sup_seq_le. intros i.
        exact (transitivity (of_real_le _ _ (le_dmax i x)) (le_sup_seq (fun n => of_real (dmax n x)) i)).
      - apply sup_seq_le. intros n. induction n as [| n IH].
        + exact (le_sup_seq (fun i => of_real (d i x)) 0).
        + cbn. destruct (Rle_lt_dec (dmax n x) (d (S n) x)) as [l | l].
          * rewrite (Rmax_right _ _ l). exact (le_sup_seq (fun i => of_real (d i x)) (S n)).
          * rewrite (Rmax_left _ _ (Rlt_le_incl _ _ l)). exact IH.
    Qed.

    (** [E sup_i d_i ≤ E F]: the bound passes to finite maxima by
        splitting the sets of the block, then to the supremum by
        monotone convergence. *)
    Theorem expectation_sup_block
      : expectation P (fun x => to_real (sup_seq (fun i => of_real (d i x)))) ≤ expectation P F.
    Proof.
      assert (hn : forall n, expectation P (dmax n) ≤ expectation P F).
      { intros n. pose proof (ec_dmax n ⊤ (@measurable_top X G (issigmaalgebra_generated _))) as q.
        assert (t : forall F' : X -> R, (fun x => rind ⊤ x * F' x) = F').
        { intros F'. apply path_forall. intros x. rewrite (rind_in ⊤ x tt). apply Rmult_1_l. }
        rewrite !t in q. exact q. }
      set (Sv := fun x => sup_seq (fun n => of_real (dmax n x))).
      assert (fin : forall x, Sv x <> infty).
      { intros x. exact (finite_le _ _ (sup_seq_le _ (of_real 1) (fun n => of_real_le _ _ (snd (dmax_unit n x))))
                           (of_real_ne_infty 1)). }
      assert (eu : forall x, of_real (to_real (sup_seq (fun i => of_real (d i x)))) = Sv x).
      { intros x. rewrite sup_dmax. exact (of_real_to_real _ (fin x)). }
      pose proof (measurable_sup_seq (fun i x => of_real (d i x)) (fun i => _)).
      pose proof (fun n => integrable_bounded P (dmax n) 1 (fun x => unit_abs _ (dmax_unit n x))) as iv.
      unfold expectation.
      rewrite (integral_nonneg_eq mu (fun x => to_real (sup_seq (fun i => of_real (d i x))))
                 (fun x => to_real_nonneg _)).
      rewrite (ap (lintegral mu) (path_forall _ _ eu)).
      unfold Sv. rewrite (lintegral_sup_seq mu (fun n x => of_real (dmax n x)) (fun n => _)
                            (fun n x => of_real_le _ _ (Rmax_l _ _))).
      rewrite (ap sup_seq (path_forall _ _ (fun n => lintegral_integral mu (dmax n) (fun x => fst (dmax_unit n x))))).
      exact (to_real_sup_le _ _ (expectation_nonneg P _ (fun x => fst (hF x))) hn).
    Qed.

  End Family.

  (** Equations (6.4) to (6.5) of the proof of Theorem 6.11: the expected
      uniform deviation is at most the expected gap to a ghost sample. *)
  Theorem symmetrisation_ghost : expectation P (unif_dev m) ≤ expectation P (ghost_dev m).
  Proof.
    exact (expectation_sup_block adev adev_unit measurable_adev_block measurable_adev (ghost_dev m)
             (ghost_dev_unit z loss hloss m hm) (fun i C gC => ec_adev C gC i)).
  Qed.

End Ghost.
