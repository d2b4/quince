(** The representativeness of a sample and its concentration, the
    McDiarmid step of Theorem 26.5 of Shalev-Shwartz and Ben-David. For a
    countable class of hypotheses with losses [loss i] in [[0, 1]] and
    risks [r i] in [[0, 1]], the representativeness of a sample [y] of
    size [m] is [sup_i (r_i - L_y(h_i))] ([rep_of]). The supremum is
    taken in [[0, ∞]] over the terms [max (0, r_i - L_y(h_i))], so it
    is the book's [Rep_D(F, S)] for the class with a hypothesis of risk
    and loss [0] added; it equals the book's whenever that is
    non-negative, and is never smaller.

    Changing one point of the sample moves every empirical risk by at
    most [1/m] (GhostSigns' [seq_risk_close]), so the representativeness
    moves by at most [1/m] ([rep_bounded_difference]); it reads only the
    first [m] points ([rep_of_agree]). For an independent sample, McDiarmid's
    inequality over the sample space ([McDiarmidSharp.mcdiarmid]) then
    gives [P (Rep - E Rep ≥ t) ≤ e^{-2 m t²}] ([rep_concentration]).
    The first steps of Lemma 26.2, the ghost sample and random signs,
    are RepresentativenessGhost's.

    Original; Shalev-Shwartz and Ben-David, *Understanding Machine
    Learning* (2014), authors' online copy, section 26.1: the definition
    of [Rep_D(F, S)] (p. 376) and the proof of Theorem 26.5 (p. 378),
    which applies Lemma 26.4 (McDiarmid) with constant [2c/m] to the
    representativeness, as docs/hints/20-learning.md records it.

    Contents:
    1. The representativeness of a sequence
    2. Bounded differences
    3. Measurability
    4. Concentration

    Layer: Learning.
    Dependencies: FiniteAgnostic, SignAverage, Symmetrisation, SymmetrisationBlock,
    SymmetrisationGhost, GhostSigns;
    Probability Expectation, SampleBlock, McDiarmidSharp, McDiarmid,
    SubGaussian, MarkovIntegral, IndependentSample, Independence,
    LebesgueExpectation, ProbabilityMeasure; Measure IndicatorReal, SequenceSigma,
    MeasurableExtended, IntegrableFinite, IntegralScaling, ExtendedSup,
    ExtendedSeries, ExtendedReal,
    MeasurableReal, SigmaGenerated, MeasurableMap, Borel, SigmaAlgebra;
    Analysis Exp; Reals Axioms, Derived, Ring, Order, Inequalities, Abs, MinMax;
    Numbers Linarith; Hierarchy Operations, Notations, HPropLattice, Subsets, RangeSum,
    Projective; HoTT
    Basics, Types, Truncations, ExcludedMiddle, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets RangeSum Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel SigmaGenerated MeasurableReal
  ExtendedReal ExtendedSeries ExtendedSup IntegralScaling IntegrableFinite MeasurableExtended
  SequenceSigma IndicatorReal.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence
  IndependentSample MarkovIntegral SubGaussian McDiarmid McDiarmidSharp SampleBlock Expectation.
From Quince.Learning Require Import FiniteAgnostic SignAverage Symmetrisation SymmetrisationBlock
  SymmetrisationGhost GhostSigns.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_ennreal.
#[local] Existing Instance measurable_seq.

(** * 1. The representativeness of a sequence *)

Section Sequences.

  Context `{Univalence} `{ExcludedMiddle} {Z : Type} `{IsSigmaAlgebra Z}
    (loss : nat -> Z -> R) (mloss : forall i, IsMeasurableMap (loss i))
    (hloss : forall i w, (0 ≤ loss i w) * (loss i w ≤ 1))
    (r : nat -> R) (hr : forall i, (0 ≤ r i) * (r i ≤ 1)).

  #[local] Instance issigmaalgebra_seq_rep : @IsSigmaAlgebra (nat -> Z) measurable_seq
    := issigmaalgebra_generated _.

  (** The term of [h_i], [max (0, r_i - L_y(h_i))]. *)
  Definition rep_term (m : nat) (y : nat -> Z) (i : nat) : R := Rmax 0 (r i - seq_risk loss i m y).

  (** [Rep = sup_i (r_i - L_y(h_i))], with the zero hypothesis's [0]. *)
  Definition rep_of (m : nat) (y : nat -> Z) : R
    := to_real (sup_seq (fun i => of_real (rep_term m y i))).

  Example rep_term_at (m : nat) (y : nat -> Z) (i : nat)
    : rep_term m y i = Rmax 0 (r i - sum_range (fun k => loss i (y k)) m / INR m)
    := idpath.

  Lemma rep_term_unit (m : nat) (y : nat -> Z) (i : nat)
    : (0 ≤ rep_term m y i) * (rep_term m y i ≤ 1).
  Proof.
    split; [exact (Rmax_l _ _) |]. unfold rep_term.
    pose proof (seq_risk_nonneg loss hloss i m y). destruct (hr i). apply Rmax_lub; linarith.
  Qed.

  Lemma rep_of_unit (m : nat) (y : nat -> Z) : (0 ≤ rep_of m y) * (rep_of m y ≤ 1).
  Proof.
    split.
    - refine (Rle_trans _ _ _ (fst (rep_term_unit m y 0)) _).
      exact (to_real_sup_ub _ 1 (fun i => fst (rep_term_unit m y i))
               (fun i => snd (rep_term_unit m y i)) 0).
    - exact (to_real_sup_le _ 1 (Rlt_le_incl _ _ Rlt_0_1) (fun i => snd (rep_term_unit m y i))).
  Qed.

  (** [rep_of m] reads only the first [m] places. *)
  Lemma rep_of_agree (m : nat) (y y' : nat -> Z) (h : forall j, (j < m)%nat -> y j = y' j)
    : rep_of m y = rep_of m y'.
  Proof.
    assert (e : forall i, seq_risk loss i m y = seq_risk loss i m y').
    { intros i. unfold seq_risk. apply (ap (fun s => s / INR m)).
      exact (sum_range_congr_lt _ _ m (fun j l => ap (loss i) (h j l))). }
    unfold rep_of, rep_term. apply (ap (fun u => to_real (sup_seq u))). apply path_forall. intros i.
    rewrite (e i). reflexivity.
  Qed.

  (** * 2. Bounded differences *)

  Section Close.

    Context (m : nat) (hm : (0 < m)%nat) (y y' : nat -> Z) (k : nat)
      (agree : forall j, j <> k -> y j = y' j).

    Lemma rep_of_close : rep_of m y ≤ rep_of m y' + / INR m.
    Proof.
      pose proof (Rinv_pos _ (INR_pos m hm)) as pm.
      pose proof (fst (rep_of_unit m y')) as r0.
      assert (c0 : 0 ≤ rep_of m y' + / INR m) by linarith.
      refine (to_real_sup_le _ _ c0 _). intros i.
      pose proof (to_real_sup_ub _ 1 (fun i => fst (rep_term_unit m y' i))
                    (fun i => snd (rep_term_unit m y' i)) i) as u.
      change (to_real (sup_seq (fun i => of_real (rep_term m y' i)))) with (rep_of m y') in u.
      pose proof (seq_risk_close loss hloss m hm y y' k agree i) as c. unfold rep_term in *.
      pose proof (Rmax_l 0 (r i - seq_risk loss i m y')). pose proof (Rmax_r 0 (r i - seq_risk loss i m y')).
      apply Rmax_lub; linarith.
    Qed.

  End Close.

  (** The representativeness has bounded differences [1/m]. *)
  Theorem rep_bounded_difference (m : nat) (hm : (0 < m)%nat) (y y' : nat -> Z) (k : nat)
    (agree : forall j, j <> k -> y j = y' j)
    : Rabs (rep_of m y - rep_of m y') ≤ / INR m.
  Proof.
    pose proof (rep_of_close m hm y y' k agree).
    pose proof (rep_of_close m hm y' y k (fun j q => (agree j q)^)).
    apply Rabs_le; linarith.
  Qed.

  (** * 3. Measurability *)

  Lemma measurable_loss_coord (i k : nat) : IsMeasurableMap (fun y : nat -> Z => loss i (y k)).
  Proof.
    exact (measurable_compose (fun y : nat -> Z => y k) (loss i)
             (IsMeasurableMap0 := measurable_coord k) (IsMeasurableMap1 := mloss i)).
  Qed.

  Global Instance measurable_rep_term (m i : nat) : IsMeasurableMap (fun y => rep_term m y i).
  Proof.
    unfold rep_term, seq_risk.
    pose proof (measurable_sum_range _ (fun k => measurable_loss_coord i k) m). exact _.
  Qed.

  Global Instance measurable_rep_of (m : nat) : IsMeasurableMap (rep_of m).
  Proof.
    unfold rep_of.
    pose proof (measurable_sup_seq (fun i y => of_real (rep_term m y i)) (fun i => _)). exact _.
  Qed.

End Sequences.

(** * 4. Concentration *)

Section Concentration.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X Z : Type} `{IsSigmaAlgebra X}
    `{IsSigmaAlgebra Z} (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (z : nat -> X -> Z) (mz : forall k, IsMeasurableMap (z k)) (hi : IndependentSeq P z)
    (loss : nat -> Z -> R) (mloss : forall i, IsMeasurableMap (loss i))
    (hloss : forall i w, (0 ≤ loss i w) * (loss i w ≤ 1)).

  #[local] Instance issigmaalgebra_seq_conc : @IsSigmaAlgebra (nat -> Z) measurable_seq
    := issigmaalgebra_generated _.

  Local Notation rep m := (rep_of loss (risk P z loss) m).

  (** McDiarmid for the representativeness of the first [m] points:
      [P (Rep - E Rep ≥ t) ≤ e^{-2 m t²}]. *)
  Theorem rep_concentration (m : nat) (hm : (0 < m)%nat) (t : R) (ht : 0 ≤ t)
    : P (ge_event (deviation P z (rep m)) t) ≤ exp (- (2 * (INR m * (t * t)))).
  Proof.
    pose proof (INR_pos m hm) as pm.
    assert (hc : forall k : nat, 0 < / INR m) by (intros _; exact (Rinv_pos _ pm)).
    assert (w : sum_range (fun k => / INR m * / INR m) m = / INR m).
    { rewrite sum_range_const, <- INR_of_nat. field_paths. exact (Rlt_Req_neq' _ pm). }
    assert (hw : 0 < sum_range (fun k => / INR m * / INR m) m) by (rewrite w; exact (Rinv_pos _ pm)).
    pose proof (mcdiarmid P z mz hi m (fun _ => / INR m) (rep m)
                  (measurable_rep_of loss mloss (risk P z loss) m)
                  (rep_of_agree loss (risk P z loss) m)
                  (fun k y y' a => rep_bounded_difference loss hloss (risk P z loss)
                                       (risk_unit P z mz loss mloss hloss) m hm y y' k a)
                  hc hw t ht) as q.
    rewrite w in q.
    assert (e : - (2 * (t * t)) / / INR m = - (2 * (INR m * (t * t)))).
    { field_paths. split; [exact (Rlt_Req_neq' _ pm) | exact (Rlt_Req_neq' _ Rlt_0_1)]. }
    rewrite e in q. exact q.
  Qed.

End Concentration.
