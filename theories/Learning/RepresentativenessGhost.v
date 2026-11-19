(** The first steps of Lemma 26.2 of Shalev-Shwartz and Ben-David for
    the representativeness [Rep] of Representativeness: on each set of
    the first block's σ-algebra, [max (0, L_D(h_i) - L_S(h_i))] is below
    the one-sided ghost gap [sup_j max (0, L_{S'}(h_j) - L_S(h_j))]
    ([ec_rdev]), so SymmetrisationGhost's [expectation_sup_block] gives
    [E Rep ≤ E sup_i max (0, L_{S'}(h_i) - L_S(h_i))]
    ([rep_symmetrisation]), and GhostSignAverage's sign average turns
    the right side into [E E_σ sup_i max (0, Σ_k σ_k (ℓ_i(z k) - ℓ_i(z (m + k))) / m)]
    ([rep_signed]). The bound [E Rep ≤ 2 E R(ℓ ∘ H ∘ S)] and Theorem
    26.5 are Rademacher complexity (a2b).

    Original; Shalev-Shwartz and Ben-David, *Understanding Machine
    Learning* (2014), authors' online copy, section 26.1: the proof of
    Lemma 26.2 (pp. 376-377), (26.6) and (26.9); the difference is
    written the other way round from the book's, as in GhostSigns.

    Contents:
    1. Symmetrisation

    Layer: Learning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations Subsets Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel SigmaGenerated MeasurableReal
  MeasurableExtended
  SequenceSigma IndicatorReal.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence
  IndependentSample SampleBlock Expectation.
From Quince.Learning Require Import FiniteAgnostic SignAverage Symmetrisation SymmetrisationBlock
  SymmetrisationGhost GhostSigns GhostSignAverage Representativeness.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_ennreal.
#[local] Existing Instance measurable_seq.

(** * 1. Symmetrisation *)

Section Symmetrise.

  Context `{HasTrChoice 0 nat} {X Z : Type} `{IsSigmaAlgebra X} `{IsSigmaAlgebra Z}
    (P : (X -> HProp) -> R) (z : nat -> X -> Z) (mz : forall k, IsMeasurableMap (z k))
    (hi : IndependentSeq P z) (hl : IdenticalLaws P z) (loss : nat -> Z -> R)
    (hloss : forall i w, (0 ≤ loss i w) * (loss i w ≤ 1)) (m : nat) (hm : (0 < m)%nat).

  Local Notation riskl := (risk P z loss).
  Local Notation emp := (emp_risk z loss).
  Local Notation G := (measurable_generated (block_event z m)).
  Local Notation EC C h := (expectation P (fun x => rind C x * h x)).

  (** The term of [h_i] in the representativeness of the first [m] points. *)
  Local Notation rdev i x := (rep_term loss riskl m (fun k => z k x) i).

  (** [sup_i max (0, L_{S'}(h_i) - L_S(h_i))], the one-sided ghost gap. *)
  Local Notation gap x := (seq_gap loss (fun a => Rmax 0 a) m (fun k => z k x)).

  Lemma measurable_max0 `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsMeasurableMap (fun a : R => Rmax 0 a).
  Proof. exact (measurable_real_max (X := R) (fun _ => 0) idmap). Qed.

  Lemma max0_unit `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : R) (h : Rabs a ≤ 1) : (0 ≤ Rmax 0 a) * (Rmax 0 a ≤ 1).
  Proof.
    split; [exact (Rmax_l _ _) |].
    exact (Rmax_lub _ _ _ (Rlt_le_incl _ _ Rlt_0_1) (Rle_trans _ _ _ (Rle_abs a) h)).
  Qed.

  #[local] Instance measurable_gap `{lem : ExcludedMiddle} `{ua : Univalence}
      (mloss : forall i, IsMeasurableMap (loss i)) : IsMeasurableMap (fun x => gap x).
  Proof.
    pose proof (measurable_into_seq (fun x k => z k x) mz).
    pose proof (measurable_seq_gap loss mloss (fun a => Rmax 0 a) measurable_max0 m).
    exact (measurable_compose (fun x k => z k x) (seq_gap loss (fun a => Rmax 0 a) m)).
  Qed.

  Lemma gap_unit `{lem : ExcludedMiddle} `{ua : Univalence} (x : X) : (0 ≤ gap x) * (gap x ≤ 1).
  Proof. exact (seq_gap_unit loss hloss (fun a => Rmax 0 a) max0_unit m hm _). Qed.

  (** Each one-sided gap is at most the supremum. *)
  Lemma gap_term_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (i : nat) (x : X) : Rmax 0 (ghost_risk z loss i m x - emp i m x) ≤ gap x.
  Proof.
    pose proof (fun i => max0_unit _ (snd (ghost_term_unit z loss hloss m hm i x))) as b.
    exact (to_real_sup_ub (fun i => Rmax 0 (ghost_risk z loss i m x - emp i m x)) 1
             (fun i => fst (b i)) (fun i => snd (b i)) i).
  Qed.

  Lemma rdev_unit `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (mloss : forall i, IsMeasurableMap (loss i))
      (i : nat) (x : X) : (0 ≤ rdev i x) * (rdev i x ≤ 1).
  Proof. exact (rep_term_unit loss hloss riskl (risk_unit P z mz loss mloss hloss) m _ i). Qed.

  #[local] Instance measurable_rdev `{lem : ExcludedMiddle} `{ua : Univalence}
      (mloss : forall i, IsMeasurableMap (loss i)) (i : nat) : IsMeasurableMap (fun x => rdev i x).
  Proof.
    pose proof (measurable_emp z mz loss mloss i m) as me.
    exact (measurable_real_max (fun _ => 0) (fun x => riskl i - emp i m x)
             (IsMeasurableMap1 := measurable_real_plus (fun _ => riskl i) (fun x => - emp i m x))).
  Qed.

  Lemma measurable_rdev_block `{lem : ExcludedMiddle} `{ua : Univalence}
      (mloss : forall i, IsMeasurableMap (loss i))
      (i : nat) : @IsMeasurableMap X R G _ (fun x => rdev i x).
  Proof.
    pose proof (issigmaalgebra_generated (block_event z m)) as sG.
    pose proof (measurable_emp_block z loss m mloss i) as me.
    exact (@measurable_real_max _ _ X G sG _ _ (measurable_real_const (H := G) 0)
             (@measurable_real_plus _ _ X G sG _ _ (measurable_real_const (H := G) _)
                (@measurable_real_opp _ _ X G sG _ me))).
  Qed.

  (** [E[1_C max (0, L_D(h_i) - L_S(h_i))] ≤ E[1_C sup_j max (0, L_{S'}(h_j) - L_S(h_j))]]. *)
  Lemma ec_rdev `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (mloss : forall i, IsMeasurableMap (loss i))
      (C : X -> HProp) (gC : G C) (i : nat) : EC C (fun x => rdev i x) ≤ EC C (fun x => gap x).
  Proof.
    pose proof (measurable_of_block z mz m C gC) as mC.
    set (h := fun x => emp i m x - riskl i).
    pose proof (measurable_dev_block P z loss mloss m i) as mhG.
    assert (mh : IsMeasurableMap h) by (unfold h; exact _).
    pose proof (fun x => unit_abs _ (rdev_unit mloss i x)) as br.
    pose proof (fun x => unit_abs _ (gap_unit x)) as bg.
    rewrite (ec_split P C mC h (fun x => rdev i x) br), (ec_split P C mC h (fun x => gap x) bg).
    pose proof (block_cut_le z m C gC h mhG) as g1. pose proof (block_cut_gt z m C gC h mhG) as g2.
    pose proof (measurable_of_block z mz m _ g1) as m1. pose proof (measurable_of_block z mz m _ g2) as m2.
    apply Rplus_le_compat.
    - assert (e1 : forall x, (C ⊓ preimage h (ray_le 0)) x -> rdev i x = - (1 : R) * (emp i m x - riskl i)).
      { intros x [_ l]. unfold rep_term, seq_risk.
        change (Rmax 0 (riskl i - emp i m x) = - (1 : R) * (emp i m x - riskl i)).
        unfold h in l. cbn in l. rewrite Rmax_right; [cring_paths | linarith]. }
      rewrite (ec_congr P _ _ _ e1), (ec_emp_ghost P z mz hi hl loss hloss m hm mloss _ g1 i).
      assert (bd : forall x, Rabs (- (1 : R) * (emp i m x - ghost_risk z loss i m x)) ≤ 1).
      { intros x. destruct (emp_unit z loss hloss m hm i x) as [a0 a1].
        destruct (ghost_risk_unit z loss hloss m hm i x) as [b0 b1]. apply Rabs_le; linarith. }
      refine (ec_le P _ m1 _ _ bd bg _). intros x _.
      pose proof (gap_term_le i x). pose proof (Rmax_r 0 (ghost_risk z loss i m x - emp i m x)). linarith.
    - assert (e2 : forall x, (C ⊓ level_gt h 0) x -> rdev i x = 0).
      { intros x [_ l]. unfold rep_term, seq_risk.
        change (Rmax 0 (riskl i - emp i m x) = 0).
        unfold level_gt, h in l. cbn in l. apply Rmax_left. linarith. }
      rewrite (ec_congr P _ _ _ e2).
      assert (b0 : forall x : X, Rabs ((fun _ => 0) x) ≤ 1).
      { intros x. cbn. rewrite Rabs_R0. exact (Rlt_le_incl _ _ Rlt_0_1). }
      refine (ec_le P _ m2 (fun _ => 0) _ b0 bg _). intros x _. exact (fst (gap_unit x)).
  Qed.

  (** The one-sided form of (6.4)-(6.5), the first step of Lemma 26.2:
      [E Rep ≤ E sup_i max (0, L_{S'}(h_i) - L_S(h_i))]. *)
  Theorem rep_symmetrisation `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (mloss : forall i, IsMeasurableMap (loss i))
    : expectation P (fun x => rep_of loss riskl m (fun k => z k x)) ≤ expectation P (fun x => gap x).
  Proof.
    exact (expectation_sup_block P z mz m (fun i x => rdev i x) (rdev_unit mloss) (measurable_rdev_block mloss)
             (measurable_rdev mloss) (fun x => gap x) gap_unit (fun i C gC => (ec_rdev mloss) C gC i)).
  Qed.

  (** With random signs: [E Rep ≤ E E_σ sup_i max (0, Σ_k σ_k (ℓ_i(z k) - ℓ_i(z (m + k)))) / m]. *)
  Theorem rep_signed `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (mloss : forall i, IsMeasurableMap (loss i))
    : expectation P (fun x => rep_of loss riskl m (fun k => z k x))
      ≤ expectation P (fun x => expect (sign_space m) (fun t => signed_dev z loss (fun a => Rmax 0 a) m t x)).
  Proof.
    rewrite <- (ghost_signed P z mz hi hl loss mloss hloss (fun a => Rmax 0 a) measurable_max0 max0_unit m hm).
    exact (rep_symmetrisation mloss).
  Qed.

End Symmetrise.
