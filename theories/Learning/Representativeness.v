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
    most [1/m] ([seq_emp_close]), so the representativeness moves by at
    most [1/m] ([rep_bounded_difference]); it reads only the first [m]
    points ([rep_of_agree]). For an independent sample, McDiarmid's
    inequality over the sample space ([McDiarmidSharp.mcdiarmid]) then
    gives [P (Rep - E Rep ≥ t) ≤ e^{-2 m t²}] ([rep_concentration]).
    The first steps of Lemma 26.2 follow: on each set of the first
    block's σ-algebra, [max (0, L_D(h_i) - L_S(h_i))] is below the
    one-sided ghost gap [sup_j max (0, L_{S'}(h_j) - L_S(h_j))]
    ([ec_rdev]), so Symmetrisation's [expectation_sup_block] gives
    [E Rep ≤ E sup_i max (0, L_{S'}(h_i) - L_S(h_i))]
    ([rep_symmetrisation]), and GhostSigns' sign average turns the right
    side into [E E_σ sup_i max (0, Σ_k σ_k (ℓ_i(z k) - ℓ_i(z (m + k))) / m)]
    ([rep_signed]). The bound [E Rep ≤ 2 E R(ℓ ∘ H ∘ S)] and Theorem
    26.5 are Rademacher complexity (a2b).

    Original; Shalev-Shwartz and Ben-David, *Understanding Machine
    Learning* (2014), authors' online copy, section 26.1: the definition
    of [Rep_D(F, S)] (p. 376) and the proof of Theorem 26.5 (p. 378),
    which applies Lemma 26.4 (McDiarmid) with constant [2c/m] to the
    representativeness, and the proof of Lemma 26.2 (pp. 376-377), as
    docs/hints/20-learning.md records them.

    Contents:
    1. Sums that differ at one place
    2. The representativeness of a sequence
    3. Bounded differences
    4. Measurability
    5. Concentration
    6. Symmetrisation

    Layer: Learning.
    Dependencies: FiniteAgnostic, SignAverage, Symmetrisation, GhostSigns;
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
From Quince.Learning Require Import FiniteAgnostic SignAverage Symmetrisation GhostSigns.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_ennreal.
#[local] Existing Instance measurable_seq.

(** * 1. Sums that differ at one place *)

(** Sums of [f] and [g], equal off [k] and with [f k ≤ g k + 1]. *)
Lemma sum_range_one_place (f g : nat -> R) (k : nat) (hfg : forall j, j <> k -> f j = g j)
  (hk : f k ≤ g k + 1) (n : nat)
  : (sum_range f n ≤ sum_range g n + 1) * ((n <= k)%nat -> sum_range f n = sum_range g n).
Proof.
  induction n as [| n [IH1 IH2]].
  - split; [change ((0 : R) ≤ 0 + 1); linarith | intros _; reflexivity].
  - change (sum_range f (S n)) with (sum_range f n + f n).
    change (sum_range g (S n)) with (sum_range g n + g n).
    destruct (dec (n = k)) as [e | ne].
    + destruct e. split; [| intros l; destruct (lt_irrefl n l)].
      rewrite (IH2 (leq_refl n)). linarith.
    + rewrite (hfg n ne). split; [linarith |].
      intros l. rewrite (IH2 (leq_succ_l l)). reflexivity.
Qed.

(** * 2. The representativeness of a sequence *)

Section Sequences.

  Context `{Univalence} `{ExcludedMiddle} {Z : Type} `{IsSigmaAlgebra Z}
    (loss : nat -> Z -> R) (mloss : forall i, IsMeasurableMap (loss i))
    (hloss : forall i w, (0 ≤ loss i w) * (loss i w ≤ 1))
    (r : nat -> R) (hr : forall i, (0 ≤ r i) * (r i ≤ 1)).

  #[local] Instance issigmaalgebra_seq_rep : @IsSigmaAlgebra (nat -> Z) measurable_seq
    := issigmaalgebra_generated _.

  (** The empirical risk of [h_i] on the places [0, ..., m - 1] of [y]. *)
  Definition seq_emp (i m : nat) (y : nat -> Z) : R := sum_range (fun k => loss i (y k)) m / INR m.

  (** The term of [h_i], [max (0, r_i - L_y(h_i))]. *)
  Definition rep_term (m : nat) (y : nat -> Z) (i : nat) : R := Rmax 0 (r i - seq_emp i m y).

  (** [Rep = sup_i (r_i - L_y(h_i))], with the zero hypothesis's [0]. *)
  Definition rep_of (m : nat) (y : nat -> Z) : R
    := to_real (sup_seq (fun i => of_real (rep_term m y i))).

  Example seq_emp_one (i : nat) (y : nat -> Z) : seq_emp i 1 y = (0 + loss i (y 0%nat)) / INR 1
    := idpath.

  Example rep_term_at (m : nat) (y : nat -> Z) (i : nat)
    : rep_term m y i = Rmax 0 (r i - sum_range (fun k => loss i (y k)) m / INR m)
    := idpath.

  Lemma seq_emp_nonneg (i m : nat) (y : nat -> Z) : 0 ≤ seq_emp i m y.
  Proof.
    unfold seq_emp. destruct m as [| m].
    - change ((0 : R) ≤ 0 / INR 0). assert (e : (0 : R) / INR 0 = 0) by ring_paths.
      rewrite e. exact (Rle_refl _).
    - exact (Rmult_le_pos _ _ (sum_range_nonneg _ (S m) (fun k _ => fst (hloss i (y k))))
               (Rlt_le_incl _ _ (Rinv_pos _ (INR_pos (S m) (leq_succ (leq_zero_l m)))))).
  Qed.

  Lemma rep_term_unit (m : nat) (y : nat -> Z) (i : nat)
    : (0 ≤ rep_term m y i) * (rep_term m y i ≤ 1).
  Proof.
    split; [exact (Rmax_l _ _) |]. unfold rep_term.
    pose proof (seq_emp_nonneg i m y). destruct (hr i). apply Rmax_lub; linarith.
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
    assert (e : forall i, seq_emp i m y = seq_emp i m y').
    { intros i. unfold seq_emp. apply (ap (fun s => s / INR m)).
      exact (sum_range_congr_lt _ _ m (fun j l => ap (loss i) (h j l))). }
    unfold rep_of, rep_term. apply (ap (fun u => to_real (sup_seq u))). apply path_forall. intros i.
    rewrite (e i). reflexivity.
  Qed.

  (** * 3. Bounded differences *)

  Section Close.

    Context (m : nat) (hm : (0 < m)%nat) (y y' : nat -> Z) (k : nat)
      (agree : forall j, j <> k -> y j = y' j).

    (** Changing the [k]-th point moves an empirical risk by at most [1/m]. *)
    Lemma seq_emp_close (i : nat) : seq_emp i m y' ≤ seq_emp i m y + / INR m.
    Proof.
      pose proof (INR_pos m hm) as pm.
      assert (hk : loss i (y' k) ≤ loss i (y k) + 1).
      { destruct (hloss i (y' k)), (hloss i (y k)). linarith. }
      pose proof (fst (sum_range_one_place (fun j => loss i (y' j)) (fun j => loss i (y j)) k
                         (fun j q => ap (loss i) (agree j q)^) hk m)) as s.
      unfold seq_emp.
      assert (e : (sum_range (fun j => loss i (y j)) m + 1) / INR m
                  = sum_range (fun j => loss i (y j)) m / INR m + / INR m).
      { field_paths. exact (Rlt_Req_neq' _ pm). }
      rewrite <- e. exact (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ pm)) s).
    Qed.

    Lemma rep_of_close : rep_of m y ≤ rep_of m y' + / INR m.
    Proof.
      pose proof (Rinv_pos _ (INR_pos m hm)) as pm.
      pose proof (fst (rep_of_unit m y')) as r0.
      assert (c0 : 0 ≤ rep_of m y' + / INR m) by linarith.
      refine (to_real_sup_le _ _ c0 _). intros i.
      pose proof (to_real_sup_ub _ 1 (fun i => fst (rep_term_unit m y' i))
                    (fun i => snd (rep_term_unit m y' i)) i) as u.
      change (to_real (sup_seq (fun i => of_real (rep_term m y' i)))) with (rep_of m y') in u.
      pose proof (seq_emp_close i) as c. unfold rep_term in *.
      pose proof (Rmax_l 0 (r i - seq_emp i m y')). pose proof (Rmax_r 0 (r i - seq_emp i m y')).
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

  (** * 4. Measurability *)

  Lemma measurable_loss_coord (i k : nat) : IsMeasurableMap (fun y : nat -> Z => loss i (y k)).
  Proof.
    exact (measurable_compose (fun y : nat -> Z => y k) (loss i)
             (IsMeasurableMap0 := measurable_coord k) (IsMeasurableMap1 := mloss i)).
  Qed.

  Global Instance measurable_rep_term (m i : nat) : IsMeasurableMap (fun y => rep_term m y i).
  Proof.
    unfold rep_term, seq_emp.
    pose proof (measurable_sum_range _ (fun k => measurable_loss_coord i k) m). exact _.
  Qed.

  Global Instance measurable_rep_of (m : nat) : IsMeasurableMap (rep_of m).
  Proof.
    unfold rep_of.
    pose proof (measurable_sup_seq (fun i y => of_real (rep_term m y i)) (fun i => _)). exact _.
  Qed.

End Sequences.

(** * 5. Concentration *)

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

(** * 6. Symmetrisation *)

Section Symmetrise.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X Z : Type} `{IsSigmaAlgebra X}
    `{IsSigmaAlgebra Z} (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (z : nat -> X -> Z) (mz : forall k, IsMeasurableMap (z k))
    (hi : IndependentSeq P z) (hl : IdenticalLaws P z)
    (loss : nat -> Z -> R) (mloss : forall i, IsMeasurableMap (loss i))
    (hloss : forall i w, (0 ≤ loss i w) * (loss i w ≤ 1))
    (m : nat) (hm : (0 < m)%nat).

  Local Notation riskl := (risk P z loss).
  Local Notation emp := (emp_risk z loss).
  Local Notation G := (measurable_generated (block_event z m)).
  Local Notation EC C h := (expectation P (fun x => rind C x * h x)).

  (** The term of [h_i] in the representativeness of the first [m] points. *)
  Local Notation rdev i x := (rep_term loss riskl m (fun k => z k x) i).

  (** [sup_i max (0, L_{S'}(h_i) - L_S(h_i))], the one-sided ghost gap. *)
  Local Notation gap x := (seq_gap loss (fun a => Rmax 0 a) m (fun k => z k x)).

  Lemma measurable_max0 : IsMeasurableMap (fun a : R => Rmax 0 a).
  Proof. exact (measurable_real_max (X := R) (fun _ => 0) idmap). Qed.

  Lemma max0_unit (a : R) (h : Rabs a ≤ 1) : (0 ≤ Rmax 0 a) * (Rmax 0 a ≤ 1).
  Proof.
    split; [exact (Rmax_l _ _) |].
    exact (Rmax_lub _ _ _ (Rlt_le_incl _ _ Rlt_0_1) (Rle_trans _ _ _ (Rle_abs a) h)).
  Qed.

  #[local] Instance measurable_gap : IsMeasurableMap (fun x => gap x).
  Proof.
    pose proof (measurable_into_seq (fun x k => z k x) mz).
    pose proof (measurable_seq_gap loss mloss (fun a => Rmax 0 a) measurable_max0 m).
    exact (measurable_compose (fun x k => z k x) (seq_gap loss (fun a => Rmax 0 a) m)).
  Qed.

  Lemma gap_unit (x : X) : (0 ≤ gap x) * (gap x ≤ 1).
  Proof. exact (seq_gap_unit loss hloss (fun a => Rmax 0 a) max0_unit m hm _). Qed.

  (** Each one-sided gap is at most the supremum. *)
  Lemma gap_term_le (i : nat) (x : X) : Rmax 0 (ghost_risk z loss i m x - emp i m x) ≤ gap x.
  Proof.
    pose proof (fun i => max0_unit _ (snd (ghost_term_unit z loss hloss m hm i x))) as b.
    exact (to_real_sup_ub (fun i => Rmax 0 (ghost_risk z loss i m x - emp i m x)) 1
             (fun i => fst (b i)) (fun i => snd (b i)) i).
  Qed.

  Lemma rdev_unit (i : nat) (x : X) : (0 ≤ rdev i x) * (rdev i x ≤ 1).
  Proof. exact (rep_term_unit loss hloss riskl (risk_unit P z mz loss mloss hloss) m _ i). Qed.

  #[local] Instance measurable_rdev (i : nat) : IsMeasurableMap (fun x => rdev i x).
  Proof.
    pose proof (measurable_emp z mz loss mloss i m) as me.
    exact (measurable_real_max (fun _ => 0) (fun x => riskl i - emp i m x)
             (IsMeasurableMap1 := measurable_real_plus (fun _ => riskl i) (fun x => - emp i m x))).
  Qed.

  Lemma measurable_rdev_block (i : nat) : @IsMeasurableMap X R G _ (fun x => rdev i x).
  Proof.
    pose proof (issigmaalgebra_generated (block_event z m)) as sG.
    pose proof (measurable_emp_block z loss mloss m i) as me.
    exact (@measurable_real_max _ _ X G sG _ _ (measurable_real_const (H1 := G) 0)
             (@measurable_real_plus _ _ X G sG _ _ (measurable_real_const (H1 := G) _)
                (@measurable_real_opp _ _ X G sG _ me))).
  Qed.

  (** [E[1_C max (0, L_D(h_i) - L_S(h_i))] ≤ E[1_C sup_j max (0, L_{S'}(h_j) - L_S(h_j))]]. *)
  Lemma ec_rdev (C : X -> HProp) (gC : G C) (i : nat) : EC C (fun x => rdev i x) ≤ EC C (fun x => gap x).
  Proof.
    pose proof (measurable_of_block z mz m C gC) as mC.
    set (h := fun x => emp i m x - riskl i).
    pose proof (measurable_dev_block P z loss mloss m i) as mhG.
    assert (mh : IsMeasurableMap h) by (unfold h; exact _).
    pose proof (fun x => unit_abs _ (rdev_unit i x)) as br.
    pose proof (fun x => unit_abs _ (gap_unit x)) as bg.
    rewrite (ec_split P C mC h (fun x => rdev i x) br), (ec_split P C mC h (fun x => gap x) bg).
    pose proof (block_cut_le z m C gC h mhG) as g1. pose proof (block_cut_gt z m C gC h mhG) as g2.
    pose proof (measurable_of_block z mz m _ g1) as m1. pose proof (measurable_of_block z mz m _ g2) as m2.
    apply Rplus_le_compat.
    - assert (e1 : forall x, (C ⊓ preimage h (ray_le 0)) x -> rdev i x = - (1 : R) * (emp i m x - riskl i)).
      { intros x [_ l]. unfold rep_term, seq_emp.
        change (Rmax 0 (riskl i - emp i m x) = - (1 : R) * (emp i m x - riskl i)).
        unfold h in l. cbn in l. rewrite Rmax_right; [ring_paths | linarith]. }
      rewrite (ec_congr P _ _ _ e1), (ec_emp_ghost P z mz hi hl loss mloss hloss m hm _ g1 i).
      assert (bd : forall x, Rabs (- (1 : R) * (emp i m x - ghost_risk z loss i m x)) ≤ 1).
      { intros x. destruct (emp_unit z loss hloss m hm i x) as [a0 a1].
        destruct (ghost_risk_unit z loss hloss m hm i x) as [b0 b1]. apply Rabs_le; linarith. }
      refine (ec_le P _ m1 _ _ bd bg _). intros x _.
      pose proof (gap_term_le i x). pose proof (Rmax_r 0 (ghost_risk z loss i m x - emp i m x)). linarith.
    - assert (e2 : forall x, (C ⊓ level_gt h 0) x -> rdev i x = 0).
      { intros x [_ l]. unfold rep_term, seq_emp.
        change (Rmax 0 (riskl i - emp i m x) = 0).
        unfold level_gt, h in l. cbn in l. apply Rmax_left. linarith. }
      rewrite (ec_congr P _ _ _ e2).
      assert (b0 : forall x : X, Rabs ((fun _ => 0) x) ≤ 1).
      { intros x. cbn. rewrite Rabs_R0. exact (Rlt_le_incl _ _ Rlt_0_1). }
      refine (ec_le P _ m2 (fun _ => 0) _ b0 bg _). intros x _. exact (fst (gap_unit x)).
  Qed.

  (** The one-sided form of (6.4)-(6.5), the first step of Lemma 26.2:
      [E Rep ≤ E sup_i max (0, L_{S'}(h_i) - L_S(h_i))]. *)
  Theorem rep_symmetrisation
    : expectation P (fun x => rep_of loss riskl m (fun k => z k x)) ≤ expectation P (fun x => gap x).
  Proof.
    exact (expectation_sup_block P z mz m (fun i x => rdev i x) rdev_unit measurable_rdev_block
             measurable_rdev (fun x => gap x) gap_unit (fun i C gC => ec_rdev C gC i)).
  Qed.

  (** With random signs: [E Rep ≤ E E_σ sup_i max (0, Σ_k σ_k (ℓ_i(z k) - ℓ_i(z (m + k)))) / m]. *)
  Theorem rep_signed
    : expectation P (fun x => rep_of loss riskl m (fun k => z k x))
      ≤ expectation P (fun x => expect (sign_space m) (fun t => signed_dev z loss (fun a => Rmax 0 a) m t x)).
  Proof.
    rewrite <- (ghost_signed P z mz hi hl loss mloss hloss (fun a => Rmax 0 a) measurable_max0 max0_unit m hm).
    exact rep_symmetrisation.
  Qed.

End Symmetrise.
