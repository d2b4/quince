(** The ghost sample, the setting of the proofs of Theorem 6.11 and
    Lemma 26.2 of Shalev-Shwartz and Ben-David. For a countable class of
    hypotheses with losses [loss i] in [[0, 1]] on the sample space [Z]
    (the 0-1 loss [loss01 err] of binary hypotheses with error sets
    [err i] is one), the sample [z 0, ..., z (m - 1)] has a ghost sample
    [z m, ..., z (2m - 1)]. This file defines the ghost risk
    [L_{S'}(h_i)] ([ghost_risk]), the expected largest gap between
    empirical and true risk [sup_i |L_S(h_i) - L_D(h_i)|] ([unif_dev])
    and the largest gap between the two empirical risks
    [sup_i |L_{S'}(h_i) - L_S(h_i)|] ([ghost_dev]), with their bounds
    and measurability. SymmetrisationBlock and SymmetrisationGhost prove
    [E sup_i |L_S(h_i) - L_D(h_i)| ≤ E sup_i |L_{S'}(h_i) - L_S(h_i)|].

    The class is indexed by [nat]: the supremum of an uncountable family
    of measurable functions need not be measurable (Tassarotti et al.,
    section 3). Suprema are taken in [[0, ∞]] ([sup_seq]) and read back
    with [to_real]; every term is in [[0, 1]], so they are finite.

    Original; Shalev-Shwartz and Ben-David, *Understanding Machine
    Learning* (2014), authors' online copy, proof of Theorem 6.11,
    p. 76 (the first inequality of (6.5)), for the statement.

    Contents:
    1. Real bounds
    2. The 0-1 loss
    3. The ghost risk and the two deviations
    4. Bounds
    5. Measurability

    Layer: Learning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations RangeSum Projective CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import SquareSums.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel Measure
  MeasurableReal Integrable IndicatorReal ExtendedReal ExtendedSeries IntegralScaling
  IntegrableFinite ExtendedSup MeasurableExtended.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence
  IndependentSample.
From Quince.Learning Require Import FiniteAgnostic.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance measurable_ennreal.

(** * 1. Real bounds *)

(** A real supremum of terms in [[0, c]] bounds each term, and is at most [c]. *)
Lemma to_real_sup_ub `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} (u : nat -> R) (c : R) (hu : forall i, 0 ≤ u i)
  (hc : forall i, u i ≤ c) (i : nat)
  : u i ≤ to_real (sup_seq (fun i => of_real (u i))).
Proof.
  assert (fin : sup_seq (fun i => of_real (u i)) <> infty).
  { exact (finite_le _ _ (sup_seq_le _ (of_real c) (fun n => of_real_le _ _ (hc n))) (of_real_ne_infty c)). }
  refine (transport (fun t => t ≤ _) (to_real_of_real (u i) (hu i)) _).
  exact (to_real_mono _ _ (le_sup_seq (fun i => of_real (u i)) i) fin).
Qed.

Lemma to_real_sup_le `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} (u : nat -> R) (c : R) (hc0 : 0 ≤ c)
  (hc : forall i, u i ≤ c)
  : to_real (sup_seq (fun i => of_real (u i))) ≤ c.
Proof.
  refine (transport (fun t => _ ≤ t) (to_real_of_real c hc0) _).
  exact (to_real_mono _ _ (sup_seq_le _ (of_real c) (fun n => of_real_le _ _ (hc n))) (of_real_ne_infty c)).
Qed.

Lemma mult_unit_le `{lem : ExcludedMiddle} `{ua : Univalence}
    (a b : R) (ha : Rabs a ≤ 1) (hb : Rabs b ≤ 1) : Rabs (a * b) ≤ 1.
Proof.
  rewrite Rabs_mult. refine (Rle_trans _ (1 * Rabs b) _ (Rmult_le_compat_r _ _ _ (Rabs_pos b) ha) _).
  rewrite Rmult_1_l. exact hb.
Qed.

Lemma unit_abs `{lem : ExcludedMiddle} `{ua : Univalence}
    (a : R) (h : (0 ≤ a) * (a ≤ 1)) : Rabs a ≤ 1.
Proof. destruct h as [h0 h1]. apply Rabs_le; linarith. Qed.

(** An average of [m > 0] terms in [[0, 1]] is in [[0, 1]]. *)
Lemma average_unit `{lem : ExcludedMiddle} `{ua : Univalence}
    (h : nat -> R) (hh : forall k, (0 ≤ h k) * (h k ≤ 1)) (m : nat) (hm : (0 < m)%nat)
  : (0 ≤ sum_range h m / INR m) * (sum_range h m / INR m ≤ 1).
Proof.
  pose proof (INR_pos m hm) as pm.
  assert (ip : 0 < / INR m) by exact (Rinv_pos _ pm).
  assert (s0 : 0 ≤ sum_range h m) by exact (sum_range_nonneg h m (fun k _ => fst (hh k))).
  assert (s1 : sum_range h m ≤ INR m * 1) by exact (sum_range_le_const h 1 (fun k => snd (hh k)) m).
  split.
  - exact (Rmult_le_pos _ _ s0 (Rlt_le_incl _ _ ip)).
  - refine (Rle_trans _ (INR m * 1 * / INR m) _ (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ ip) s1) _).
    assert (e : INR m * 1 * / INR m = 1) by (cfield_paths; apply Rlt_neq; exact pm).
    rewrite e. exact (Rle_refl _).
Qed.

(** * 2. The 0-1 loss *)

(** The 0-1 loss of [h_i] on [w]: one on its error set. *)
Definition loss01 `{lem : ExcludedMiddle} {Z : Type} (err : nat -> Z -> HProp) (i : nat) (w : Z) : R
  := rind (err i) w.

Example loss01_at `{lem : ExcludedMiddle} {Z : Type} (err : nat -> Z -> HProp) (i : nat) (w : Z)
  : loss01 err i w = rind (err i) w
  := idpath.

Lemma loss01_unit `{lem : ExcludedMiddle} `{ua : Univalence}
    {Z : Type} (err : nat -> Z -> HProp) (i : nat) (w : Z)
  : (0 ≤ loss01 err i w) * (loss01 err i w ≤ 1).
Proof. exact (rind_nonneg _ _, rind_le_one _ _). Qed.

Lemma measurable_loss01 `{lem : ExcludedMiddle} `{ua : Univalence}
    {Z : Type} `{IsSigmaAlgebra Z} (err : nat -> Z -> HProp)
  (merr : forall i, is_measurable (err i)) (i : nat) : IsMeasurableMap (loss01 err i).
Proof. exact (measurable_rind (err i) (merr i)). Qed.

Section Symmetrisation.

  Context `{HasTrChoice 0 nat} {X Z : Type} `{IsSigmaAlgebra X} `{IsSigmaAlgebra Z}
    (P : (X -> HProp) -> R) (z : nat -> X -> Z) (mz : forall k, IsMeasurableMap (z k))
    (hi : IndependentSeq P z) (hl : IdenticalLaws P z) (loss : nat -> Z -> R)
    (hloss : forall i w, (0 ≤ loss i w) * (loss i w ≤ 1)).

  Local Notation mu := (pmeasure P).

  (** Stated once, so that instance search does not take a sub-σ-algebra for the σ-algebra of [X]. *)
  #[local] Instance ismeasure_mu `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      : IsMeasure mu := ismeasure_pmeasure (X := X) P.

  (** * 3. The ghost risk and the two deviations *)

  Local Notation riskl := (risk P z loss).
  Local Notation emp := (emp_risk z loss).

  (** The empirical risk [L_{S'}(h_i)] on the ghost points [m, ..., 2m - 1]. *)
  Definition ghost_risk `{lem : ExcludedMiddle} `{ua : Univalence} (i m : nat) (x : X) : R
    := sum_range (fun k => loss i (z (m + k)%nat x)) m / INR m.

  (** [sup_i |L_S(h_i) - L_D(h_i)|]. *)
  Definition unif_dev `{lem : ExcludedMiddle} `{ua : Univalence} (m : nat) (x : X) : R
    := to_real (sup_seq (fun i => of_real (Rabs (emp i m x - riskl i)))).

  (** [sup_i |L_{S'}(h_i) - L_S(h_i)|]. *)
  Definition ghost_dev `{lem : ExcludedMiddle} `{ua : Univalence} (m : nat) (x : X) : R
    := to_real (sup_seq (fun i => of_real (Rabs (ghost_risk i m x - emp i m x)))).

  Example unif_dev_at `{lem : ExcludedMiddle} `{ua : Univalence} (m : nat) (x : X)
    : unif_dev m x = to_real (sup_seq (fun i => of_real (Rabs (emp i m x - riskl i))))
    := idpath.

  Example ghost_dev_at `{lem : ExcludedMiddle} `{ua : Univalence} (m : nat) (x : X)
    : ghost_dev m x = to_real (sup_seq (fun i => of_real (Rabs (ghost_risk i m x - emp i m x))))
    := idpath.

  Example ghost_risk_one `{lem : ExcludedMiddle} `{ua : Univalence} (i : nat) (x : X)
    : ghost_risk i 1 x = (0 + loss i (z 1%nat x)) / INR 1
    := idpath.

  (** * 4. Bounds *)

  Section Size.

    Context (m : nat) (hm : (0 < m)%nat).

    Lemma emp_unit `{lem : ExcludedMiddle} `{ua : Univalence}
        (i : nat) (x : X) : (0 ≤ emp i m x) * (emp i m x ≤ 1).
    Proof. exact (average_unit (fun k => loss i (z k x)) (fun k => hloss i _) m hm). Qed.

    Lemma ghost_risk_unit `{lem : ExcludedMiddle} `{ua : Univalence}
        (i : nat) (x : X) : (0 ≤ ghost_risk i m x) * (ghost_risk i m x ≤ 1).
    Proof. exact (average_unit (fun k => loss i (z (m + k)%nat x)) (fun k => hloss i _) m hm). Qed.

    Lemma ghost_term_unit `{lem : ExcludedMiddle} `{ua : Univalence} (i : nat) (x : X)
      : (0 ≤ Rabs (ghost_risk i m x - emp i m x)) * (Rabs (ghost_risk i m x - emp i m x) ≤ 1).
    Proof.
      destruct (ghost_risk_unit i x) as [a0 a1]. destruct (emp_unit i x) as [b0 b1].
      split; [exact (Rabs_pos _) | apply Rabs_le; linarith].
    Qed.

    Lemma ghost_dev_unit `{lem : ExcludedMiddle} `{ua : Univalence}
        (x : X) : (0 ≤ ghost_dev m x) * (ghost_dev m x ≤ 1).
    Proof.
      split; [exact (to_real_nonneg _) |].
      exact (to_real_sup_le _ 1 (Rlt_le_incl _ _ Rlt_0_1) (fun i => snd (ghost_term_unit i x))).
    Qed.

    (** Each gap is at most the supremum. *)
    Lemma ghost_term_le `{lem : ExcludedMiddle} `{ua : Univalence}
        (i : nat) (x : X) : Rabs (ghost_risk i m x - emp i m x) ≤ ghost_dev m x.
    Proof.
      exact (to_real_sup_ub (fun i => Rabs (ghost_risk i m x - emp i m x)) 1
               (fun i => fst (ghost_term_unit i x)) (fun i => snd (ghost_term_unit i x)) i).
    Qed.

  End Size.

  #[local] Instance measurable_loss_point `{lem : ExcludedMiddle} `{ua : Univalence}
      (mloss : forall i, IsMeasurableMap (loss i))
      (i k : nat) : IsMeasurableMap (fun x => loss i (z k x)).
  Proof. exact (measurable_compose (z k) (loss i) (IsMeasurableMap1 := mloss i)). Qed.

  (** The risk is the expected loss at any point. *)
  Lemma risk_at `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (mloss : forall i, IsMeasurableMap (loss i))
      (i k : nat) : expectation P (fun x => loss i (z k x)) = riskl i.
  Proof. exact (expectation_identical P z mz hl (loss i) (mloss i) k). Qed.

  Lemma risk_unit `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (mloss : forall i, IsMeasurableMap (loss i)) (i : nat) : (0 ≤ riskl i) * (riskl i ≤ 1).
  Proof.
    unfold risk.
    pose proof (integrable_bounded P _ 1 (fun x => unit_abs _ (hloss i (z 0%nat x)))) as ii.
    split.
    - exact (expectation_nonneg P _ (fun x => fst (hloss i (z 0%nat x)))).
    - refine (Rle_trans _ _ _ (expectation_mono P _ (fun _ => 1) (fun x => snd (hloss i (z 0%nat x)))) _).
      rewrite (expectation_const P). exact (Rle_refl _).
  Qed.

  (** * 5. Measurability *)

  Global Instance measurable_emp `{lem : ExcludedMiddle} `{ua : Univalence}
      (mloss : forall i, IsMeasurableMap (loss i)) (i m : nat) : IsMeasurableMap (emp i m).
  Proof.
    unfold emp_risk, emp_sum. pose proof (measurable_sum_range _ (fun k => (measurable_loss_point mloss) i k) m).
    exact _.
  Qed.

  Global Instance measurable_ghost_risk `{lem : ExcludedMiddle} `{ua : Univalence}
      (mloss : forall i, IsMeasurableMap (loss i)) (i m : nat) : IsMeasurableMap (ghost_risk i m).
  Proof.
    unfold ghost_risk. pose proof (measurable_sum_range _ (fun k => (measurable_loss_point mloss) i (m + k)) m).
    exact _.
  Qed.

  Global Instance measurable_unif_dev `{lem : ExcludedMiddle} `{ua : Univalence}
      (mloss : forall i, IsMeasurableMap (loss i)) (m : nat) : IsMeasurableMap (unif_dev m).
  Proof.
    unfold unif_dev.
    pose proof (measurable_sup_seq (fun i x => of_real (Rabs (emp i m x - riskl i))) (fun i => _)).
    exact _.
  Qed.

  Global Instance measurable_ghost_dev `{lem : ExcludedMiddle} `{ua : Univalence}
      (mloss : forall i, IsMeasurableMap (loss i)) (m : nat) : IsMeasurableMap (ghost_dev m).
  Proof.
    unfold ghost_dev.
    pose proof (measurable_sup_seq (fun i x => of_real (Rabs (ghost_risk i m x - emp i m x))) (fun i => _)).
    exact _.
  Qed.

End Symmetrisation.
