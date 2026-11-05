(** The ghost sample and symmetrisation, the first step of the proofs
    of Theorem 6.11 and Lemma 26.2 of Shalev-Shwartz and Ben-David. For
    a countable class of hypotheses with losses [loss i] in [[0, 1]] on
    the sample space [Z] (the 0-1 loss [loss01 err] of binary
    hypotheses with error sets [err i] is one), the sample
    [z 0, ..., z (m - 1)] has a ghost sample [z m, ..., z (2m - 1)]. The
    expected largest gap between empirical and true risk is at most the
    expected largest gap between the two empirical risks:
    [E sup_i |L_S(h_i) - L_D(h_i)| ≤ E sup_i |L_{S'}(h_i) - L_S(h_i)|]
    ([symmetrisation_ghost]).

    The book conditions on the first block. Here the conditioning is
    done by hand, on the sets [C] of the σ-algebra the first block
    generates: each ghost point is independent of [C] (SampleBlock), so
    [E[1_C ℓ_i(z j)] = P(C) L_D(h_i)] for [j ≥ m] ([ec_point]) and
    [E[1_C L_{S'}(h_i)] = P(C) L_D(h_i)] ([ec_ghost]); splitting [C] by
    the sign of [L_S(h_i) - L_D(h_i)] then gives
    [E[1_C |L_S(h_i) - L_D(h_i)|] ≤ E[1_C sup_j |L_{S'}(h_j) - L_S(h_j)|]]
    ([ec_adev]). For any family of functions of the first block bounded
    so on each of its sets, splitting again by which term is larger
    extends the bound to the maximum over [i ≤ n] ([ec_dmax]), and
    monotone convergence to the supremum over all [i]
    ([expectation_sup_block]); Representativeness applies it to the
    one-sided deviation [max (0, L_D(h_i) - L_S(h_i))].

    The class is indexed by [nat]: the supremum of an uncountable family
    of measurable functions need not be measurable (Tassarotti et al.,
    section 3). Suprema are taken in [[0, ∞]] ([sup_seq]) and read back
    with [to_real]; every term is in [[0, 1]], so they are finite.

    Original; Shalev-Shwartz and Ben-David, *Understanding Machine
    Learning* (2014), authors' online copy, proof of Theorem 6.11,
    pp. 76-77 (equations (6.4) and (6.5)), for the statement.

    Contents:
    1. Real bounds
    2. The 0-1 loss
    3. The ghost risk and the two deviations
    4. Bounds
    5. Measurability
    6. The first block
    7. Expectations on a set of the block
    8. The ghost risk on a set of the block
    9. One hypothesis
    10. A supremum of functions of the block

    Layer: Learning.
    Dependencies: FiniteAgnostic; Probability IndependentProduct, SampleBlock, VarianceSum,
    Independence, IndependentSample, LebesgueExpectation, ProbabilityMeasure; Measure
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
From Quince.Learning Require Import FiniteAgnostic.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance measurable_ennreal.

(** * 1. Real bounds *)

(** A real supremum of terms in [[0, c]] bounds each term, and is at most [c]. *)
Lemma to_real_sup_ub `{Funext} `{ExcludedMiddle} (u : nat -> R) (c : R) (hu : forall i, 0 ≤ u i)
  (hc : forall i, u i ≤ c) (i : nat)
  : u i ≤ to_real (sup_seq (fun i => of_real (u i))).
Proof.
  assert (fin : sup_seq (fun i => of_real (u i)) <> infty).
  { exact (finite_le _ _ (sup_seq_le _ (of_real c) (fun n => of_real_le _ _ (hc n))) (of_real_ne_infty c)). }
  refine (transport (fun t => t ≤ _) (to_real_of_real (u i) (hu i)) _).
  exact (to_real_mono _ _ (le_sup_seq (fun i => of_real (u i)) i) fin).
Qed.

Lemma to_real_sup_le `{Funext} `{ExcludedMiddle} (u : nat -> R) (c : R) (hc0 : 0 ≤ c)
  (hc : forall i, u i ≤ c)
  : to_real (sup_seq (fun i => of_real (u i))) ≤ c.
Proof.
  refine (transport (fun t => _ ≤ t) (to_real_of_real c hc0) _).
  exact (to_real_mono _ _ (sup_seq_le _ (of_real c) (fun n => of_real_le _ _ (hc n))) (of_real_ne_infty c)).
Qed.

Lemma mult_unit_le (a b : R) (ha : Rabs a ≤ 1) (hb : Rabs b ≤ 1) : Rabs (a * b) ≤ 1.
Proof.
  rewrite Rabs_mult. refine (Rle_trans _ (1 * Rabs b) _ (Rmult_le_compat_r _ _ _ (Rabs_pos b) ha) _).
  rewrite Rmult_1_l. exact hb.
Qed.

Lemma unit_abs (a : R) (h : (0 ≤ a) * (a ≤ 1)) : Rabs a ≤ 1.
Proof. destruct h as [h0 h1]. apply Rabs_le; linarith. Qed.

(** An average of [m > 0] terms in [[0, 1]] is in [[0, 1]]. *)
Lemma average_unit (h : nat -> R) (hh : forall k, (0 ≤ h k) * (h k ≤ 1)) (m : nat) (hm : (0 < m)%nat)
  : (0 ≤ sum_range h m / INR m) * (sum_range h m / INR m ≤ 1).
Proof.
  pose proof (INR_pos m hm) as pm.
  assert (ip : 0 < / INR m) by exact (Rinv_pos _ pm).
  assert (s0 : 0 ≤ sum_range h m) by exact (sum_range_nonneg h m (fun k _ => fst (hh k))).
  assert (s1 : sum_range h m ≤ INR m * 1) by exact (sum_range_le_const h 1 (fun k => snd (hh k)) m).
  split.
  - exact (Rmult_le_pos _ _ s0 (Rlt_le_incl _ _ ip)).
  - refine (Rle_trans _ (INR m * 1 * / INR m) _ (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ ip) s1) _).
    assert (e : INR m * 1 * / INR m = 1) by (field_paths; apply Rlt_Req_neq'; exact pm).
    rewrite e. exact (Rle_refl _).
Qed.

(** * 2. The 0-1 loss *)

(** The 0-1 loss of [h_i] on [w]: one on its error set. *)
Definition loss01 `{ExcludedMiddle} {Z : Type} (err : nat -> Z -> HProp) (i : nat) (w : Z) : R
  := rind (err i) w.

Example loss01_at `{ExcludedMiddle} {Z : Type} (err : nat -> Z -> HProp) (i : nat) (w : Z)
  : loss01 err i w = rind (err i) w
  := idpath.

Lemma loss01_unit `{ExcludedMiddle} {Z : Type} (err : nat -> Z -> HProp) (i : nat) (w : Z)
  : (0 ≤ loss01 err i w) * (loss01 err i w ≤ 1).
Proof. exact (rind_nonneg _ _, rind_le_one _ _). Qed.

Lemma measurable_loss01 `{Univalence} `{ExcludedMiddle} {Z : Type} `{IsSigmaAlgebra Z} (err : nat -> Z -> HProp)
  (merr : forall i, is_measurable (err i)) (i : nat) : IsMeasurableMap (loss01 err i).
Proof. exact (measurable_rind (err i) (merr i)). Qed.

Section Symmetrisation.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X Z : Type} `{IsSigmaAlgebra X}
    `{IsSigmaAlgebra Z} (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (z : nat -> X -> Z) (mz : forall k, IsMeasurableMap (z k))
    (hi : IndependentSeq P z) (hl : IdenticalLaws P z)
    (loss : nat -> Z -> R) (mloss : forall i, IsMeasurableMap (loss i))
    (hloss : forall i w, (0 ≤ loss i w) * (loss i w ≤ 1)).

  Local Notation mu := (pmeasure P).

  (** Stated once, so that instance search does not take a sub-σ-algebra for the σ-algebra of [X]. *)
  #[local] Instance ismeasure_mu : IsMeasure mu := @ismeasure_pmeasure X _ _ P _.

  (** * 3. The ghost risk and the two deviations *)

  Local Notation riskl := (risk P z loss).
  Local Notation emp := (emp_risk z loss).

  (** The empirical risk [L_{S'}(h_i)] on the ghost points [m, ..., 2m - 1]. *)
  Definition ghost_risk (i m : nat) (x : X) : R
    := sum_range (fun k => loss i (z (m + k)%nat x)) m / INR m.

  (** [sup_i |L_S(h_i) - L_D(h_i)|]. *)
  Definition unif_dev (m : nat) (x : X) : R
    := to_real (sup_seq (fun i => of_real (Rabs (emp i m x - riskl i)))).

  (** [sup_i |L_{S'}(h_i) - L_S(h_i)|]. *)
  Definition ghost_dev (m : nat) (x : X) : R
    := to_real (sup_seq (fun i => of_real (Rabs (ghost_risk i m x - emp i m x)))).

  Example unif_dev_at (m : nat) (x : X)
    : unif_dev m x = to_real (sup_seq (fun i => of_real (Rabs (emp i m x - riskl i))))
    := idpath.

  Example ghost_dev_at (m : nat) (x : X)
    : ghost_dev m x = to_real (sup_seq (fun i => of_real (Rabs (ghost_risk i m x - emp i m x))))
    := idpath.

  Example ghost_risk_one (i : nat) (x : X)
    : ghost_risk i 1 x = (0 + loss i (z 1%nat x)) / INR 1
    := idpath.

  (** * 4. Bounds *)

  Section Size.

    Context (m : nat) (hm : (0 < m)%nat).

    Lemma emp_unit (i : nat) (x : X) : (0 ≤ emp i m x) * (emp i m x ≤ 1).
    Proof. exact (average_unit (fun k => loss i (z k x)) (fun k => hloss i _) m hm). Qed.

    Lemma ghost_risk_unit (i : nat) (x : X) : (0 ≤ ghost_risk i m x) * (ghost_risk i m x ≤ 1).
    Proof. exact (average_unit (fun k => loss i (z (m + k)%nat x)) (fun k => hloss i _) m hm). Qed.

    Lemma ghost_term_unit (i : nat) (x : X)
      : (0 ≤ Rabs (ghost_risk i m x - emp i m x)) * (Rabs (ghost_risk i m x - emp i m x) ≤ 1).
    Proof.
      destruct (ghost_risk_unit i x) as [a0 a1]. destruct (emp_unit i x) as [b0 b1].
      split; [exact (Rabs_pos _) | apply Rabs_le; linarith].
    Qed.

    Lemma ghost_dev_unit (x : X) : (0 ≤ ghost_dev m x) * (ghost_dev m x ≤ 1).
    Proof.
      split; [exact (to_real_nonneg _) |].
      exact (to_real_sup_le _ 1 (Rlt_le_incl _ _ Rlt_0_1) (fun i => snd (ghost_term_unit i x))).
    Qed.

    (** Each gap is at most the supremum. *)
    Lemma ghost_term_le (i : nat) (x : X) : Rabs (ghost_risk i m x - emp i m x) ≤ ghost_dev m x.
    Proof.
      exact (to_real_sup_ub (fun i => Rabs (ghost_risk i m x - emp i m x)) 1
               (fun i => fst (ghost_term_unit i x)) (fun i => snd (ghost_term_unit i x)) i).
    Qed.

  End Size.

  #[local] Instance measurable_loss_point (i k : nat) : IsMeasurableMap (fun x => loss i (z k x)).
  Proof. exact (measurable_compose (z k) (loss i) (IsMeasurableMap1 := mloss i)). Qed.

  (** The risk is the expected loss at any point. *)
  Lemma risk_at (i k : nat) : expectation P (fun x => loss i (z k x)) = riskl i.
  Proof. exact (expectation_identical P z mz hl (loss i) (mloss i) k). Qed.

  Lemma risk_unit (i : nat) : (0 ≤ riskl i) * (riskl i ≤ 1).
  Proof.
    unfold risk.
    pose proof (integrable_bounded P _ 1 (fun x => unit_abs _ (hloss i (z 0%nat x)))) as ii.
    split.
    - exact (expectation_nonneg P _ (fun x => fst (hloss i (z 0%nat x)))).
    - refine (Rle_trans _ _ _ (expectation_mono P _ (fun _ => 1) (fun x => snd (hloss i (z 0%nat x)))) _).
      rewrite (expectation_const P). exact (Rle_refl _).
  Qed.

  (** * 5. Measurability *)

  Global Instance measurable_emp (i m : nat) : IsMeasurableMap (emp i m).
  Proof.
    unfold emp_risk, emp_sum. pose proof (measurable_sum_range _ (fun k => measurable_loss_point i k) m).
    exact _.
  Qed.

  Global Instance measurable_ghost_risk (i m : nat) : IsMeasurableMap (ghost_risk i m).
  Proof.
    unfold ghost_risk. pose proof (measurable_sum_range _ (fun k => measurable_loss_point i (m + k)) m).
    exact _.
  Qed.

  Global Instance measurable_unif_dev (m : nat) : IsMeasurableMap (unif_dev m).
  Proof.
    unfold unif_dev.
    pose proof (measurable_sup_seq (fun i x => of_real (Rabs (emp i m x - riskl i))) (fun i => _)).
    exact _.
  Qed.

  Global Instance measurable_ghost_dev (m : nat) : IsMeasurableMap (ghost_dev m).
  Proof.
    unfold ghost_dev.
    pose proof (measurable_sup_seq (fun i x => of_real (Rabs (ghost_risk i m x - emp i m x))) (fun i => _)).
    exact _.
  Qed.

End Symmetrisation.

(** * 6. The first block *)

(** The first block's σ-algebra is generated and contained in that of
    [X], so it sits a universe above it, while Measure/CondExpL2 takes
    the sub-σ-algebra at the universe of [X]'s. So the proof below works
    with the sets of the block and their independence from the ghost
    points, not with a conditional expectation; and a section of its own
    keeps out the universes the proofs of the section above fixed. *)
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

  Lemma measurable_of_block (C : X -> HProp) (g : G C) : is_measurable C.
  Proof. exact (generated_least _ (measurable_block_event z mz m) C g). Qed.

  (** The empirical risk is known given the first block. *)
  Lemma measurable_emp_block (i : nat)
    : @IsMeasurableMap X R (measurable_generated (block_event z m)) _ (emp i m).
  Proof.
    pose proof (issigmaalgebra_generated (block_event z m)) as sG.
    assert (ml : forall k, (k < m)%nat
              -> @IsMeasurableMap X R (measurable_generated (block_event z m)) _ (fun x => loss i (z k x))).
    { intros k lk U mU. exact (measurable_block_term z m k lk _ (mloss i U mU)). }
    assert (ms : forall n, (n <= m)%nat -> @IsMeasurableMap X R (measurable_generated (block_event z m)) _
                                          (fun x => sum_range (fun k => loss i (z k x)) n)).
    { intros n. induction n as [| n IH]; intros le.
      - exact (measurable_real_const (H1 := measurable_generated (block_event z m)) 0).
      - exact (@measurable_real_plus _ _ X (measurable_generated (block_event z m)) sG _ _
                 (IH (leq_succ_l le)) (ml n le)). }
    unfold emp_risk, emp_sum.
    exact (@measurable_real_mult _ _ X (measurable_generated (block_event z m)) sG _ (fun _ => / INR m)
             (ms m (leq_refl m)) (measurable_real_const (H1 := measurable_generated (block_event z m)) _)).
  Qed.

  (** * 7. Expectations on a set of the block *)

  Lemma integrable_cut (C : X -> HProp) (mC : is_measurable C) (F : X -> R) `{!IsMeasurableMap F}
    (hF : forall x, Rabs (F x) ≤ 1) : IsIntegrable mu (fun x => rind C x * F x).
  Proof.
    pose proof (measurable_rind C mC).
    exact (integrable_bounded P _ 1 (fun x => mult_unit_le _ _ (rind_abs C x) (hF x))).
  Qed.

  (** Only the values on [C] count. *)
  Lemma ec_congr (C : X -> HProp) (F F' : X -> R) (e : forall x, C x -> F x = F' x) : EC C F = EC C F'.
  Proof.
    apply ap, path_forall. intros x. destruct (LEM (C x) _) as [c | c].
    - rewrite (e x c). reflexivity.
    - rewrite (rind_out C x c). ring_paths.
  Qed.

  Lemma ec_le (C : X -> HProp) (mC : is_measurable C) (F F' : X -> R) `{!IsMeasurableMap F}
    `{!IsMeasurableMap F'} (hF : forall x, Rabs (F x) ≤ 1) (hF' : forall x, Rabs (F' x) ≤ 1)
    (h : forall x, C x -> F x ≤ F' x)
    : EC C F ≤ EC C F'.
  Proof.
    pose proof (integrable_cut C mC F hF). pose proof (integrable_cut C mC F' hF').
    refine (expectation_mono P _ _ _). intros x. destruct (LEM (C x) _) as [c | c].
    - rewrite (rind_in C x c), !Rmult_1_l. exact (h x c).
    - rewrite (rind_out C x c). assert (q : forall t : R, 0 * t = 0) by (intros t; ring_paths).
      rewrite !q. exact (Rle_refl _).
  Qed.

  (** Splitting [C] by the sign of [h]. *)
  Lemma rind_split (C : X -> HProp) (h : X -> R) (x : X)
    : rind C x = rind (C ⊓ preimage h (ray_le 0)) x + rind (C ⊓ level_gt h 0) x.
  Proof.
    rewrite <- !rind_meet.
    destruct (Rle_lt_dec (h x) 0) as [l | l].
    - rewrite (rind_in (preimage h (ray_le 0)) x l).
      rewrite (rind_out (level_gt h 0) x (fun q => Rlt_not_le _ _ q l)). ring_paths.
    - rewrite (rind_out (preimage h (ray_le 0)) x (fun q => Rlt_not_le _ _ l q)).
      rewrite (rind_in (level_gt h 0) x l). ring_paths.
  Qed.

  Lemma ec_split (C : X -> HProp) (mC : is_measurable C) (h : X -> R) `{!IsMeasurableMap h}
    (F : X -> R) `{!IsMeasurableMap F} (hF : forall x, Rabs (F x) ≤ 1)
    : EC C F = EC (C ⊓ preimage h (ray_le 0)) F + EC (C ⊓ level_gt h 0) F.
  Proof.
    pose proof (integrable_cut _ (measurable_meet _ _ mC (measurable_real_le h 0)) F hF).
    pose proof (integrable_cut _ (measurable_meet _ _ mC (measurable_real_gt h 0)) F hF).
    rewrite <- (expectation_plus P (fun x => rind (C ⊓ preimage h (ray_le 0)) x * F x)
                 (fun x => rind (C ⊓ level_gt h 0) x * F x)).
    apply ap, path_forall. intros x. rewrite (rind_split C h x). ring_paths.
  Qed.

  Lemma block_cut_le (C : X -> HProp) (gC : G C) (h : X -> R) (mh : @IsMeasurableMap X R G _ h)
    : G (C ⊓ preimage h (ray_le 0)).
  Proof.
    pose proof (issigmaalgebra_generated (block_event z m)) as sG.
    exact (measurable_meet _ _ gC (measurable_real_le (H1 := G) h 0)).
  Qed.

  Lemma block_cut_gt (C : X -> HProp) (gC : G C) (h : X -> R) (mh : @IsMeasurableMap X R G _ h)
    : G (C ⊓ level_gt h 0).
  Proof.
    pose proof (issigmaalgebra_generated (block_event z m)) as sG.
    exact (measurable_meet _ _ gC (measurable_real_gt (H1 := G) h 0)).
  Qed.

  (** * 8. The ghost risk on a set of the block *)

  Lemma ec_const (C : X -> HProp) (mC : is_measurable C) (c : R) : EC C (fun _ => c) = P C * c.
  Proof.
    pose proof (measurable_rind C mC).
    transitivity (expectation P (fun x => c * rind C x)).
    - apply ap, path_forall. intros x. apply Rmult_comm.
    - rewrite (expectation_scal P c (rind C)), (expectation_rind P C mC). apply Rmult_comm.
  Qed.

  (** A bounded function of a later point is independent of each set of the block. *)
  Lemma ec_point (C : X -> HProp) (gC : G C) (f : Z -> R) `{!IsMeasurableMap f}
    (hf : forall w, Rabs (f w) ≤ 1) (j : nat) (le : (m <= j)%nat)
    : EC C (fun x => f (z j x)) = P C * expectation P (fun x => f (z j x)).
  Proof.
    pose proof (measurable_of_block C gC) as mC. pose proof (measurable_rind C mC).
    (* Each preimage of [rind C] is [⊤], [C], its complement or [⊥]; read
       this way, rather than through [rind C] as a map measurable for the
       block, it keeps the events of [R] at the universe of [X]'s. *)
    assert (gA : forall A : R -> HProp, G (preimage (rind C) A)).
    { intros A. pose proof (issigmaalgebra_generated (block_event z m)) as sG.
      assert (v : forall x, A (rind C x) <-> (C x * A 1 + (~ C x) * A 0)).
      { intros x. destruct (LEM (C x) _) as [c | c].
        - rewrite (rind_in C x c). split; [intros a; exact (inl (c, a)) |].
          intros [[_ a] | [n _]]; [exact a | elim (n c)].
        - rewrite (rind_out C x c). split; [intros a; exact (inr (c, a)) |].
          intros [[c' _] | [_ a]]; [elim (c c') | exact a]. }
      destruct (LEM (A 1) _) as [a1 | a1]; destruct (LEM (A 0) _) as [a0 | a0].
      - refine (measurable_iff (H := G) ⊤ _ (@measurable_top X G sG) _). intros x. split.
        + intros _. apply (snd (v x)). destruct (LEM (C x) _) as [c | c]; [exact (inl (c, a1)) | exact (inr (c, a0))].
        + intros _. exact tt.
      - refine (measurable_iff (H := G) C _ gC _). intros x. split.
        + intros c. apply (snd (v x)). exact (inl (c, a1)).
        + intros a. destruct (fst (v x) a) as [[c _] | [_ a']]; [exact c | elim (a0 a')].
      - refine (@measurable_complement_of X G sG C _ gC _). intros x. split.
        + intros a c. destruct (fst (v x) a) as [[_ a'] | [n _]]; [exact (a1 a') | exact (n c)].
        + intros n. apply (snd (v x)). exact (inr (n, a0)).
      - refine (measurable_iff (H := G) ⊥ _ (@measurable_bot X G sG) _). intros x. split.
        + intros b. elim b.
        + intros a. destruct (fst (v x) a) as [[_ a'] | [_ a']]; [elim (a1 a') | elim (a0 a')]. }
    pose proof (measurable_compose (z j) f) as mf.
    pose proof (integrable_bounded P (rind C) 1 (rind_abs C)).
    pose proof (integrable_bounded P _ 1 (fun x => hf (z j x))).
    assert (ind : IndependentRV P (rind C) (fun x => f (z j x))).
    { intros A B _ mB.
      exact (block_independent P z mz hi m j le (preimage f B) (IsMeasurableMap0 B mB) _ (gA A)). }
    cbv beta.
    rewrite (snd (independent_product P (rind C) _ ind)), (expectation_rind P C mC). reflexivity.
  Qed.

  (** [E[1_C L_{S'}(h_i)] = P(C) L_D(h_i)]: the ghost points are independent of the block. *)
  Lemma ec_ghost (C : X -> HProp) (gC : G C) (i : nat) : EC C (ghost_risk i m) = P C * riskl i.
  Proof.
    pose proof (measurable_of_block C gC) as mC.
    pose proof (fun w => unit_abs _ (hloss i w)) as bl.
    transitivity (expectation P (fun x => sum_range (fun k => / INR m * (rind C x * loss i (z (m + k)%nat x))) m)).
    - apply ap, path_forall. intros x. unfold Symmetrisation.ghost_risk.
      rewrite <- (sum_range_mult_l (/ INR m) (fun k => rind C x * loss i (z (m + k)%nat x)) m).
      rewrite <- (sum_range_mult_l (rind C x) (fun k => loss i (z (m + k)%nat x)) m). ring_paths.
    - assert (ib : forall k, IsIntegrable mu (fun x => / INR m * (rind C x * loss i (z (m + k)%nat x)))).
      { intros k. pose proof (integrable_cut C mC _ (fun x => bl (z (m + k)%nat x))). exact _. }
      rewrite (expectation_sum_range P _ ib m).
      transitivity (sum_range (fun _ => / INR m * (P C * riskl i)) m).
      + apply (ap (fun f => sum_range f m)). apply path_forall. intros k.
        pose proof (integrable_cut C mC _ (fun x => bl (z (m + k)%nat x))).
        rewrite (expectation_scal P (/ INR m) (fun x => rind C x * loss i (z (m + k)%nat x))).
        rewrite (ec_point C gC (loss i) (IsMeasurableMap0 := mloss i) bl (m + k) (leq_add_r m k)).
        rewrite (risk_at P z mz hl loss mloss i (m + k)). reflexivity.
      + rewrite sum_range_const, <- INR_of_nat. field_paths. apply Rlt_Req_neq'. exact (INR_pos m hm).
  Qed.

  (** On a set of the block, [L_D(h_i)] may be replaced by [L_{S'}(h_i)]. *)
  Lemma ec_emp_ghost (C : X -> HProp) (gC : G C) (i : nat) (c : R)
    : EC C (fun x => c * (emp i m x - riskl i)) = EC C (fun x => c * (emp i m x - ghost_risk i m x)).
  Proof.
    pose proof (measurable_of_block C gC) as mC. pose proof (measurable_rind C mC).
    assert (e : forall F : X -> R, (fun x => rind C x * (c * (emp i m x - F x)))
                = (fun x => c * (rind C x * emp i m x) + - (c * (rind C x * F x)))).
    { intros F. apply path_forall. intros x. ring_paths. }
    rewrite !e.
    assert (b : forall x, Rabs (emp i m x) ≤ 1) by (intros x; exact (unit_abs _ (emp_unit z loss hloss m hm i x))).
    assert (bg : forall x, Rabs (ghost_risk i m x) ≤ 1) by (intros x; exact (unit_abs _ (ghost_risk_unit z loss hloss m hm i x))).
    pose proof (integrable_cut C mC _ b) as X1. pose proof (integrable_cut C mC _ bg) as X2.
    pose proof (integrable_cut C mC (fun _ => riskl i) (fun _ => unit_abs _ (risk_unit P z mz loss mloss hloss i)))
      as X3.
    assert (pe : forall F : X -> R, IsIntegrable mu (fun x => rind C x * F x)
                 -> IsMeasurableMap (fun x => rind C x * F x)
                 -> expectation P (fun x => c * (rind C x * emp i m x) - c * (rind C x * F x))
                    = c * EC C (emp i m) - c * EC C F).
    { intros F iF mF.
      rewrite (expectation_plus P (fun x => c * (rind C x * emp i m x)) (fun x => - (c * (rind C x * F x)))).
      rewrite (expectation_opp P), !(expectation_scal P c).
      - reflexivity.
      - exact mF.
      - exact _. }
    rewrite (pe (fun _ => riskl i) X3 _), (pe (ghost_risk i m) X2 _).
    rewrite (ec_const C mC), (ec_ghost C gC). reflexivity.
  Qed.

  (** * 9. One hypothesis *)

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
    pose proof (measurable_emp_block i) as me.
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
    pose proof (measurable_of_block C gC) as mC.
    set (h := fun x => emp i m x - riskl i).
    pose proof (measurable_dev_block i) as mhG.
    assert (mh : IsMeasurableMap h) by (unfold h; exact _).
    pose proof (fun x => unit_abs _ (adev_unit i x)) as ba.
    rewrite (ec_split C mC h (adev i) ba), (ec_split C mC h (ghost_dev m) ghost_dev_abs).
    pose proof (block_cut_le C gC h mhG) as g1. pose proof (block_cut_gt C gC h mhG) as g2.
    pose proof (measurable_of_block _ g1) as m1. pose proof (measurable_of_block _ g2) as m2.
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
      rewrite (ec_congr _ _ _ e1), (ec_emp_ghost _ g1 i).
      refine (ec_le _ m1 _ _ (bd _ n1) ghost_dev_abs _). intros x _.
      assert (q : - (1 : R) * (emp i m x - ghost_risk i m x) = ghost_risk i m x - emp i m x)
        by ring_paths.
      rewrite q. pose proof (Rle_abs (ghost_risk i m x - emp i m x)). pose proof (tl x). linarith.
    - assert (e2 : forall x, (C ⊓ level_gt h 0) x -> adev i x = 1 * (emp i m x - riskl i)).
      { intros x [_ l]. unfold adev. unfold level_gt, h in l. cbn in l.
        rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ l)). ring_paths. }
      rewrite (ec_congr _ _ _ e2), (ec_emp_ghost _ g2 i).
      refine (ec_le _ m2 _ _ (bd _ p1) ghost_dev_abs _). intros x _.
      rewrite Rmult_1_l. pose proof (Rle_abs (emp i m x - ghost_risk i m x)) as r.
      rewrite Rabs_minus_sym in r. pose proof (tl x). linarith.
  Qed.

  (** * 10. A supremum of functions of the block *)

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
      pose proof (measurable_of_block C gC) as mC.
      pose proof (issigmaalgebra_generated (block_event z m)) as sG.
      set (h := fun x => d (S n) x - dmax n x).
      assert (mhG : @IsMeasurableMap X R G _ h).
      { exact (@measurable_real_plus _ _ X G sG _ _ (md (S n))
                 (@measurable_real_opp _ _ X G sG _ (measurable_dmax_block n))). }
      assert (mh : IsMeasurableMap h) by (unfold h; exact _).
      pose proof (fun x => unit_abs _ (dmax_unit (S n) x)) as bS.
      rewrite (ec_split C mC h (dmax (S n)) bS), (ec_split C mC h F bF).
      pose proof (block_cut_le C gC h mhG) as g1. pose proof (block_cut_gt C gC h mhG) as g2.
      apply Rplus_le_compat.
      - assert (e1 : forall x, (C ⊓ preimage h (ray_le 0)) x -> dmax (S n) x = dmax n x).
        { intros x [_ l]. cbn. apply Rmax_left. unfold h in l. cbn in l. linarith. }
        rewrite (ec_congr _ _ _ e1). exact (IH _ g1).
      - assert (e2 : forall x, (C ⊓ level_gt h 0) x -> dmax (S n) x = d (S n) x).
        { intros x [_ l]. cbn. apply Rmax_right. unfold level_gt, h in l. cbn in l. linarith. }
        rewrite (ec_congr _ _ _ e2). exact (ec (S n) _ g2).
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
