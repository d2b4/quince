(** The ghost sample and symmetrisation, the first step of the proof of
    Theorem 6.11 of Shalev-Shwartz and Ben-David. For a countable class
    of binary hypotheses, given by their error sets [err i] in the
    sample space [Z], and the 0-1 loss, the sample [z 0, ..., z (m - 1)]
    has a ghost sample [z m, ..., z (2m - 1)]. The expected largest gap
    between empirical and true risk is at most the expected largest gap
    between the two empirical risks:
    [E sup_i |L_S(h_i) - L_D(h_i)| ≤ E sup_i |L_{S'}(h_i) - L_S(h_i)|]
    ([symmetrisation_ghost]).

    The book conditions on the first block. Here the conditioning is
    done by hand, on the sets [C] of the σ-algebra the first block
    generates: each ghost point is independent of [C] (SampleBlock), so
    [E[1_C L_{S'}(h_i)] = P(C) L_D(h_i)] ([ec_ghost]) and, splitting [C]
    by the sign of [L_S(h_i) - L_D(h_i)],
    [E[1_C |L_S(h_i) - L_D(h_i)|] ≤ E[1_C sup_j |L_{S'}(h_j) - L_S(h_j)|]]
    ([ec_adev]). Splitting again by which term is larger extends this to
    the maximum over [i ≤ n] ([ec_vmax]), and monotone convergence to
    the supremum over all [i].

    The class is indexed by [nat]: the supremum of an uncountable family
    of measurable functions need not be measurable (Tassarotti et al.,
    section 3). Suprema are taken in [[0, ∞]] ([sup_seq]) and read back
    with [to_real]; every term is in [[0, 1]], so they are finite.

    Original; Shalev-Shwartz and Ben-David, *Understanding Machine
    Learning* (2014), authors' online copy, proof of Theorem 6.11,
    pp. 76-77 (equations (6.4) and (6.5)), for the statement.

    Contents:
    1. Real bounds
    2. The 0-1 loss and the two deviations
    3. Bounds
    4. Measurability
    5. The first block
    6. Expectations on a set of the block
    7. The ghost risk on a set of the block
    8. One hypothesis
    9. Finitely many hypotheses, then all

    Layer: Learning.
    Dependencies: FiniteAgnostic; Probability SampleBlock, VarianceSum,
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
  VarianceSum SampleBlock.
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

Section Symmetrisation.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X Z : Type} `{IsSigmaAlgebra X}
    `{IsSigmaAlgebra Z} (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (z : nat -> X -> Z) (mz : forall k, IsMeasurableMap (z k))
    (hi : IndependentSeq P z) (hl : IdenticalLaws P z)
    (err : nat -> Z -> HProp) (merr : forall i, is_measurable (err i)).

  Local Notation mu := (pmeasure P).

  (** Stated once, so that instance search does not take a sub-σ-algebra for the σ-algebra of [X]. *)
  #[local] Instance ismeasure_mu : IsMeasure mu := @ismeasure_pmeasure X _ _ P _.

  (** * 2. The 0-1 loss and the two deviations *)

  (** The 0-1 loss of [h_i] on [w]: one on its error set. *)
  Definition loss01 (i : nat) (w : Z) : R := rind (err i) w.

  Local Notation risk01 := (risk P z loss01).
  Local Notation emp01 := (emp_risk z loss01).

  (** The empirical risk [L_{S'}(h_i)] on the ghost points [m, ..., 2m - 1]. *)
  Definition ghost_risk (i m : nat) (x : X) : R
    := sum_range (fun k => loss01 i (z (m + k)%nat x)) m / INR m.

  (** [sup_i |L_S(h_i) - L_D(h_i)|]. *)
  Definition unif_dev (m : nat) (x : X) : R
    := to_real (sup_seq (fun i => of_real (Rabs (emp01 i m x - risk01 i)))).

  (** [sup_i |L_{S'}(h_i) - L_S(h_i)|]. *)
  Definition ghost_dev (m : nat) (x : X) : R
    := to_real (sup_seq (fun i => of_real (Rabs (ghost_risk i m x - emp01 i m x)))).

  Example loss01_at (i : nat) (w : Z) : loss01 i w = rind (err i) w := idpath.

  Example unif_dev_at (m : nat) (x : X)
    : unif_dev m x = to_real (sup_seq (fun i => of_real (Rabs (emp01 i m x - risk01 i))))
    := idpath.

  Example ghost_dev_at (m : nat) (x : X)
    : ghost_dev m x = to_real (sup_seq (fun i => of_real (Rabs (ghost_risk i m x - emp01 i m x))))
    := idpath.

  Example ghost_risk_one (i : nat) (x : X)
    : ghost_risk i 1 x = (0 + loss01 i (z 1%nat x)) / INR 1
    := idpath.

  (** * 3. Bounds *)

  Lemma loss01_unit (i : nat) (w : Z) : (0 ≤ loss01 i w) * (loss01 i w ≤ 1).
  Proof. exact (rind_nonneg _ _, rind_le_one _ _). Qed.

  Section Size.

    Context (m : nat) (hm : (0 < m)%nat).

    Lemma emp01_unit (i : nat) (x : X) : (0 ≤ emp01 i m x) * (emp01 i m x ≤ 1).
    Proof. exact (average_unit (fun k => loss01 i (z k x)) (fun k => loss01_unit i _) m hm). Qed.

    Lemma ghost_risk_unit (i : nat) (x : X) : (0 ≤ ghost_risk i m x) * (ghost_risk i m x ≤ 1).
    Proof. exact (average_unit (fun k => loss01 i (z (m + k)%nat x)) (fun k => loss01_unit i _) m hm). Qed.

    Lemma ghost_term_unit (i : nat) (x : X)
      : (0 ≤ Rabs (ghost_risk i m x - emp01 i m x)) * (Rabs (ghost_risk i m x - emp01 i m x) ≤ 1).
    Proof.
      destruct (ghost_risk_unit i x) as [a0 a1]. destruct (emp01_unit i x) as [b0 b1].
      split; [exact (Rabs_pos _) | apply Rabs_le; linarith].
    Qed.

    Lemma ghost_dev_unit (x : X) : (0 ≤ ghost_dev m x) * (ghost_dev m x ≤ 1).
    Proof.
      split; [exact (to_real_nonneg _) |].
      exact (to_real_sup_le _ 1 (Rlt_le_incl _ _ Rlt_0_1) (fun i => snd (ghost_term_unit i x))).
    Qed.

    (** Each gap is at most the supremum. *)
    Lemma ghost_term_le (i : nat) (x : X) : Rabs (ghost_risk i m x - emp01 i m x) ≤ ghost_dev m x.
    Proof.
      exact (to_real_sup_ub (fun i => Rabs (ghost_risk i m x - emp01 i m x)) 1
               (fun i => fst (ghost_term_unit i x)) (fun i => snd (ghost_term_unit i x)) i).
    Qed.

  End Size.

  (** The risk is the probability of the error set at any point. *)
  Lemma risk01_prob (i k : nat) : risk01 i = P (preimage (z k) (err i)).
  Proof.
    rewrite (hl k (err i) (merr i)).
    pose proof (mz 0%nat _ (merr i)) as mA.
    change (integral mu (rind (preimage (z 0%nat) (err i))) = P (preimage (z 0%nat) (err i))).
    rewrite (integral_rind mu _ mA).
    change (to_real (of_real (P (preimage (z 0%nat) (err i)))) = P (preimage (z 0%nat) (err i))).
    exact (to_real_of_real _ (measure_nonneg _ mA)).
  Qed.

  Lemma risk01_unit (i : nat) : (0 ≤ risk01 i) * (risk01 i ≤ 1).
  Proof.
    rewrite (risk01_prob i 0). pose proof (mz 0%nat _ (merr i)) as mA.
    exact (measure_nonneg _ mA, prob_le_one P _ mA).
  Qed.

  (** * 4. Measurability *)

  Global Instance measurable_loss_at (i k : nat) : IsMeasurableMap (fun x => loss01 i (z k x)).
  Proof. exact (measurable_rind (preimage (z k) (err i)) (mz k _ (merr i))). Qed.

  Global Instance measurable_emp01 (i m : nat) : IsMeasurableMap (emp01 i m).
  Proof.
    unfold emp_risk, emp_sum. pose proof (measurable_sum_range _ (fun k => measurable_loss_at i k) m).
    exact _.
  Qed.

  Global Instance measurable_ghost_risk (i m : nat) : IsMeasurableMap (ghost_risk i m).
  Proof.
    unfold ghost_risk. pose proof (measurable_sum_range _ (fun k => measurable_loss_at i (m + k)) m).
    exact _.
  Qed.

  Global Instance measurable_unif_dev (m : nat) : IsMeasurableMap (unif_dev m).
  Proof.
    unfold unif_dev.
    pose proof (measurable_sup_seq (fun i x => of_real (Rabs (emp01 i m x - risk01 i))) (fun i => _)).
    exact _.
  Qed.

  Global Instance measurable_ghost_dev (m : nat) : IsMeasurableMap (ghost_dev m).
  Proof.
    unfold ghost_dev.
    pose proof (measurable_sup_seq (fun i x => of_real (Rabs (ghost_risk i m x - emp01 i m x))) (fun i => _)).
    exact _.
  Qed.

End Symmetrisation.

(** * 5. The first block *)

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
    (err : nat -> Z -> HProp) (merr : forall i, is_measurable (err i))
    (m : nat) (hm : (0 < m)%nat).

  Local Notation mu := (pmeasure P).
  Local Notation risk01 := (risk P z (loss01 err)).
  Local Notation emp01 := (emp_risk z (loss01 err)).
  Local Notation ghost_risk := (ghost_risk z err).
  Local Notation ghost_dev := (ghost_dev z err).
  Local Notation unif_dev := (unif_dev P z err).
  Local Notation loss01 := (loss01 err).

  (** The σ-algebra of the first [m] points. *)
  Local Notation G := (measurable_generated (block_event z m)).

  (** [E[1_C h]]. *)
  Local Notation EC C h := (expectation P (fun x => rind C x * h x)).

  #[local] Instance measurable_emp01_at (i : nat) : IsMeasurableMap (emp01 i m)
    := measurable_emp01 z mz err merr i m.
  #[local] Instance measurable_ghost_risk_at (i : nat) : IsMeasurableMap (ghost_risk i m)
    := measurable_ghost_risk z mz err merr i m.
  #[local] Instance measurable_ghost_dev_at : IsMeasurableMap (ghost_dev m)
    := measurable_ghost_dev z mz err merr m.

  Lemma measurable_of_block (C : X -> HProp) (g : G C) : is_measurable C.
  Proof. exact (generated_least _ (measurable_block_event z mz m) C g). Qed.

  (** The empirical risk is known given the first block. *)
  Lemma measurable_emp01_block (i : nat)
    : @IsMeasurableMap X R (measurable_generated (block_event z m)) _ (emp01 i m).
  Proof.
    pose proof (issigmaalgebra_generated (block_event z m)) as sG.
    assert (ml : forall k, (k < m)%nat
              -> @IsMeasurableMap X R (measurable_generated (block_event z m)) _ (fun x => loss01 i (z k x))).
    { intros k lk U mU. exact (measurable_block_term z m k lk _ (measurable_rind (err i) (merr i) U mU)). }
    assert (ms : forall n, (n <= m)%nat -> @IsMeasurableMap X R (measurable_generated (block_event z m)) _
                                          (fun x => sum_range (fun k => loss01 i (z k x)) n)).
    { intros n. induction n as [| n IH]; intros le.
      - exact (measurable_real_const (H1 := measurable_generated (block_event z m)) 0).
      - exact (@measurable_real_plus _ _ X (measurable_generated (block_event z m)) sG _ _
                 (IH (leq_succ_l le)) (ml n le)). }
    unfold emp_risk, emp_sum.
    exact (@measurable_real_mult _ _ X (measurable_generated (block_event z m)) sG _ (fun _ => / INR m)
             (ms m (leq_refl m)) (measurable_real_const (H1 := measurable_generated (block_event z m)) _)).
  Qed.

  (** * 6. Expectations on a set of the block *)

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

  (** * 7. The ghost risk on a set of the block *)

  Lemma ec_const (C : X -> HProp) (mC : is_measurable C) (c : R) : EC C (fun _ => c) = P C * c.
  Proof.
    pose proof (measurable_rind C mC).
    transitivity (expectation P (fun x => c * rind C x)).
    - apply ap, path_forall. intros x. apply Rmult_comm.
    - rewrite (expectation_scal P c (rind C)), (expectation_rind P C mC). apply Rmult_comm.
  Qed.

  (** [E[1_C L_{S'}(h_i)] = P(C) L_D(h_i)]: the ghost points are independent of the block. *)
  Lemma ec_ghost (C : X -> HProp) (gC : G C) (i : nat) : EC C (ghost_risk i m) = P C * risk01 i.
  Proof.
    pose proof (measurable_of_block C gC) as mC.
    pose (B := fun k => C ⊓ preimage (z (m + k)%nat) (err i)).
    assert (mB : forall k, is_measurable (B k)) by (intros k; exact (measurable_meet _ _ mC (mz _ _ (merr i)))).
    transitivity (expectation P (fun x => sum_range (fun k => / INR m * rind (B k) x) m)).
    - apply ap, path_forall. intros x. unfold ghost_risk.
      rewrite <- (sum_range_mult_l (/ INR m) (fun k => rind (B k) x) m).
      transitivity (/ INR m * sum_range (fun k => rind C x * loss01 i (z (m + k)%nat x)) m).
      + rewrite <- (sum_range_mult_l (rind C x)). unfold Symmetrisation.ghost_risk. ring_paths.
      + apply (ap (fun t => / INR m * t)). apply (ap (fun f => sum_range f m)). apply path_forall. intros k.
        exact (rind_meet C _ x).
    - assert (ib : forall k, IsIntegrable mu (fun x => / INR m * rind (B k) x)).
      { intros k. pose proof (measurable_rind (B k) (mB k)).
        pose proof (integrable_prind P (B k) (mB k)). exact _. }
      rewrite (expectation_sum_range P _ ib m).
      transitivity (sum_range (fun _ => / INR m * (P C * risk01 i)) m).
      + apply (ap (fun f => sum_range f m)). apply path_forall. intros k.
        pose proof (measurable_rind (B k) (mB k)).
        rewrite (expectation_scal P (/ INR m) (rind (B k))), (expectation_rind P (B k) (mB k)).
        unfold B. rewrite (block_independent P z mz hi m (m + k) (leq_add_r m k) (err i) (merr i) C gC).
        rewrite <- (risk01_prob P z mz hl err merr i (m + k)). reflexivity.
      + rewrite sum_range_const, <- INR_of_nat. field_paths. apply Rlt_Req_neq'. exact (INR_pos m hm).
  Qed.

  (** On a set of the block, [L_D(h_i)] may be replaced by [L_{S'}(h_i)]. *)
  Lemma ec_emp_ghost (C : X -> HProp) (gC : G C) (i : nat) (c : R)
    : EC C (fun x => c * (emp01 i m x - risk01 i)) = EC C (fun x => c * (emp01 i m x - ghost_risk i m x)).
  Proof.
    pose proof (measurable_of_block C gC) as mC. pose proof (measurable_rind C mC).
    assert (e : forall F : X -> R, (fun x => rind C x * (c * (emp01 i m x - F x)))
                = (fun x => c * (rind C x * emp01 i m x) + - (c * (rind C x * F x)))).
    { intros F. apply path_forall. intros x. ring_paths. }
    rewrite !e.
    assert (b : forall x, Rabs (emp01 i m x) ≤ 1) by (intros x; exact (unit_abs _ (emp01_unit z err m hm i x))).
    assert (bg : forall x, Rabs (ghost_risk i m x) ≤ 1) by (intros x; exact (unit_abs _ (ghost_risk_unit z err m hm i x))).
    pose proof (integrable_cut C mC _ b) as X1. pose proof (integrable_cut C mC _ bg) as X2.
    pose proof (integrable_cut C mC (fun _ => risk01 i) (fun _ => unit_abs _ (risk01_unit P z mz hl err merr i)))
      as X3.
    assert (pe : forall F : X -> R, IsIntegrable mu (fun x => rind C x * F x)
                 -> IsMeasurableMap (fun x => rind C x * F x)
                 -> expectation P (fun x => c * (rind C x * emp01 i m x) - c * (rind C x * F x))
                    = c * EC C (emp01 i m) - c * EC C F).
    { intros F iF mF.
      rewrite (expectation_plus P (fun x => c * (rind C x * emp01 i m x)) (fun x => - (c * (rind C x * F x)))).
      rewrite (expectation_opp P), !(expectation_scal P c).
      - reflexivity.
      - exact mF.
      - exact _. }
    rewrite (pe (fun _ => risk01 i) X3 _), (pe (ghost_risk i m) X2 _).
    rewrite (ec_const C mC), (ec_ghost C gC). reflexivity.
  Qed.

  (** * 8. One hypothesis *)

  Definition adev (i : nat) (x : X) : R := Rabs (emp01 i m x - risk01 i).

  Example adev_at (i : nat) (x : X) : adev i x = Rabs (emp01 i m x - risk01 i) := idpath.

  Lemma adev_unit (i : nat) (x : X) : (0 ≤ adev i x) * (adev i x ≤ 1).
  Proof.
    destruct (emp01_unit z err m hm i x) as [a0 a1].
    destruct (risk01_unit P z mz hl err merr i) as [b0 b1].
    split; [exact (Rabs_pos _) | apply Rabs_le; linarith].
  Qed.

  Lemma measurable_dev_block (i : nat) : @IsMeasurableMap X R G _ (fun x => emp01 i m x - risk01 i).
  Proof.
    pose proof (issigmaalgebra_generated (block_event z m)) as sG.
    pose proof (measurable_emp01_block i) as me.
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
  Proof. exact (unit_abs _ (ghost_dev_unit z err m hm x)). Qed.

  (** [E[1_C |L_S(h_i) - L_D(h_i)|] ≤ E[1_C sup_j |L_{S'}(h_j) - L_S(h_j)|]]. *)
  Lemma ec_adev (C : X -> HProp) (gC : G C) (i : nat) : EC C (adev i) ≤ EC C (ghost_dev m).
  Proof.
    pose proof (measurable_of_block C gC) as mC.
    set (h := fun x => emp01 i m x - risk01 i).
    pose proof (measurable_dev_block i) as mhG.
    assert (mh : IsMeasurableMap h) by (unfold h; exact _).
    pose proof (fun x => unit_abs _ (adev_unit i x)) as ba.
    rewrite (ec_split C mC h (adev i) ba), (ec_split C mC h (ghost_dev m) ghost_dev_abs).
    pose proof (block_cut_le C gC h mhG) as g1. pose proof (block_cut_gt C gC h mhG) as g2.
    pose proof (measurable_of_block _ g1) as m1. pose proof (measurable_of_block _ g2) as m2.
    pose proof (fun x => ghost_term_le z err m hm i x) as tl.
    assert (bd : forall c, (Rabs c ≤ 1) -> forall x, Rabs (c * (emp01 i m x - ghost_risk i m x)) ≤ 1).
    { intros c hc x. refine (mult_unit_le _ _ hc _). rewrite Rabs_minus_sym.
      exact (snd (ghost_term_unit z err m hm i x)). }
    assert (bd' : forall c, (Rabs c ≤ 1) -> forall x, Rabs (c * (emp01 i m x - risk01 i)) ≤ 1).
    { intros c hc x. refine (mult_unit_le _ _ hc _). rewrite <- (Rabs_Rabsolu (emp01 i m x - risk01 i)).
      exact (unit_abs _ (adev_unit i x)). }
    assert (n1 : Rabs (- (1 : R)) ≤ 1) by (rewrite Rabs_Ropp, Rabs_R1; exact (Rle_refl _)).
    assert (p1 : Rabs (1 : R) ≤ 1) by (rewrite Rabs_R1; exact (Rle_refl _)).
    apply Rplus_le_compat.
    - assert (e1 : forall x, (C ⊓ preimage h (ray_le 0)) x -> adev i x = - (1 : R) * (emp01 i m x - risk01 i)).
      { intros x [_ l]. unfold adev. rewrite (Rabs_left1 _ l). unfold h. ring_paths. }
      rewrite (ec_congr _ _ _ e1), (ec_emp_ghost _ g1 i).
      refine (ec_le _ m1 _ _ (bd _ n1) ghost_dev_abs _). intros x _.
      assert (q : - (1 : R) * (emp01 i m x - ghost_risk i m x) = ghost_risk i m x - emp01 i m x)
        by ring_paths.
      rewrite q. pose proof (Rle_abs (ghost_risk i m x - emp01 i m x)). pose proof (tl x). linarith.
    - assert (e2 : forall x, (C ⊓ level_gt h 0) x -> adev i x = 1 * (emp01 i m x - risk01 i)).
      { intros x [_ l]. unfold adev. unfold level_gt, h in l. cbn in l.
        rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ l)). ring_paths. }
      rewrite (ec_congr _ _ _ e2), (ec_emp_ghost _ g2 i).
      refine (ec_le _ m2 _ _ (bd _ p1) ghost_dev_abs _). intros x _.
      rewrite Rmult_1_l. pose proof (Rle_abs (emp01 i m x - ghost_risk i m x)) as r.
      rewrite Rabs_minus_sym in r. pose proof (tl x). linarith.
  Qed.

  (** * 9. Finitely many hypotheses, then all *)

  (** [max_{i ≤ n} |L_S(h_i) - L_D(h_i)|]. *)
  Fixpoint vmax (n : nat) (x : X) : R
    := match n with
       | O => adev 0 x
       | S n => Rmax (vmax n x) (adev (S n) x)
       end.

  Example vmax_one (x : X) : vmax 1 x = Rmax (adev 0 x) (adev 1 x) := idpath.

  Lemma vmax_unit (n : nat) (x : X) : (0 ≤ vmax n x) * (vmax n x ≤ 1).
  Proof.
    induction n as [| n IH]; [exact (adev_unit 0 x) |].
    destruct IH as [a0 a1]. destruct (adev_unit (S n) x) as [b0 b1]. split.
    - exact (Rle_trans _ _ _ a0 (Rmax_l _ _)).
    - exact (Rmax_lub _ _ _ a1 b1).
  Qed.

  #[local] Instance measurable_vmax (n : nat) : IsMeasurableMap (vmax n).
  Proof. induction n as [| n IH]; cbn; exact _. Qed.

  Lemma measurable_vmax_block (n : nat) : @IsMeasurableMap X R G _ (vmax n).
  Proof.
    pose proof (issigmaalgebra_generated (block_event z m)) as sG.
    induction n as [| n IH]; [exact (measurable_adev_block 0) |].
    exact (@measurable_real_max _ _ X G sG _ _ IH (measurable_adev_block (S n))).
  Qed.

  Lemma ec_vmax (n : nat) : forall C, G C -> EC C (vmax n) ≤ EC C (ghost_dev m).
  Proof.
    induction n as [| n IH]; intros C gC; [exact (ec_adev C gC 0) |].
    pose proof (measurable_of_block C gC) as mC.
    pose proof (issigmaalgebra_generated (block_event z m)) as sG.
    set (h := fun x => adev (S n) x - vmax n x).
    assert (mhG : @IsMeasurableMap X R G _ h).
    { exact (@measurable_real_plus _ _ X G sG _ _ (measurable_adev_block (S n))
               (@measurable_real_opp _ _ X G sG _ (measurable_vmax_block n))). }
    assert (mh : IsMeasurableMap h) by (unfold h; exact _).
    pose proof (fun x => unit_abs _ (vmax_unit (S n) x)) as bS.
    pose proof (fun x => unit_abs _ (vmax_unit n x)) as bn.
    pose proof (fun x => unit_abs _ (adev_unit (S n) x)) as ba.
    rewrite (ec_split C mC h (vmax (S n)) bS), (ec_split C mC h (ghost_dev m) ghost_dev_abs).
    pose proof (block_cut_le C gC h mhG) as g1. pose proof (block_cut_gt C gC h mhG) as g2.
    apply Rplus_le_compat.
    - assert (e1 : forall x, (C ⊓ preimage h (ray_le 0)) x -> vmax (S n) x = vmax n x).
      { intros x [_ l]. cbn. apply Rmax_left. unfold h in l. cbn in l. linarith. }
      rewrite (ec_congr _ _ _ e1). exact (IH _ g1).
    - assert (e2 : forall x, (C ⊓ level_gt h 0) x -> vmax (S n) x = adev (S n) x).
      { intros x [_ l]. cbn. apply Rmax_right. unfold level_gt, h in l. cbn in l. linarith. }
      rewrite (ec_congr _ _ _ e2). exact (ec_adev _ g2 (S n)).
  Qed.

  Lemma adev_le_vmax (i : nat) (x : X) : adev i x ≤ vmax i x.
  Proof. destruct i as [| i]; [exact (Rle_refl _) | exact (Rmax_r _ _)]. Qed.

  (** The supremum over all hypotheses is the supremum of the finite maxima. *)
  Lemma sup_vmax (x : X)
    : sup_seq (fun i => of_real (adev i x)) = sup_seq (fun n => of_real (vmax n x)).
  Proof.
    apply (antisymmetry (≤)).
    - apply sup_seq_le. intros i.
      exact (transitivity (of_real_le _ _ (adev_le_vmax i x)) (le_sup_seq (fun n => of_real (vmax n x)) i)).
    - apply sup_seq_le. intros n. induction n as [| n IH].
      + exact (le_sup_seq (fun i => of_real (adev i x)) 0).
      + cbn. destruct (Rle_lt_dec (vmax n x) (adev (S n) x)) as [l | l].
        * rewrite (Rmax_right _ _ l). exact (le_sup_seq (fun i => of_real (adev i x)) (S n)).
        * rewrite (Rmax_left _ _ (Rlt_le_incl _ _ l)). exact IH.
  Qed.

  (** Equations (6.4) to (6.5) of the proof of Theorem 6.11: the expected
      uniform deviation is at most the expected gap to a ghost sample. *)
  Theorem symmetrisation_ghost : expectation P (unif_dev m) ≤ expectation P (ghost_dev m).
  Proof.
    pose proof (fun x => unit_abs _ (vmax_unit 0 x)) as b0.
    assert (hn : forall n, expectation P (vmax n) ≤ expectation P (ghost_dev m)).
    { intros n. pose proof (ec_vmax n ⊤ (@measurable_top X G (issigmaalgebra_generated _))) as q.
      assert (t : forall F : X -> R, (fun x => rind ⊤ x * F x) = F).
      { intros F. apply path_forall. intros x. rewrite (rind_in ⊤ x tt). apply Rmult_1_l. }
      rewrite !t in q. exact q. }
    set (Sv := fun x => sup_seq (fun n => of_real (vmax n x))).
    assert (fin : forall x, Sv x <> infty).
    { intros x. exact (finite_le _ _ (sup_seq_le _ (of_real 1) (fun n => of_real_le _ _ (snd (vmax_unit n x))))
                         (of_real_ne_infty 1)). }
    assert (eu : forall x, of_real (unif_dev m x) = Sv x).
    { intros x. unfold Symmetrisation.unif_dev. change (of_real (to_real (sup_seq (fun i => of_real (adev i x)))) = Sv x).
      rewrite sup_vmax. exact (of_real_to_real _ (fin x)). }
    pose proof (fun n => integrable_bounded P (vmax n) 1 (fun x => unit_abs _ (vmax_unit n x))) as iv.
    unfold expectation.
    rewrite (integral_nonneg_eq mu (unif_dev m) (fun x => to_real_nonneg _)).
    rewrite (ap (lintegral mu) (path_forall _ _ eu)).
    unfold Sv. rewrite (lintegral_sup_seq mu (fun n x => of_real (vmax n x)) (fun n => _)
                          (fun n x => of_real_le _ _ (Rmax_l _ _))).
    rewrite (ap sup_seq (path_forall _ _ (fun n => lintegral_integral mu (vmax n) (fun x => fst (vmax_unit n x))))).
    exact (to_real_sup_le _ _ (expectation_nonneg P _ (fun x => fst (ghost_dev_unit z err m hm x))) hn).
  Qed.

End Ghost.
