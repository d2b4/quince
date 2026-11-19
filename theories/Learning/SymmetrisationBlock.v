(** Expectations on the sets of the first block, the conditioning step
    of the proofs of Theorem 6.11 and Lemma 26.2 of Shalev-Shwartz and
    Ben-David. The book conditions on the first block
    [z 0, ..., z (m - 1)]. Here the conditioning is done by hand, on the
    sets [C] of the σ-algebra the first block generates: the empirical
    risk is measurable for it ([measurable_emp_block]); each ghost point
    is independent of [C] (SampleBlock), so [E[1_C ℓ_i(z j)] = P(C) L_D(h_i)]
    for [j ≥ m] ([ec_point]) and [E[1_C L_{S'}(h_i)] = P(C) L_D(h_i)]
    ([ec_ghost]); and [E[1_C (L_S(h_i) - L_D(h_i))]] is
    [E[1_C (L_S(h_i) - L_{S'}(h_i))]] ([ec_emp_ghost]). Expectations on
    [C] split by the sign of a function of the block ([ec_split],
    [block_cut_le], [block_cut_gt]).

    Original; Shalev-Shwartz and Ben-David, *Understanding Machine
    Learning* (2014), authors' online copy, proof of Theorem 6.11,
    p. 76 (the first inequality of (6.5)), for the statement.

    Contents:
    1. The first block
    2. Expectations on a set of the block
    3. The ghost risk on a set of the block

    Layer: Learning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations Subsets RangeSum Projective CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel SigmaGenerated
  MeasurableReal Integrable IndicatorReal
  MeasurableExtended.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence IndependentSample
  VarianceSum SampleBlock IndependentProduct.
From Quince.Learning Require Import FiniteAgnostic Symmetrisation.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance measurable_ennreal.

(** * 1. The first block *)

(** The first block's σ-algebra is generated and contained in that of
    [X], so it sits a universe above it, while Measure/CondExpL2 takes
    the sub-σ-algebra at the universe of [X]'s. So the proof below works
    with the sets of the block and their independence from the ghost
    points, not with a conditional expectation; and a section of its own
    keeps out the universes the proofs of Symmetrisation fixed. *)
Section Block.

  Context `{HasTrChoice 0 nat} {X Z : Type} `{IsSigmaAlgebra X} `{IsSigmaAlgebra Z}
    (P : (X -> HProp) -> R) (z : nat -> X -> Z) (mz : forall k, IsMeasurableMap (z k))
    (hi : IndependentSeq P z) (hl : IdenticalLaws P z) (loss : nat -> Z -> R)
    (hloss : forall i w, (0 ≤ loss i w) * (loss i w ≤ 1)) (m : nat) (hm : (0 < m)%nat).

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

  #[local] Instance measurable_emp_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (mloss : forall i, IsMeasurableMap (loss i)) (i : nat) : IsMeasurableMap (emp i m)
    := measurable_emp z mz loss mloss i m.
  #[local] Instance measurable_ghost_risk_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (mloss : forall i, IsMeasurableMap (loss i)) (i : nat) : IsMeasurableMap (ghost_risk i m)
    := measurable_ghost_risk z mz loss mloss i m.
  #[local] Instance measurable_ghost_dev_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (mloss : forall i, IsMeasurableMap (loss i)) : IsMeasurableMap (ghost_dev m)
    := measurable_ghost_dev z mz loss mloss m.

  Lemma measurable_of_block `{lem : ExcludedMiddle} `{ua : Univalence}
      (C : X -> HProp) (g : G C) : is_measurable C.
  Proof. exact (generated_least _ (measurable_block_event z mz m) C g). Qed.

  (** The empirical risk is known given the first block. *)
  Lemma measurable_emp_block `{lem : ExcludedMiddle} `{ua : Univalence}
      (mloss : forall i, IsMeasurableMap (loss i)) (i : nat)
    : @IsMeasurableMap X R (measurable_generated (block_event z m)) _ (emp i m).
  Proof.
    pose proof (issigmaalgebra_generated (block_event z m)) as sG.
    assert (ml : forall k, (k < m)%nat
              -> @IsMeasurableMap X R (measurable_generated (block_event z m)) _ (fun x => loss i (z k x))).
    { intros k lk U mU. exact (measurable_block_term z m k lk _ (mloss i U mU)). }
    assert (ms : forall n, (n <= m)%nat -> @IsMeasurableMap X R (measurable_generated (block_event z m)) _
                                          (fun x => sum_range (fun k => loss i (z k x)) n)).
    { intros n. induction n as [| n IH]; intros le.
      - exact (measurable_real_const (H := measurable_generated (block_event z m)) 0).
      - exact (@measurable_real_plus _ _ X (measurable_generated (block_event z m)) sG _ _
                 (IH (leq_succ_l le)) (ml n le)). }
    unfold emp_risk, emp_sum.
    exact (@measurable_real_mult _ _ X (measurable_generated (block_event z m)) sG _ (fun _ => / INR m)
             (ms m (leq_refl m)) (measurable_real_const (H := measurable_generated (block_event z m)) _)).
  Qed.

  (** * 2. Expectations on a set of the block *)

  Lemma integrable_cut `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (C : X -> HProp) (mC : is_measurable C) (F : X -> R) `{!IsMeasurableMap F}
    (hF : forall x, Rabs (F x) ≤ 1) : IsIntegrable mu (fun x => rind C x * F x).
  Proof.
    pose proof (measurable_rind C mC).
    exact (integrable_bounded P _ 1 (fun x => mult_unit_le _ _ (rind_abs C x) (hF x))).
  Qed.

  (** Only the values on [C] count. *)
  Lemma ec_congr `{lem : ExcludedMiddle} `{ua : Univalence}
      (C : X -> HProp) (F F' : X -> R) (e : forall x, C x -> F x = F' x) : EC C F = EC C F'.
  Proof.
    apply ap, path_forall. intros x. destruct (LEM (C x) _) as [c | c].
    - rewrite (e x c). reflexivity.
    - rewrite (rind_out C x c). cring_paths.
  Qed.

  Lemma ec_le `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (C : X -> HProp) (mC : is_measurable C) (F F' : X -> R) `{!IsMeasurableMap F}
    `{!IsMeasurableMap F'} (hF : forall x, Rabs (F x) ≤ 1) (hF' : forall x, Rabs (F' x) ≤ 1)
    (h : forall x, C x -> F x ≤ F' x)
    : EC C F ≤ EC C F'.
  Proof.
    pose proof (integrable_cut C mC F hF). pose proof (integrable_cut C mC F' hF').
    refine (expectation_mono P _ _ _). intros x. destruct (LEM (C x) _) as [c | c].
    - rewrite (rind_in C x c), !Rmult_1_l. exact (h x c).
    - rewrite (rind_out C x c). assert (q : forall t : R, 0 * t = 0) by (intros t; cring_paths).
      rewrite !q. exact (Rle_refl _).
  Qed.

  (** Splitting [C] by the sign of [h]. *)
  Lemma rind_split `{lem : ExcludedMiddle} `{ua : Univalence} (C : X -> HProp) (h : X -> R) (x : X)
    : rind C x = rind (C ⊓ preimage h (ray_le 0)) x + rind (C ⊓ level_gt h 0) x.
  Proof.
    rewrite <- !rind_meet.
    destruct (Rle_lt_dec (h x) 0) as [l | l].
    - rewrite (rind_in (preimage h (ray_le 0)) x l).
      rewrite (rind_out (level_gt h 0) x (fun q => Rlt_not_le _ _ q l)). cring_paths.
    - rewrite (rind_out (preimage h (ray_le 0)) x (fun q => Rlt_not_le _ _ l q)).
      rewrite (rind_in (level_gt h 0) x l). cring_paths.
  Qed.

  Lemma ec_split `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (C : X -> HProp) (mC : is_measurable C) (h : X -> R) `{!IsMeasurableMap h}
    (F : X -> R) `{!IsMeasurableMap F} (hF : forall x, Rabs (F x) ≤ 1)
    : EC C F = EC (C ⊓ preimage h (ray_le 0)) F + EC (C ⊓ level_gt h 0) F.
  Proof.
    pose proof (integrable_cut _ (measurable_meet _ _ mC (measurable_real_le h 0)) F hF).
    pose proof (integrable_cut _ (measurable_meet _ _ mC (measurable_real_gt h 0)) F hF).
    rewrite <- (expectation_plus P (fun x => rind (C ⊓ preimage h (ray_le 0)) x * F x)
                 (fun x => rind (C ⊓ level_gt h 0) x * F x)).
    apply ap, path_forall. intros x. rewrite (rind_split C h x). cring_paths.
  Qed.

  Lemma block_cut_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (C : X -> HProp) (gC : G C) (h : X -> R) (mh : @IsMeasurableMap X R G _ h)
    : G (C ⊓ preimage h (ray_le 0)).
  Proof.
    pose proof (issigmaalgebra_generated (block_event z m)) as sG.
    exact (measurable_meet _ _ gC (measurable_real_le (H := G) h 0)).
  Qed.

  Lemma block_cut_gt `{lem : ExcludedMiddle} `{ua : Univalence}
      (C : X -> HProp) (gC : G C) (h : X -> R) (mh : @IsMeasurableMap X R G _ h)
    : G (C ⊓ level_gt h 0).
  Proof.
    pose proof (issigmaalgebra_generated (block_event z m)) as sG.
    exact (measurable_meet _ _ gC (measurable_real_gt (H := G) h 0)).
  Qed.

  (** * 3. The ghost risk on a set of the block *)

  Lemma ec_const `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (C : X -> HProp) (mC : is_measurable C) (c : R) : EC C (fun _ => c) = P C * c.
  Proof.
    pose proof (measurable_rind C mC).
    transitivity (expectation P (fun x => c * rind C x)).
    - apply ap, path_forall. intros x. apply Rmult_comm.
    - rewrite (expectation_scal P c (rind C)), (expectation_rind P C mC). apply Rmult_comm.
  Qed.

  (** A bounded function of a later point is independent of each set of the block. *)
  Lemma ec_point `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (C : X -> HProp) (gC : G C) (f : Z -> R) `{!IsMeasurableMap f}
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
  Lemma ec_ghost `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (mloss : forall i, IsMeasurableMap (loss i))
      (C : X -> HProp) (gC : G C) (i : nat) : EC C (ghost_risk i m) = P C * riskl i.
  Proof.
    pose proof (measurable_of_block C gC) as mC.
    pose proof (fun w => unit_abs _ (hloss i w)) as bl.
    transitivity (expectation P (fun x => sum_range (fun k => / INR m * (rind C x * loss i (z (m + k)%nat x))) m)).
    - apply ap, path_forall. intros x. unfold Symmetrisation.ghost_risk.
      rewrite <- (sum_range_mult_l (/ INR m) (fun k => rind C x * loss i (z (m + k)%nat x)) m).
      rewrite <- (sum_range_mult_l (rind C x) (fun k => loss i (z (m + k)%nat x)) m). cring_paths.
    - assert (ib : forall k, IsIntegrable mu (fun x => / INR m * (rind C x * loss i (z (m + k)%nat x)))).
      { intros k. pose proof (integrable_cut C mC _ (fun x => bl (z (m + k)%nat x))). exact _. }
      rewrite (expectation_sum_range P _ ib m).
      transitivity (sum_range (fun _ => / INR m * (P C * riskl i)) m).
      + apply (ap (fun f => sum_range f m)). apply path_forall. intros k.
        pose proof (integrable_cut C mC _ (fun x => bl (z (m + k)%nat x))).
        rewrite (expectation_scal P (/ INR m) (fun x => rind C x * loss i (z (m + k)%nat x))).
        rewrite (ec_point C gC (loss i) (IsMeasurableMap0 := mloss i) bl (m + k) (leq_add_r m k)).
        rewrite (risk_at P z mz hl loss mloss i (m + k)). reflexivity.
      + rewrite sum_range_const, <- INR_of_nat. cfield_paths. apply Rlt_neq. exact (INR_pos m hm).
  Qed.

  (** On a set of the block, [L_D(h_i)] may be replaced by [L_{S'}(h_i)]. *)
  Lemma ec_emp_ghost `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (mloss : forall i, IsMeasurableMap (loss i)) (C : X -> HProp) (gC : G C) (i : nat) (c : R)
    : EC C (fun x => c * (emp i m x - riskl i)) = EC C (fun x => c * (emp i m x - ghost_risk i m x)).
  Proof.
    pose proof (measurable_of_block C gC) as mC. pose proof (measurable_rind C mC).
    assert (e : forall F : X -> R, (fun x => rind C x * (c * (emp i m x - F x)))
                = (fun x => c * (rind C x * emp i m x) + - (c * (rind C x * F x)))).
    { intros F. apply path_forall. intros x. cring_paths. }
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
    rewrite (ec_const C mC), (ec_ghost mloss C gC). reflexivity.
  Qed.

End Block.
