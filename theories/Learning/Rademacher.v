(** The Rademacher bound of Shalev-Shwartz and Ben-David, Lemma 26.2
    and Theorem 26.5, for a countable class of hypotheses with losses
    [loss i] in [[0, 1]]. The empirical Rademacher complexity of the
    first [m] points is RademacherLinear's [rad_count] of the losses
    ([emp_rad]): the average over uniform signs of
    [sup_i Σ_k σ_k ℓ_i(z k) / m], the supremum taken in [[0, ∞]], so
    that it is the book's [R(ℓ ∘ H ∘ S)] for the class with a zero
    hypothesis added. That is at least the book's, and equal to it for a
    class closed under negation; every bound below is an upper bound.

    RepresentativenessGhost bounds the representativeness by the signed
    one-sided gap, [E Rep ≤ E E_σ sup_i max (0, Σ_k σ_k (ℓ_i(z k) -
    ℓ_i(z (m + k)))) / m] ([rep_signed]). Splitting the signed sum
    ([signed_gap_le]) and flipping the signs of the ghost block
    ([RademacherSet.expect_sign_flip]) bounds the sign average by the
    complexity of the first block plus that of the ghost block
    ([sign_average_le]); the ghost block has the first block's law
    ([SampleSwap.exchange]), so [E Rep ≤ 2 E R(ℓ ∘ H ∘ S)]
    ([rademacher_symmetrisation], Lemma 26.2). With the concentration
    of the representativeness ([rep_concentration]) this gives
    [P (Rep ≥ 2 E R(ℓ ∘ H ∘ S) + t) ≤ e^{-2 m t²}] ([rademacher_bound]),
    the first bound of Theorem 26.5 for [c = 1] in tail form. [Rep]
    bounds every [L_D(h_i) - L_S(h_i)], so at [t = √(ln (1/δ) / (2m))]
    every hypothesis has [L_D(h) - L_S(h) ≤ 2 E R(ℓ ∘ H ∘ S) + t] with
    probability at least [1 - δ].

    Original; Shalev-Shwartz and Ben-David, *Understanding Machine
    Learning* (2014), authors' online copy, section 26.1: (26.4)-(26.5)
    (p. 376), Lemma 26.2 (pp. 376-377) and Theorem 26.5 (p. 378) and its
    proof (p. 379). The book states Theorem 26.5
    with the term [c √(2 ln (2/δ) / m)], from McDiarmid with constant
    [2c/m]; for losses in [[0, 1]] the constant [1/m] of
    [rep_bounded_difference] gives a smaller term here.

    Contents:
    1. Signed sums of values in [[-1, 1]]
    2. The complexity of a sequence
    3. The signed gap and the two blocks
    4. Lemma 26.2 and Theorem 26.5

    Layer: Learning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations RangeSum FinSets FinNat
  Projective CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp.
From Quince.Combinatorics Require Import FiniteTypes FiniteSum FiniteSumTypes.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel SigmaGenerated MeasurableReal
  ExtendedSeries ExtendedSup Integrable IntegralScaling IntegrableFinite MeasurableExtended
  SequenceSigma MeasurableConst Measure MeasureMonotone.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation FiniteSpace
  Expectation Independence IndependentSample MarkovIntegral DoobProcess McDiarmid SampleSwap.
From Quince.Learning Require Import FiniteAgnostic SignAverage RademacherSet RademacherSetOps
  RademacherLinear Symmetrisation GhostSigns GhostSignAverage Representativeness
  RepresentativenessGhost.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance measurable_ennreal.
#[local] Existing Instance measurable_seq.

(** * 1. Signed sums of values in [[-1, 1]] *)

(** [of_real] reads negative numbers as [0]. *)
Lemma of_real_max0 `{lem : ExcludedMiddle} `{ua : Univalence}
    (x : R) : of_real (Rmax 0 x) = of_real x.
Proof.
  destruct (Rle_lt_dec x 0) as [l | l].
  - rewrite (Rmax_left _ _ l). unfold of_real.
    destruct (Rle_lt_dec 0 0) as [_ | l0]; [| elim (Rlt_irrefl _ l0)].
    destruct (Rle_lt_dec x 0) as [_ | l1]; [reflexivity | elim (Rlt_not_le _ _ l1 l)].
  - rewrite (Rmax_right _ _ (Rlt_le_incl _ _ l)). reflexivity.
Qed.

Lemma signed_sum_le_count `{lem : ExcludedMiddle} `{ua : Univalence}
    (m : nat) (t : Fin m -> Bool) (d : nat -> R) (hd : forall k, Rabs (d k) ≤ 1)
  : signed_sum t (fun j => d (fin_to_nat j)) ≤ INR m.
Proof.
  rewrite (signed_sum_range m t d).
  refine (Rle_trans _ _ _ (sum_range_le _ (fun _ => 1) m _) _).
  - intros k _. exact (Rle_trans _ _ _ (rsign_mult_le_abs _ _) (hd k)).
  - rewrite sum_range_const, <- INR_of_nat, Rmult_1_r. exact (Rle_refl _).
Qed.

(** The functions of a sign vector on [m] places, summed. *)
Lemma measurable_fsum_sign `{lem : ExcludedMiddle} `{ua : Univalence}
    {X : Type} `{IsSigmaAlgebra X} (m : nat)
  (g : (Fin m -> Bool) -> X -> R) (hg : forall t, IsMeasurableMap (g t))
  : IsMeasurableMap (fun x => fsum (fun t => g t x)).
Proof.
  revert g hg. induction m as [| m IH]; intros g hg.
  - exact (transport IsMeasurableMap (path_forall _ _ (fun x => (fsum_contr (fun t => g t x))^)) (hg _)).
  - refine (transport IsMeasurableMap (path_forall _ _ (fun x => (fsum_sign_succ m (fun t => g t x))^))
              (IH (fun t x => g (sign_ext t true) x + g (sign_ext t false) x) (fun t => _))).
Qed.

(** * 2. The complexity of a sequence *)

Section Complexity.

  Context {Z : Type} `{IsSigmaAlgebra Z} (loss : nat -> Z -> R)
    (hloss : forall i w, (0 ≤ loss i w) * (loss i w ≤ 1)).

  #[local] Instance issigmaalgebra_seq_rad `{ua : Univalence}
      : @IsSigmaAlgebra (nat -> Z) measurable_seq
    := issigmaalgebra_generated _.

  (** [R(ℓ ∘ H ∘ S)] at the places [0, ..., m - 1] of [y], with the zero hypothesis. *)
  Definition seq_rad `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (y : nat -> Z) : R := rad_count m (fun i j => loss i (y (fin_to_nat j))).

  Example seq_rad_at `{lem : ExcludedMiddle} `{ua : Univalence} (m : nat) (y : nat -> Z)
    : seq_rad m y = expect (sign_space m) (fun s => to_real (sup_seq (fun i =>
                      of_real (signed_sum s (fun j => loss i (y (fin_to_nat j))))))) / INR m
    := idpath.

  (** The supremum over the class at one sign vector. *)
  Local Notation sign_sup m s y := (to_real (sup_seq (fun i =>
                                     of_real (signed_sum s (fun j : Fin m => loss i (y (fin_to_nat j))))))).

  Lemma loss_abs `{lem : ExcludedMiddle} `{ua : Univalence} (i : nat) (w : Z) : Rabs (loss i w) ≤ 1.
  Proof. exact (unit_abs _ (hloss i w)). Qed.

  Lemma sign_term_unit `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (s : Fin m -> Bool) (y : nat -> Z) (i : nat)
    : (0 ≤ Rmax 0 (signed_sum s (fun j => loss i (y (fin_to_nat j)))))
      * (Rmax 0 (signed_sum s (fun j => loss i (y (fin_to_nat j)))) ≤ INR m).
  Proof.
    split; [exact (Rmax_l _ _) |].
    exact (Rmax_lub _ _ _ (INR_nonneg m) (signed_sum_le_count m s (fun k => loss i (y k)) (fun k => loss_abs i _))).
  Qed.

  Lemma sign_sup_max0 `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (s : Fin m -> Bool) (y : nat -> Z)
    : sign_sup m s y
      = to_real (sup_seq (fun i => of_real (Rmax 0 (signed_sum s (fun j => loss i (y (fin_to_nat j))))))).
  Proof. apply ap, ap, path_forall. intros i. exact (of_real_max0 _)^. Qed.

  Lemma sign_term_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (s : Fin m -> Bool) (y : nat -> Z) (i : nat)
    : Rmax 0 (signed_sum s (fun j => loss i (y (fin_to_nat j)))) ≤ sign_sup m s y.
  Proof.
    rewrite sign_sup_max0.
    exact (to_real_sup_ub (fun i => Rmax 0 (signed_sum s (fun j => loss i (y (fin_to_nat j))))) (INR m)
             (fun i => fst (sign_term_unit m s y i)) (fun i => snd (sign_term_unit m s y i)) i).
  Qed.

  Lemma sign_sup_unit `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (s : Fin m -> Bool) (y : nat -> Z)
    : (0 ≤ sign_sup m s y) * (sign_sup m s y ≤ INR m).
  Proof.
    split; [exact (to_real_nonneg _) |]. rewrite sign_sup_max0.
    exact (to_real_sup_le _ _ (INR_nonneg m) (fun i => snd (sign_term_unit m s y i))).
  Qed.

  Lemma seq_rad_unit `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (hm : (0 < m)%nat) (y : nat -> Z) : (0 ≤ seq_rad m y) * (seq_rad m y ≤ 1).
  Proof.
    pose proof (INR_pos m hm) as pm. unfold seq_rad, rad_count. split.
    - exact (Rmult_le_pos _ _ (expect_nonneg (sign_space m) _ (fun s => fst (sign_sup_unit m s y)))
               (Rlt_le_incl _ _ (Rinv_pos _ pm))).
    - refine (Rle_trans _ (INR m * / INR m) _ _ _).
      + refine (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ pm)) _).
        refine (Rle_trans _ _ _ (expect_le (sign_space m) _ (fun _ => INR m) (fun s => snd (sign_sup_unit m s y))) _).
        rewrite expect_const. exact (Rle_refl _).
      + assert (e : INR m * / INR m = 1) by (cfield_paths; repeat split; positivity).
        rewrite e. exact (Rle_refl _).
  Qed.

  (** The complexity reads only the first [m] places. *)
  Lemma seq_rad_agree `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (y y' : nat -> Z) (h : forall k, (k < m)%nat -> y k = y' k)
    : seq_rad m y = seq_rad m y'.
  Proof.
    unfold seq_rad. apply (ap (rad_count m)). apply path_forall. intros i. apply path_forall. intros j.
    exact (ap (loss i) (h _ (is_bounded_fin_to_nat j))).
  Qed.

  Global Instance measurable_seq_rad `{lem : ExcludedMiddle} `{ua : Univalence}
      (mloss : forall i, IsMeasurableMap (loss i)) (m : nat) : IsMeasurableMap (seq_rad m).
  Proof.
    unfold seq_rad, rad_count, expect.
    assert (ms : forall (s : Fin m -> Bool) (i : nat),
               IsMeasurableMap (fun y : nat -> Z => signed_sum s (fun j => loss i (y (fin_to_nat j))))).
    { intros s i. unfold signed_sum.
      refine (measurable_sum_fin_real m (fun j y => rsign (s j) * loss i (y (fin_to_nat j))) _).
      intros j. pose proof (measurable_loss_seq loss mloss i (fin_to_nat j)). exact _. }
    assert (mt : forall s : Fin m -> Bool, IsMeasurableMap (fun y : nat -> Z => sign_sup m s y)).
    { intros s.
      pose proof (measurable_sup_seq (fun i y => of_real (signed_sum s (fun j => loss i (y (fin_to_nat j)))))
                    (fun i => _)).
      exact _. }
    pose proof (measurable_fsum_sign m (fun s y => sign_sup m s y * fp_mass (sign_space m) s) (fun s => _)).
    exact _.
  Qed.

  (** * 3. The signed gap and the two blocks *)

  (** At one sign vector, the one-sided signed gap is at most the
      first block's supremum plus the ghost block's at the flipped signs. *)
  Lemma signed_gap_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (hm : (0 < m)%nat) (t : Fin m -> Bool) (y : nat -> Z)
    : seq_signed loss (fun a => Rmax 0 a) m t y
      ≤ (sign_sup m t y + sign_sup m (sign_flip t) (fun k => y (m + k)%nat)) / INR m.
  Proof.
    pose proof (INR_pos m hm) as pm. pose proof (Rlt_le_incl _ _ (Rinv_pos _ pm)) as pi.
    unfold seq_signed.
    refine (to_real_sup_le _ _ _ _).
    - exact (Rmult_le_pos _ _ (Rplus_le_0_compat _ _ (fst (sign_sup_unit m t y))
                                 (fst (sign_sup_unit m (sign_flip t) (fun k => y (m + k)%nat)))) pi).
    - intros i.
      set (a := fun j : Fin m => loss i (y (fin_to_nat j))).
      set (b := fun j : Fin m => loss i (y (m + fin_to_nat j)%nat)).
      assert (e : signed_sum t (fun j => a j - b j) = signed_sum t a + signed_sum (sign_flip t) b).
      { rewrite (signed_sum_plus t a (fun j => - b j)), (signed_sum_neg t b). reflexivity. }
      pose proof (sign_term_le m t y i) as hua.
      pose proof (sign_term_le m (sign_flip t) (fun k => y (m + k)%nat) i) as ub.
      change (Rmax 0 (signed_sum t (fun j => a j - b j) / INR m)
              ≤ (sign_sup m t y + sign_sup m (sign_flip t) (fun k => y (m + k)%nat)) / INR m).
      rewrite e. apply Rmax_lub.
      + exact (Rmult_le_pos _ _ (Rplus_le_0_compat _ _ (fst (sign_sup_unit m t y))
                                   (fst (sign_sup_unit m (sign_flip t) (fun k => y (m + k)%nat)))) pi).
      + refine (Rmult_le_compat_r _ _ _ pi _).
        pose proof (Rmax_r 0 (signed_sum t a)). pose proof (Rmax_r 0 (signed_sum (sign_flip t) b)).
        change (Rmax 0 (signed_sum t a) ≤ sign_sup m t y) in hua.
        change (Rmax 0 (signed_sum (sign_flip t) b) ≤ sign_sup m (sign_flip t) (fun k => y (m + k)%nat)) in ub.
        linarith.
  Qed.

  (** The sign average of the one-sided signed gap is at most the
      complexity of the first block plus that of the ghost block. *)
  Theorem sign_average_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (hm : (0 < m)%nat) (y : nat -> Z)
    : expect (sign_space m) (fun t => seq_signed loss (fun a => Rmax 0 a) m t y)
      ≤ seq_rad m y + seq_rad m (fun k => y (m + k)%nat).
  Proof.
    refine (Rle_trans _ _ _ (expect_le (sign_space m) _ _ (fun t => signed_gap_le m hm t y)) _).
    set (U := fun t : Fin m -> Bool => sign_sup m t y).
    set (V := fun t : Fin m -> Bool => sign_sup m t (fun k => y (m + k)%nat)).
    refine (Rle_trans _ (/ INR m * (expect (sign_space m) U + expect (sign_space m) (fun t => V (sign_flip t))))
              _ _ _).
    - rewrite <- (expect_plus (sign_space m) U (fun t => V (sign_flip t))), <- expect_scal.
      apply Rle_of_eq. apply ap, path_forall. intros t. unfold U, V. cring_paths.
    - rewrite (expect_sign_flip V). apply Rle_of_eq. unfold seq_rad, rad_count.
      change (/ INR m * (expect (sign_space m) U + expect (sign_space m) V)
              = expect (sign_space m) U * / INR m + expect (sign_space m) V * / INR m).
      cring_paths.
  Qed.

End Complexity.

(** * 4. Lemma 26.2 and Theorem 26.5 *)

Section Bound.

  Context `{HasTrChoice 0 nat} {X Z : Type} `{IsSigmaAlgebra X} `{IsSigmaAlgebra Z}
    (P : (X -> HProp) -> R) (z : nat -> X -> Z) (mz : forall k, IsMeasurableMap (z k))
    (hi : IndependentSeq P z) (hl : IdenticalLaws P z) (loss : nat -> Z -> R)
    (hloss : forall i w, (0 ≤ loss i w) * (loss i w ≤ 1)) (m : nat) (hm : (0 < m)%nat).

  Local Notation mu := (pmeasure P).
  #[local] Instance ismeasure_rad `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      : IsMeasure mu := ismeasure_pmeasure (X := X) P.
  #[local] Instance issigmaalgebra_seq_bound `{ua : Univalence}
      : @IsSigmaAlgebra (nat -> Z) measurable_seq
    := issigmaalgebra_generated _.
  #[local] Instance measurable_seq_rad_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (mloss : forall i, IsMeasurableMap (loss i))
      : IsMeasurableMap (seq_rad loss m) := measurable_seq_rad loss mloss m.

  (** The representativeness of a sample's first [m] points. *)
  Local Notation rep := (rep_of loss (risk P z loss) m).

  (** [R(ℓ ∘ H ∘ S)] for the sample [S] of the first [m] points. *)
  Definition emp_rad `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : X) : R := seq_rad loss m (fun k => z k x).

  Example emp_rad_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : X) : emp_rad x = rad_count m (fun i j => loss i (z (fin_to_nat j) x)) := idpath.

  Global Instance measurable_emp_rad `{lem : ExcludedMiddle} `{ua : Univalence}
      (mloss : forall i, IsMeasurableMap (loss i)) : IsMeasurableMap emp_rad.
  Proof.
    pose proof (measurable_into_seq (fun x k => z k x) mz).
    exact (measurable_compose (fun x k => z k x) (seq_rad loss m)).
  Qed.

  Lemma emp_rad_unit `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : X) : (0 ≤ emp_rad x) * (emp_rad x ≤ 1).
  Proof. exact (seq_rad_unit loss hloss m hm _). Qed.

  (** The ghost block has the first block's expected complexity. *)
  Lemma expectation_ghost_rad `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (mloss : forall i, IsMeasurableMap (loss i))
    : expectation P (fun x => seq_rad loss m (fun k => z (m + k)%nat x)) = expectation P emp_rad.
  Proof.
    refine (_ @ exchange P z mz hi hl m (fun _ => true) (seq_rad loss m) _).
    apply ap, path_forall. intros x. apply seq_rad_agree. intros k lk.
    rewrite (swap_halves_lo m (fun _ => true) k lk). reflexivity.
  Qed.

  (** Lemma 26.2: [E Rep ≤ 2 E R(ℓ ∘ H ∘ S)]. *)
  Theorem rademacher_symmetrisation `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (mloss : forall i, IsMeasurableMap (loss i))
      : expectation P (fun x => rep (fun k => z k x)) ≤ 2 * expectation P emp_rad.
  Proof.
    refine (Rle_trans _ _ _ (rep_signed P z mz hi hl loss hloss m hm mloss) _).
    set (ghost := fun x => seq_rad loss m (fun k => z (m + k)%nat x)).
    assert (mg : IsMeasurableMap ghost).
    { pose proof (measurable_into_seq (fun x k => z (m + k)%nat x) (fun k => mz _)).
      exact (measurable_compose (fun x k => z (m + k)%nat x) (seq_rad loss m)). }
    set (A := fun x => expect (sign_space m) (fun t => signed_dev z loss (fun a => Rmax 0 a) m t x)).
    assert (mA : IsMeasurableMap A).
    { unfold A, expect.
      pose proof (fun t => measurable_signed_dev z mz loss (fun a => Rmax 0 a) m hm mloss measurable_max0 t).
      exact (measurable_fsum_sign m (fun t x => signed_dev z loss (fun a => Rmax 0 a) m t x
                                                * fp_mass (sign_space m) t) (fun t => _)). }
    assert (bA : forall x, Rabs (A x) ≤ 1).
    { intros x. pose proof (fun t => signed_dev_unit z loss hloss (fun a => Rmax 0 a) m hm max0_unit t x) as b.
      apply unit_abs. split.
      - exact (expect_nonneg (sign_space m) _ (fun t => fst (b t))).
      - refine (Rle_trans _ _ _ (expect_le (sign_space m) _ (fun _ => 1) (fun t => snd (b t))) _).
        rewrite expect_const. exact (Rle_refl _). }
    pose proof (integrable_bounded P A 1 bA).
    pose proof (integrable_bounded P emp_rad 1 (fun x => unit_abs _ (emp_rad_unit x))).
    pose proof (integrable_bounded P ghost 1 (fun x => unit_abs _ (seq_rad_unit loss hloss m hm _))).
    refine (Rle_trans _ (expectation P (fun x => emp_rad x + ghost x)) _ (expectation_mono P _ _ _) _).
    - intros x. exact (sign_average_le loss hloss m hm (fun k => z k x)).
    - rewrite (expectation_plus P emp_rad ghost), (expectation_ghost_rad mloss). apply Rle_of_eq. cring_paths.
  Qed.

  (** Theorem 26.5 for [c = 1], in tail form:
      [P (Rep ≥ 2 E R(ℓ ∘ H ∘ S) + t) ≤ e^{-2 m t²}]. *)
  Theorem rademacher_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (mloss : forall i, IsMeasurableMap (loss i)) (t : R) (ht : 0 ≤ t)
    : P (ge_event (fun x => rep (fun k => z k x)) (2 * expectation P emp_rad + t))
      ≤ exp (- (2 * (INR m * (t * t)))).
  Proof.
    pose proof (measurable_rep_of loss mloss (risk P z loss) m).
    pose proof (measurable_into_seq (fun x k => z k x) mz).
    assert (mf : IsMeasurableMap (fun x => rep (fun k => z k x)))
      by exact (measurable_compose (fun x k => z k x) rep).
    assert (md : IsMeasurableMap (deviation P z rep)) by (unfold deviation, sample; exact _).
    refine (Rle_trans _ _ _ _ (rep_concentration P z mz hi loss mloss hloss m hm t ht)).
    refine (measure_mono P _ _ (measurable_ge_event _ _) (measurable_ge_event _ _) _).
    intros x h. pose proof (rademacher_symmetrisation mloss) as s.
    change (2 * expectation P emp_rad + t ≤ rep (fun k => z k x)) in h.
    change (t ≤ rep (fun k => z k x) + - expectation P (fun w => rep (fun k => z k w))).
    linarith.
  Qed.

End Bound.
