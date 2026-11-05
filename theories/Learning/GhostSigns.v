(** Random signs in the ghost gap, the second step of the proofs of
    Theorem 6.11 and Lemma 26.2 of Shalev-Shwartz and Ben-David. For
    losses [loss i] in [[0, 1]] and an outer function [φ] taking
    [[-1, 1]] into [[0, 1]] ([|·|] for Theorem 6.11, [max (0, ·)] for
    Lemma 26.2), swapping the points [z k] and [z (m + k)] for the
    [k < m] that a sign vector [t] picks leaves the law of the sample
    unchanged (SampleSwap), and turns the ghost gap
    [sup_i φ(L_{S'}(h_i) - L_S(h_i))] into its signed form
    [sup_i φ(Σ_k σ_k (ℓ_i(z k) - ℓ_i(z (m + k))) / m)] ([swap_gap]).
    Averaging over the uniform signs gives
    [E sup_i φ(L_{S'}(h_i) - L_S(h_i)) = E E_σ sup_i φ(Σ_k σ_k (...) / m)]
    ([ghost_signed]).

    The ghost gap is read as a function [seq_gap] of the whole sample
    sequence, measurable for the σ-algebra of sequences, which is what
    [exchange] takes. Its empirical risks [seq_risk] lie in [[0, 1]]
    and move by at most [1/m] when one point changes ([seq_risk_close]).

    Original; Shalev-Shwartz and Ben-David, *Understanding Machine
    Learning* (2014), authors' online copy, proof of Theorem 6.11,
    pp. 76-77, for the statement.

    Contents:
    1. The ghost gap of a sequence
    2. Signs on the first [m] places
    3. The swapped gap is the signed gap
    4. Expectation and a sum over signs
    5. The sign average

    Layer: Learning.
    Dependencies: Symmetrisation, SignAverage, FiniteAgnostic; Probability
    SampleSwap, Independence, IndependentSample, Expectation, FiniteSpace,
    LebesgueExpectation, ProbabilityMeasure; Measure SequenceSigma,
    MeasurableExtended, IntegrableFinite, ExtendedSup, ExtendedSeries,
    IntegralScaling, IndicatorReal, Integrable, MeasurableReal, Measure,
    MeasurableMap, Borel, SigmaGenerated, SigmaAlgebra; Combinatorics
    ListSum, FiniteTypes, FiniteClosure, FiniteSum, FiniteSumTypes,
    FiniteSumRing; Reals Axioms, Derived, Ring, Order, Inequalities, Abs,
    AbsTriangle; Numbers Linarith; Hierarchy Operations, Notations,
    HPropLattice, Subsets, RangeSum, FinSets, FinNat, Projective; HoTT
    Basics, Types, Truncations, ExcludedMiddle, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets RangeSum FinSets FinNat
  Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum FiniteTypes FiniteClosure FiniteSum FiniteSumTypes
  FiniteSumRing.
From Quince.Measure Require Import SigmaAlgebra SigmaGenerated MeasurableMap Borel Measure
  MeasurableReal Integrable IndicatorReal ExtendedSeries IntegralScaling IntegrableFinite ExtendedSup
  MeasurableExtended SequenceSigma.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation FiniteSpace Expectation
  Independence IndependentSample SampleSwap.
From Quince.Learning Require Import FiniteAgnostic SignAverage Symmetrisation.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance measurable_ennreal.

(** Sums that agree below [n]. *)
Lemma sum_range_congr_lt (f g : nat -> R) (n : nat) (h : forall k, (k < n)%nat -> f k = g k)
  : sum_range f n = sum_range g n.
Proof.
  induction n as [| n IH]; [reflexivity |]. cbn.
  rewrite (IH (fun k l => h k (leq_succ_r l))), (h n (leq_refl _)). reflexivity.
Qed.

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

Section Signs.

  Context `{Univalence} `{ExcludedMiddle} {Z : Type} `{IsSigmaAlgebra Z}
    (loss : nat -> Z -> R) (mloss : forall i, IsMeasurableMap (loss i))
    (hloss : forall i w, (0 ≤ loss i w) * (loss i w ≤ 1))
    (phi : R -> R) (mphi : IsMeasurableMap phi)
    (hphi : forall a, Rabs a ≤ 1 -> (0 ≤ phi a) * (phi a ≤ 1)).

  #[local] Existing Instance measurable_seq.
  #[local] Instance issigmaalgebra_seq_z : @IsSigmaAlgebra (nat -> Z) measurable_seq
    := issigmaalgebra_generated _.

  (** * 1. The ghost gap of a sequence *)

  (** The empirical risk of [h_i] on the places [0, ..., m - 1] of [y]. *)
  Definition seq_risk (i m : nat) (y : nat -> Z) : R := sum_range (fun k => loss i (y k)) m / INR m.

  (** [sup_i φ(L_{S'}(h_i) - L_S(h_i))] for the sample [y]: with [φ = |·|]
      the ghost gap of Theorem 6.11, with [φ = max (0, ·)] the one-sided
      gap of Lemma 26.2. *)
  Definition seq_gap (m : nat) (y : nat -> Z) : R
    := to_real (sup_seq (fun i => of_real (phi (seq_risk i m (fun k => y (m + k)%nat) - seq_risk i m y)))).

  Example seq_risk_one (i : nat) (y : nat -> Z) : seq_risk i 1 y = (0 + loss i (y 0%nat)) / INR 1
    := idpath.

  Lemma seq_risk_nonneg (i m : nat) (y : nat -> Z) : 0 ≤ seq_risk i m y.
  Proof.
    unfold seq_risk. destruct m as [| m].
    - change ((0 : R) ≤ 0 / INR 0). assert (e : (0 : R) / INR 0 = 0) by ring_paths.
      rewrite e. exact (Rle_refl _).
    - exact (Rmult_le_pos _ _ (sum_range_nonneg _ (S m) (fun k _ => fst (hloss i (y k))))
               (Rlt_le_incl _ _ (Rinv_pos _ (INR_pos (S m) (leq_succ (leq_zero_l m)))))).
  Qed.

  Section Close.

    Context (m : nat) (hm : (0 < m)%nat) (y y' : nat -> Z) (k : nat)
      (agree : forall j, j <> k -> y j = y' j).

    (** Changing the [k]-th point moves an empirical risk by at most [1/m]. *)
    Lemma seq_risk_close (i : nat) : seq_risk i m y' ≤ seq_risk i m y + / INR m.
    Proof.
      pose proof (INR_pos m hm) as pm.
      assert (hk : loss i (y' k) ≤ loss i (y k) + 1).
      { destruct (hloss i (y' k)), (hloss i (y k)). linarith. }
      pose proof (fst (sum_range_one_place (fun j => loss i (y' j)) (fun j => loss i (y j)) k
                         (fun j q => ap (loss i) (agree j q)^) hk m)) as s.
      unfold seq_risk.
      assert (e : (sum_range (fun j => loss i (y j)) m + 1) / INR m
                  = sum_range (fun j => loss i (y j)) m / INR m + / INR m).
      { field_paths. exact (Rlt_Req_neq' _ pm). }
      rewrite <- e. exact (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ pm)) s).
    Qed.

  End Close.

  Lemma measurable_loss_seq (i k : nat) : IsMeasurableMap (fun y : nat -> Z => loss i (y k)).
  Proof. intros U mU. exact (measurable_coord k _ (mloss i U mU)). Qed.

  Lemma measurable_seq_risk (i m : nat) (sh : nat -> nat)
    : IsMeasurableMap (fun y : nat -> Z => seq_risk i m (fun k => y (sh k))).
  Proof.
    unfold seq_risk. pose proof (measurable_sum_range _ (fun k => measurable_loss_seq i (sh k)) m).
    exact _.
  Qed.

  Global Instance measurable_seq_gap (m : nat) : IsMeasurableMap (seq_gap m).
  Proof.
    unfold seq_gap.
    pose proof (fun i => measurable_seq_risk i m (fun k => (m + k)%nat)).
    pose proof (fun i => measurable_seq_risk i m idmap).
    assert (md : forall i, IsMeasurableMap (fun y : nat -> Z => phi (seq_risk i m (fun k => y (m + k)%nat)
                                                                - seq_risk i m y))).
    { intros i. exact (measurable_compose (fun y : nat -> Z => seq_risk i m (fun k => y (m + k)%nat)
                                                         - seq_risk i m y) phi). }
    pose proof (measurable_sup_seq (fun i y => of_real (phi (seq_risk i m (fun k => y (m + k)%nat)
                                                           - seq_risk i m y))) (fun i => _)).
    exact _.
  Qed.

  Lemma seq_gap_unit (m : nat) (hm : (0 < m)%nat) (y : nat -> Z) : (0 ≤ seq_gap m y) * (seq_gap m y ≤ 1).
  Proof.
    split; [exact (to_real_nonneg _) |].
    refine (to_real_sup_le _ 1 (Rlt_le_incl _ _ Rlt_0_1) _). intros i.
    destruct (average_unit (fun k => loss i (y (m + k)%nat)) (fun k => hloss i _) m hm) as [a0 a1].
    destruct (average_unit (fun k => loss i (y k)) (fun k => hloss i _) m hm) as [b0 b1].
    apply hphi. unfold seq_risk. apply Rabs_le; linarith.
  Qed.

  (** * 2. Signs on the first [m] places *)

  (** The signs [t] on the places below [m], and [false] above. *)
  Definition sign_seq {m : nat} (t : Fin m -> Bool) (k : nat) : Bool
    := match dec (k < m)%nat with
       | inl l => t (finnat_to_fin (k; l))
       | inr _ => false
       end.

  Example sign_seq_out (t : Fin 2 -> Bool) : sign_seq t 5 = false := idpath.

  Lemma sign_seq_at {m : nat} (t : Fin m -> Bool) (j : Fin m) : sign_seq t (fin_to_nat j) = t j.
  Proof.
    unfold sign_seq. destruct (dec (fin_to_nat j < m)%nat) as [l | n].
    - apply ap. refine (_ @ path_fin_to_finnat_to_fin j). apply ap. apply path_sigma_hprop. reflexivity.
    - elim (n (is_bounded_fin_to_nat j)).
  Qed.

  (** The gap with random signs, [sup_i φ(Σ_k σ_k (ℓ_i(y k) - ℓ_i(y (m + k))) / m)]. *)
  Definition seq_signed (m : nat) (t : Fin m -> Bool) (y : nat -> Z) : R
    := to_real (sup_seq (fun i => of_real (phi (signed_sum t
         (fun j => loss i (y (fin_to_nat j)) - loss i (y (m + fin_to_nat j)%nat)) / INR m)))).

  Example seq_signed_at (m : nat) (t : Fin m -> Bool) (y : nat -> Z)
    : seq_signed m t y = to_real (sup_seq (fun i => of_real (phi (signed_sum t
         (fun j => loss i (y (fin_to_nat j)) - loss i (y (m + fin_to_nat j)%nat)) / INR m))))
    := idpath.

  (** * 3. The swapped gap is the signed gap *)

  Lemma signed_sum_range (m : nat) (t : Fin m -> Bool) (d : nat -> R)
    : signed_sum t (fun j => d (fin_to_nat j)) = sum_range (fun k => rsign (sign_seq t k) * d k) m.
  Proof.
    unfold signed_sum. refine (_ @ sum_fin_range (fun k => rsign (sign_seq t k) * d k) m).
    apply sum_fin_ext. intros j. rewrite (sign_seq_at t j). reflexivity.
  Qed.

  Theorem swap_gap (m : nat) (hm : (0 < m)%nat) (t : Fin m -> Bool) (y : nat -> Z)
    : seq_gap m (fun k => y (swap_halves m (sign_seq t) k)) = seq_signed m t y.
  Proof.
    unfold seq_gap, seq_signed. apply ap, ap, path_forall. intros i. apply ap, ap.
    set (s := sign_seq t).
    set (d := fun k => loss i (y k) - loss i (y (m + k)%nat)).
    rewrite (signed_sum_range m t d).
    assert (e : sum_range (fun k => loss i (y (swap_halves m s (m + k)%nat))) m
                - sum_range (fun k => loss i (y (swap_halves m s k))) m
                = sum_range (fun k => rsign (s k) * d k) m).
    { rewrite <- sum_range_minus. apply sum_range_congr_lt. intros k lk.
      rewrite (swap_halves_lo m s k lk).
      assert (nk : ~ (m + k < m)%nat) by exact (not_lt_add m k).
      assert (lk' : (m + k < m + m)%nat) by exact (nat_add_l_strictly_monotone m lk).
      rewrite (swap_halves_hi m s (m + k) nk lk').
      assert (q : (m + k - m)%nat = k) by exact (nat_add_sub_cancel_l k m).
      rewrite q. unfold d. destruct (s k); cbn; ring_paths. }
    unfold seq_risk. rewrite <- e. ring_paths.
  Qed.

End Signs.

Section Average.

  Context `{Univalence} `{Funext} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X Z : Type} `{IsSigmaAlgebra X}
    `{IsSigmaAlgebra Z} (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (z : nat -> X -> Z) (mz : forall k, IsMeasurableMap (z k))
    (hi : IndependentSeq P z) (hl : IdenticalLaws P z)
    (loss : nat -> Z -> R) (mloss : forall i, IsMeasurableMap (loss i))
    (hloss : forall i w, (0 ≤ loss i w) * (loss i w ≤ 1))
    (phi : R -> R) (mphi : IsMeasurableMap phi)
    (hphi : forall a, Rabs a ≤ 1 -> (0 ≤ phi a) * (phi a ≤ 1)).

  #[local] Existing Instance measurable_seq.
  #[local] Instance issigmaalgebra_seq_x : @IsSigmaAlgebra (nat -> Z) measurable_seq
    := issigmaalgebra_generated _.

  Local Notation mu := (pmeasure P).
  #[local] Instance ismeasure_avg : IsMeasure mu := @ismeasure_pmeasure X _ _ P _.

  (** [ghost_dev] is the ghost gap of the sample read through [|·|]. *)
  Example ghost_dev_seq (m : nat) (x : X) : ghost_dev z loss m x = seq_gap loss Rabs m (fun k => z k x)
    := idpath.

  (** [sup_i φ(Σ_k σ_k (ℓ_i(z k) - ℓ_i(z (m + k))) / m)] at the signs [t]. *)
  Definition signed_dev (m : nat) (t : Fin m -> Bool) (x : X) : R := seq_signed loss phi m t (fun k => z k x).

  Example signed_dev_seq (m : nat) (t : Fin m -> Bool) (x : X)
    : signed_dev m t x = seq_signed loss phi m t (fun k => z k x)
    := idpath.

  Lemma measurable_swapped_gap (m : nat) (s : nat -> Bool)
    : IsMeasurableMap (fun x => seq_gap loss phi m (fun k => z (swap_halves m s k) x)).
  Proof.
    pose proof (measurable_into_seq (fun x k => z (swap_halves m s k) x) (fun k => mz _)).
    pose proof (measurable_seq_gap loss mloss phi mphi m).
    exact (measurable_compose (fun x k => z (swap_halves m s k) x) (seq_gap loss phi m)).
  Qed.

  Section Size.

    Context (m : nat) (hm : (0 < m)%nat).

    Lemma signed_dev_swap (t : Fin m -> Bool) (x : X)
      : signed_dev m t x = seq_gap loss phi m (fun k => z (swap_halves m (sign_seq t) k) x).
    Proof. exact (swap_gap loss phi m hm t (fun k => z k x))^. Qed.

    #[local] Instance measurable_signed_dev (t : Fin m -> Bool) : IsMeasurableMap (signed_dev m t).
    Proof.
      exact (transport IsMeasurableMap (path_forall _ _ (fun x => (signed_dev_swap t x)^))
               (measurable_swapped_gap m (sign_seq t))).
    Qed.

    Lemma signed_dev_unit (t : Fin m -> Bool) (x : X) : (0 ≤ signed_dev m t x) * (signed_dev m t x ≤ 1).
    Proof. rewrite signed_dev_swap. exact (seq_gap_unit loss hloss phi hphi m hm _). Qed.

    (** For each choice of signs, the signed gap has the expectation of the ghost gap. *)
    Lemma expectation_signed (t : Fin m -> Bool)
      : expectation P (signed_dev m t) = expectation P (fun x => seq_gap loss phi m (fun k => z k x)).
    Proof.
      refine (_ @ exchange P z mz hi hl m (sign_seq t) (seq_gap loss phi m)
                    (measurable_seq_gap loss mloss phi mphi m)).
      apply ap, path_forall. exact (signed_dev_swap t).
    Qed.

  End Size.

  (** * 4. Expectation and a sum over signs *)

  Lemma expectation_fsum_sign (m : nat) (f : (Fin m -> Bool) -> X -> R)
    (hf : forall t, IsIntegrable mu (f t))
    : expectation P (fun x => fsum (fun t => f t x)) = fsum (fun t => expectation P (f t)).
  Proof.
    induction m as [| m IH].
    - rewrite (fsum_contr (fun t => expectation P (f t))). apply ap, path_forall. intros x. exact (fsum_contr _).
    - rewrite (fsum_sign_succ m (fun t => expectation P (f t))).
      transitivity (expectation P (fun x => fsum (fun t : Fin m -> Bool
                                                 => f (sign_ext t true) x + f (sign_ext t false) x))).
      + apply ap, path_forall. intros x. exact (fsum_sign_succ m (fun t => f t x)).
      + assert (hf' : forall t : Fin m -> Bool,
                   IsIntegrable mu (fun x => f (sign_ext t true) x + f (sign_ext t false) x)).
        { intros t. pose proof (hf (sign_ext t true)). pose proof (hf (sign_ext t false)). exact _. }
        rewrite (IH (fun t x => f (sign_ext t true) x + f (sign_ext t false) x) hf').
        apply fsum_ext. intros t. pose proof (hf (sign_ext t true)). pose proof (hf (sign_ext t false)).
        exact (expectation_plus P _ _).
  Qed.

  (** * 5. The sign average *)

  (** The ghost gap and its average over random signs have one
      expectation (the step from (6.5) to the signed sums, p. 77). *)
  Theorem ghost_signed (m : nat) (hm : (0 < m)%nat)
    : expectation P (fun x => seq_gap loss phi m (fun k => z k x))
      = expectation P (fun x => expect (sign_space m) (fun t => signed_dev m t x)).
  Proof.
    pose proof (fun t => measurable_signed_dev m hm t) as ms.
    assert (hf : forall t : Fin m -> Bool, IsIntegrable mu (fun x => signed_dev m t x * sign_mass m)).
    { intros t. pose proof (ms t).
      refine (integrable_bounded P _ (sign_mass m) _). intros x. rewrite Rabs_mult.
      rewrite (Rabs_pos_eq _ (sign_mass_nonneg m)), (Rabs_pos_eq _ (fst (signed_dev_unit m hm t x))).
      pose proof (sign_mass_nonneg m). destruct (signed_dev_unit m hm t x) as [a0 a1].
      refine (Rle_trans _ (1 * sign_mass m) _ (Rmult_le_compat_r _ _ _ (sign_mass_nonneg m) a1) _).
      rewrite Rmult_1_l. exact (Rle_refl _). }
    unfold expect. rewrite (expectation_fsum_sign m (fun t x => signed_dev m t x * sign_mass m) hf).
    transitivity (fsum (fun _ : Fin m -> Bool
                        => expectation P (fun x => seq_gap loss phi m (fun k => z k x)) * sign_mass m)).
    - rewrite <- fsum_mult_l, sign_mass_sum. ring_paths.
    - apply fsum_ext. intros t. pose proof (ms t).
      rewrite <- (expectation_signed m hm t).
      transitivity (expectation P (fun x => sign_mass m * signed_dev m t x)).
      + rewrite (expectation_scal P (sign_mass m) (signed_dev m t)). apply Rmult_comm.
      + apply ap, path_forall. intros x. apply Rmult_comm.
  Qed.

End Average.
