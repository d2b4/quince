(** Random signs in the ghost gap, the second step of the proofs of
    Theorem 6.11 and Lemma 26.2 of Shalev-Shwartz and Ben-David. For
    losses [loss i] in [[0, 1]] and an outer function [φ] taking
    [[-1, 1]] into [[0, 1]] ([|·|] for Theorem 6.11, [max (0, ·)] for
    Lemma 26.2), swapping the points [z k] and [z (m + k)] for the
    [k < m] that a sign vector [t] picks leaves the law of the sample
    unchanged (SampleSwap), and turns the ghost gap
    [sup_i φ(L_{S'}(h_i) - L_S(h_i))] into its signed form
    [sup_i φ(Σ_k σ_k (ℓ_i(z k) - ℓ_i(z (m + k))) / m)] ([swap_gap]).
    GhostSignAverage averages over the uniform signs.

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
