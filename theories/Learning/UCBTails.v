(** The tails behind UCB's good event, and the expected count (7.9).
    Arm [i]'s rewards are a sequence [X_{i 1}, X_{i 2}, …] of
    independent random variables, each [1]-sub-Gaussian about the
    arm's mean [μ_i]. The mean of its first [s] rewards, less [μ_i], is
    sub-Gaussian with proxy [1/s]; so an index falls to its arm's mean
    with probability at most [δ], and arm [i]'s index at count [u]
    reaches [μ_*] with probability at most [e^{-u ε² / 2}] when
    [√(2 ln (1/δ) / u) ≤ Δ_i - ε], [ε ≥ 0]. Then, for [n ≥ 1] and
    [u ≥ 1], [E T_i(n) ≤ u + n (n δ + e^{-u ε² / 2})].

    Original, following Lattimore and Szepesvári, Bandit Algorithms
    (Cambridge University Press, 2020), authors' free online edition:
    Theorem 7.1 and its proof, pp. 105-107 (read on the rendered pages),
    with Corollary 5.5, p. 78. As in the book, [T_i(n) ≤ u] on the good
    event [G_i] ([UCB.ucb_good_event]) and [T_i(n) ≤ n] always, so
    [E T_i(n) ≤ u + n P(G_iᶜ)] (7.5); [G_iᶜ] is covered by the union over
    the best arm's counts [1 ≤ s ≤ n] and one tail of arm [i]'s mean
    (7.6)-(7.7), and (7.8) bounds that tail. [ε] stands for the book's
    [c Δ_i]. Each arm's rewards are one independent sequence; the arms
    need not be independent of each other.

    Contents:
    3. The tails of an arm's mean
    4. The expected count (7.9)

    Layer: Learning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets RangeSum Operations Notations
  Subsets CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Archimedean Sum Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Ln Sqrt.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal Integrable
  MeasureMonotone IndicatorReal.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation MarkovIntegral
  Independence SubGaussian Hoeffding UnionBound.
From Quince.Learning Require Import UCB UCBCounts.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 3. The tails of an arm's mean *)

Section Bounds.

  (** Corollary 5.5: the mean of arm [j]'s first [s] rewards, less
      [μ_j], is sub-Gaussian with proxy [1 / s]. *)
  Lemma stack_mean_subgaussian `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (k : nat) (mu : Fin (S k) -> R)
      (rw : Fin (S k) -> nat -> X -> R) (mrw : forall i s, IsMeasurableMap (rw i s))
      (hind : forall i, IndependentRVSeq P (rw i))
      (hsg : forall i s, SubGaussian P (fun x => rw i s x - mu i) 1)
      (j : Fin (S k)) (s : nat) (hs : (0 < s)%nat)
    : SubGaussian P (fun x => stack_mean (table k rw x) j s - mu j) (/ INR s).
  Proof.
    assert (hS : 0 < INR s) by exact (INR_pos _ hs).
    pose proof (Rlt_neq _ hS) as hs0.
    set (g := fun u x => rw j u x - mu j).
    assert (mg : forall u, IsMeasurableMap (g u)).
    { intro u. unfold g. apply measurable_real_plus;
        [exact (mrw j u) | exact (measurable_real_const _)]. }
    assert (mh : forall u : nat, IsMeasurableMap (fun y : R => y - mu j)).
    { intro u. pose proof (issigmaalgebra_R (H := _)) as sR.
      apply measurable_real_plus; [exact measurable_idmap | exact (measurable_real_const _)]. }
    assert (ig : IndependentRVSeq P g)
      by exact (independent_seq_compose P (rw j) (hind j) (fun u y => y - mu j) mh).
    pose proof (subgaussian_scal P _ _ (/ INR s)
                  (subgaussian_sum P g mg ig (fun _ => 1) (fun u => hsg j u) s)) as h.
    assert (ef : (fun x => / INR s * sum_range (fun u => g u x) s)
                 = (fun x => stack_mean (table k rw x) j s - mu j)).
    { apply path_forall; intro x. unfold g, stack_mean, table.
      rewrite sum_range_minus_const, <- INR_of_nat. cfield_paths. exact hs0. }
    assert (ep : / INR s * / INR s * sum_range (fun _ : nat => 1) s = / INR s).
    { rewrite sum_range_const, <- INR_of_nat. cfield_paths. exact hs0. }
    rewrite ef, ep in h. exact h.
  Qed.

  (** (7.7), one count: the index of arm [j] after [s] plays is at most
      [μ_j] with probability at most [δ]. *)
  Lemma prob_index_low `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (k : nat) (mu : Fin (S k) -> R)
      (rw : Fin (S k) -> nat -> X -> R) (mrw : forall i s, IsMeasurableMap (rw i s))
      (hind : forall i, IndependentRVSeq P (rw i))
      (hsg : forall i s, SubGaussian P (fun x => rw i s x - mu i) 1)
      (delta : R) (hd : 0 < delta) (hd1 : delta ≤ 1)
    (j : Fin (S k)) (s : nat) (hs : (0 < s)%nat)
    : P (ge_event (fun x => mu j - ucb_index delta (table k rw x) j s) 0) ≤ delta.
  Proof.
    assert (hS : 0 < INR s) by exact (INR_pos _ hs).
    pose proof (Rlt_neq _ hS) as hs0.
    assert (hl : 0 ≤ ln (/ delta)).
    { rewrite (ln_Rinv _ hd). pose proof (ln_le_0 _ hd hd1). linarith. }
    set (r := sqrt (2 * ln (/ delta) / INR s)).
    assert (hq : 0 ≤ 2 * ln (/ delta) / INR s).
    { pose proof (Rinv_pos _ hS).
      apply Rmult_le_pos; [apply Rmult_le_pos; [linarith | exact hl] | linarith]. }
    set (D := fun x => - (stack_mean (table k rw x) j s - mu j)).
    assert (mD : IsMeasurableMap D).
    { unfold D, stack_mean, table.
      pose proof (measurable_sum_range (fun u x => rw j u x) (fun u => mrw j u) s).
      apply measurable_real_opp. apply measurable_real_plus; [| exact (measurable_real_const _)].
      apply measurable_real_mult; [assumption | exact (measurable_real_const _)]. }
    pose proof (subgaussian_tail P D (/ INR s) (Rinv_pos _ hS)
                  (subgaussian_opp P _ _ (stack_mean_subgaussian P k mu rw mrw hind hsg j s hs)) r (sqrt_pos _)) as ht.
    assert (sub : subset (ge_event (fun x => mu j - ucb_index delta (table k rw x) j s) 0)
                    (ge_event D r)).
    { intros x hx. rewrite ge_event_at in hx |- *. cbn in hx |- *. unfold D.
      unfold ucb_index in hx. unfold r. linarith. }
    pose proof (measurable_index k delta rw mrw j s) as mi.
    refine (Rle_trans _ _ _ (measure_mono P _ _ (measurable_ge_event _ _)
                               (measurable_ge_event D r) sub) _).
    refine (Rle_rewrite_r _ ht).
    unfold r. rewrite (sqrt_sqrt _ hq).
    assert (e : - (2 * ln (/ delta) / INR s) / (2 * / INR s) = - ln (/ delta)).
    { cfield_paths. split; [exact hs0 | exact (Rlt_neq _ Rlt_0_2)]. }
    rewrite e, exp_Ropp, (exp_ln _ (Rinv_pos _ hd)).
    cfield_paths. repeat split; positivity.
  Qed.

  (** The tail of arm [i]'s index at count [u], when
      [√(2 ln (1/δ) / u) ≤ Δ_i - ε]: (7.8) and the bound after it. *)
  Lemma prob_index_high `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (k : nat) (mu : Fin (S k) -> R)
      (rw : Fin (S k) -> nat -> X -> R) (mrw : forall i s, IsMeasurableMap (rw i s))
      (hind : forall i, IndependentRVSeq P (rw i))
      (hsg : forall i s, SubGaussian P (fun x => rw i s x - mu i) 1)
      (delta : R) (best i : Fin (S k)) (u : nat) (hu : (0 < u)%nat)
    (e : R) (he : 0 ≤ e) (hgap : sqrt (2 * ln (/ delta) / INR u) ≤ mu best - mu i - e)
    : P (ge_event (fun x => ucb_index delta (table k rw x) i u - mu best) 0)
      ≤ exp (- (e * e) / (2 * / INR u)).
  Proof.
    assert (hU : 0 < INR u) by exact (INR_pos _ hu).
    set (D := fun x => stack_mean (table k rw x) i u - mu i).
    assert (mD : IsMeasurableMap D).
    { unfold D, stack_mean, table.
      pose proof (measurable_sum_range (fun s x => rw i s x) (fun s => mrw i s) u).
      apply measurable_real_plus; [| exact (measurable_real_const _)].
      apply measurable_real_mult; [assumption | exact (measurable_real_const _)]. }
    pose proof (subgaussian_tail P D (/ INR u) (Rinv_pos _ hU)
                  (stack_mean_subgaussian P k mu rw mrw hind hsg i u hu) e he) as ht.
    assert (sub : subset (ge_event (fun x => ucb_index delta (table k rw x) i u - mu best) 0)
                    (ge_event D e)).
    { intros x hx. rewrite ge_event_at in hx |- *. cbn in hx |- *. unfold D.
      unfold ucb_index in hx. linarith. }
    pose proof (measurable_index k delta rw mrw i u) as mi.
    exact (Rle_trans _ _ _ (measure_mono P _ _ (measurable_ge_event _ _)
                              (measurable_ge_event D e) sub) ht).
  Qed.

  (** * 4. The expected count (7.9) *)

  (** (7.5)-(7.9): [E T_i(n) ≤ u + n (n δ + e^{-u ε² / 2})] when
      [√(2 ln (1/δ) / u) ≤ Δ_i - ε]. *)
  Theorem expect_count_le `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (k : nat) (mu : Fin (S k) -> R)
      (rw : Fin (S k) -> nat -> X -> R) (mrw : forall i s, IsMeasurableMap (rw i s))
      (hind : forall i, IndependentRVSeq P (rw i))
      (hsg : forall i s, SubGaussian P (fun x => rw i s x - mu i) 1)
      (delta : R) (hd : 0 < delta) (hd1 : delta ≤ 1)
    (best i : Fin (S k)) (n u : nat) (hn : (0 < n)%nat) (hu : (0 < u)%nat)
    (e : R) (he : 0 ≤ e) (hgap : sqrt (2 * ln (/ delta) / INR u) ≤ mu best - mu i - e)
    : expectation P (fun x => INR (ucb_counts delta (table k rw x) n i))
      ≤ INR u + INR n * (INR n * delta + exp (- (e * e) / (2 * / INR u))).
  Proof.
    destruct n as [| m]; [elim (lt_irrefl _ hn) |].
    (* (7.6): the best arm's index falls to [μ_*] at some count, or arm [i]'s rises to it. *)
    set (A := fun s => ge_event (fun x => mu best - ucb_index delta (table k rw x) best (S s)) 0).
    set (B := ge_event (fun x => ucb_index delta (table k rw x) i u - mu best) 0).
    assert (mA : forall s, is_measurable (A s)).
    { intro s. apply measurable_ge_event. pose proof (measurable_index k delta rw mrw best (S s)).
      apply measurable_real_plus;
        [exact (measurable_real_const _) | apply measurable_real_opp; assumption]. }
    assert (mB : is_measurable B).
    { apply measurable_ge_event. pose proof (measurable_index k delta rw mrw i u).
      apply measurable_real_plus; [assumption | exact (measurable_real_const _)]. }
    set (F := join (union_upto A m) B).
    assert (mF : is_measurable F) by exact (measurable_join _ _ (measurable_union_upto A mA _) mB).
    set (T := fun x => INR (ucb_counts delta (table k rw x) m.+1 i)).
    (* (7.5), pointwise: [T_i(n) ≤ u] off [F], and [T_i(n) ≤ n] always. *)
    assert (pw : forall x, T x ≤ INR u + INR m.+1 * rind F x).
    { intro x. unfold T.
      pose proof (INR_le _ _ (ucb_counts_le delta (table k rw x) m.+1 i)) as hle.
      pose proof (INR_nonneg u).
      destruct (LEM (F x) _) as [f | nf].
      - rewrite (rind_in F x f). linarith.
      - rewrite (rind_out F x nf).
        assert (g : (ucb_counts delta (table k rw x) m.+1 i <= u)%nat).
        { apply (ucb_good_event delta (table k rw x) (mu best) best i m.+1 u hu).
          - intros s hs hsn.
            destruct (Rle_lt_dec (ucb_index delta (table k rw x) best s) (mu best)) as [l | l];
              [| exact l].
            elim nf. apply tr. left. destruct s as [| s]; [elim (lt_irrefl _ hs) |].
            apply (union_upto_mono A s m (leq_pred' hsn)). apply (subset_union_upto_in A s).
            unfold A. rewrite ge_event_at. cbn. linarith.
          - destruct (Rle_lt_dec (mu best) (ucb_index delta (table k rw x) i u)) as [l | l];
              [| exact l].
            elim nf. apply tr. right. unfold B. rewrite ge_event_at. cbn. linarith. }
        pose proof (INR_le _ _ g).
        assert (z : INR m.+1 * 0 = 0) by cring_paths. rewrite z. linarith. }
    pose proof (measurable_count k delta rw mrw m.+1 i : IsMeasurableMap T) as mT.
    assert (iT : IsIntegrable (pmeasure P) T).
    { refine (integrable_bounded P T (INR m.+1) _). intro x. unfold T.
      rewrite (Rabs_right _ (INR_nonneg _)). exact (INR_le _ _ (ucb_counts_le _ _ _ _)). }
    pose proof (measurable_rind F mF) as mr.
    pose proof (integrable_prind P F mF) as ii.
    assert (ir : IsIntegrable (pmeasure P) (fun x => INR m.+1 * rind F x))
      by apply (integrable_scal _ (INR m.+1) (rind F)).
    pose proof (integrable_const P (INR u)) as ic.
    refine (Rle_trans _ _ _ (expectation_mono P T (fun x => INR u + INR m.+1 * rind F x) pw) _).
    rewrite (expectation_plus P (fun _ => INR u) (fun x => INR m.+1 * rind F x)).
    rewrite expectation_const, (expectation_scal P (INR m.+1) (rind F)),
      (expectation_rind P F mF); [| exact _].
    (* (7.7) and the tail of arm [i]. *)
    assert (pF : P F ≤ INR m.+1 * delta + exp (- (e * e) / (2 * / INR u))).
    { refine (Rle_trans _ _ _ (prob_join_le P _ _ (measurable_union_upto A mA _) mB) _).
      pose proof (prob_union_upto_le P A mA m) as pu.
      assert (ps : sum_f_R0 (fun s => P (A s)) m ≤ sum_f_R0 (fun _ => delta) m).
      { apply sum_Rle. intros s _.
        exact (prob_index_low P k mu rw mrw hind hsg delta hd hd1 best (S s) (leq_succ (leq_zero_l s))). }
      rewrite sum_cte in ps.
      pose proof (prob_index_high P k mu rw mrw hind hsg delta best i u hu e he hgap) as pb.
      linarith. }
    pose proof (INR_nonneg m.+1).
    apply Rplus_le_compat_l. exact (Rmult_le_compat_l _ _ _ (INR_nonneg _) pF).
  Qed.

End Bounds.
