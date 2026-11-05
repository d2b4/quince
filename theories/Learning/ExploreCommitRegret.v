(** The pseudo-regret of explore-then-commit on a stochastic bandit with
    [k + 1] arms. ETC plays each arm [m] times in its first [m (k + 1)]
    rounds, then commits to an arm whose mean reward in those rounds is
    largest. When the rewards are independent and [1]-sub-Gaussian about
    the arm means [μ_i], and [Δ_i = μ_* - μ_i],
    [Σ_i Δ_i E T_i(n) ≤ m Σ_i Δ_i + (n - m (k + 1)) Σ_i Δ_i e^{-m Δ_i² / 4}].

    Original, following Lattimore and Szepesvári, Bandit Algorithms
    (Cambridge University Press, 2020), authors' free online edition:
    Algorithm 1 and Theorem 6.1, p. 92 (read on the rendered page), with
    Lemma 5.4 and Corollary 5.5, p. 78. As in the book's proof,
    [E T_i(n) = m + (n - m k) P (A_{mk+1} = i)] (6.2), committing to [i]
    needs [μ̂_i ≥ μ̂_b] for the best arm [b], and
    [μ̂_i - μ_i - (μ̂_b - μ_b)] is sub-Gaussian with proxy [2 / m]. Not
    the book's statement: the bound is on the pseudo-regret
    [Σ_i Δ_i E T_i(n)], which the book's (6.1) equates with the regret by
    its Lemma 4.5 ([ETCDecomposition]). The rewards are one
    independent sequence [f t], the reward of round [t] when the arm is
    the schedule's [arm t]; the schedule is any one that plays each arm
    [m] times in the first [m (k + 1)] rounds (the book's is round
    robin), and the commit rule any measurable argmax of the explore
    means (the book breaks ties arbitrarily); [fin_argmax] is one.

    The explore means and their sub-Gaussian gap are ExploreCommit's.

    Contents:
    1. The probability of committing to an arm
    2. The expected counts and the pseudo-regret
    3. Committing by [fin_argmax]

    Layer: Learning.
    Dependencies: MeasurableArgmax, ExploreCommit; Probability SubGaussian,
    Hoeffding, Independence, MarkovIntegral, LebesgueExpectation,
    ProbabilityMeasure; Measure IndicatorReal, MeasureMonotone,
    MeasurableReal, Integrable, Borel, MeasurableMap, SigmaAlgebra; Analysis
    Exp, FiniteArgmax; Combinatorics FiniteSum, FiniteSumRing, ListSum;
    Reals Axioms, Derived, Ring, Order, Inequalities, Archimedean; Numbers
    Linarith; Hierarchy FinSets, RangeSum, Operations, Notations,
    HPropLattice, Subsets; HoTT Basics, Types, Truncations, ExcludedMiddle,
    Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets RangeSum Operations Notations HPropLattice
  Subsets.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp FiniteArgmax.
From Quince.Combinatorics Require Import FiniteSum FiniteSumRing ListSum.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal Integrable
  MeasureMonotone IndicatorReal.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation MarkovIntegral
  Independence SubGaussian Hoeffding.
From Quince.Learning Require Import ExploreCommit MeasurableArgmax.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
Section Regret.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (k : nat) (mu : Fin (S k) -> R) (best : Fin (S k)) (hbest : forall j, mu j ≤ mu best)
    (arm : nat -> Fin (S k)) (f : nat -> X -> R)
    (mf : forall t, IsMeasurableMap (f t)) (hind : IndependentRVSeq P f)
    (hsg : forall t, SubGaussian P (fun x => f t x - mu (arm t)) 1)
    (m : nat) (hm : (0 < m)%nat)
    (hcount : forall i, sum_range (fun t => ind (arm t = i)) (m * S k)%nat = INR m).


  (** * 1. The probability of committing to an arm *)

  Context (c : X -> Fin (S k))
    (hc : forall x j, explore_mean k arm f m j x ≤ explore_mean k arm f m (c x) x)
    (mc : forall i, is_measurable (fun x => Build_HProp (c x = i))).

  Lemma prob_commit_le (i : Fin (S k))
    : P (fun x => Build_HProp (c x = i)) ≤ exp (- (INR m * (gap mu best i * gap mu best i)) / 4).
  Proof.
    assert (hM : 0 < INR m) by exact (INR_pos _ hm).
    pose proof (Rlt_Req_neq' _ hM) as hm0.
    destruct (dec (i = best)) as [e | hib].
    - (* [Δ_b = 0], and a probability is at most [1]. *)
      rewrite e. unfold gap.
      assert (z : exp (- (INR m * ((mu best - mu best) * (mu best - mu best))) / 4) = 1).
      { refine (ap exp _ @ exp_0). ring_paths. }
      rewrite z. exact (prob_le_one P _ (mc best)).
    - (* Committing to [i] puts the gap [D] at or above [Δ_i]. *)
      set (D := fun x => (explore_mean k arm f m i x - mu i)
                         - (explore_mean k arm f m best x - mu best)).
      assert (mD : IsMeasurableMap D).
      { unfold D. pose proof (measurable_explore_mean k arm f mf m i).
        pose proof (measurable_explore_mean k arm f mf m best).
        repeat first [apply measurable_real_plus | apply measurable_real_opp
                      | exact (measurable_real_const _) | assumption]. }
      assert (hs : 0 < 2 / INR m) by exact (Rmult_lt_0_compat _ _ Rlt_0_2 (Rinv_pos _ hM)).
      assert (hg : 0 ≤ gap mu best i) by (unfold gap; pose proof (hbest i); linarith).
      pose proof (subgaussian_tail P D (2 / INR m) hs (explore_gap_subgaussian P k mu best arm f mf hind hsg m hm hcount i hib) _ hg)
        as ht.
      assert (sub : subset (fun x => Build_HProp (c x = i)) (ge_event D (gap mu best i))).
      { intros x ex. rewrite ge_event_at. cbn in ex |- *. pose proof (hc x best) as h.
        rewrite ex in h. unfold D, gap. linarith. }
      refine (Rle_trans _ _ _ (measure_mono P _ _ (mc i) (measurable_ge_event D _) sub) _).
      refine (Rle_trans _ _ _ ht _).
      refine (Rle_rewrite_r _ (Rle_refl _)). apply ap. field_paths.
      split; [exact (Rlt_Req_neq' _ (Rmult_lt_0_compat _ _ Rlt_0_2 Rlt_0_2)) | exact hm0].
  Qed.

  (** * 2. The expected counts and the pseudo-regret *)

  (** (6.2): [T_i(n) = m + (n - m (k + 1)) 1{c = i}]. *)
  Lemma etc_count_split (n : nat) (hn : (m * S k <= n)%nat) (i : Fin (S k)) (x : X)
    : etc_count k arm m c n i x = INR m + (INR n - INR (m * S k)%nat) * ind (c x = i).
  Proof.
    set (N := (m * S k)%nat) in *.
    assert (en : n = (N + (n - N))%nat) by exact (nat_add_sub_r_cancel hn)^.
    set (d := (n - N)%nat) in *. clearbody d. rewrite en. clear en hn.
    unfold etc_count, sum_range at 1. rewrite (fold_range_add (IsMonoid0 := R_plus_monoid) _ N d).
    (* The first [N] rounds follow the schedule, the rest commit. *)
    assert (e1 : fold_range plus 0 (fun t => ind (etc_action k arm m c t x = i)) N
                 = sum_range (fun t => ind (arm t = i)) N).
    { apply fold_range_ext. intros t ht. unfold etc_action.
      destruct (dec (t < m * S k)%nat) as [_ | nt]; [reflexivity | elim (nt ht)]. }
    assert (e2 : forall j, ind (etc_action k arm m c (N + j)%nat x = i) = ind (c x = i)).
    { intro j. unfold etc_action.
      destruct (dec (N + j < m * S k)%nat) as [h | _]; [| reflexivity].
      elim (lt_irrefl N (lt_leq_lt_trans (leq_add_r N j) h)). }
    rewrite e1, (hcount i), (fold_range_ext _ _ _ _ d (fun j _ => e2 j)), INR_add.
    assert (sc : forall K e, fold_range plus 0 (fun _ : nat => K) e = INR e * K).
    { intros K e. induction e as [| e IH]; [change (0 = 0 * K); ring_paths |].
      rewrite fold_range_succ, IH. change ((INR e) * K + K = (1 + INR e) * K). ring_paths. }
    rewrite sc. ring_paths.
  Qed.

  Lemma expect_etc_count (n : nat) (hn : (m * S k <= n)%nat) (i : Fin (S k))
    : expectation P (etc_count k arm m c n i)
      = INR m + (INR n - INR (m * S k)%nat) * P (fun x => Build_HProp (c x = i)).
  Proof.
    set (E := fun x => Build_HProp (c x = i)).
    set (K := INR n - INR (m * S k)%nat).
    assert (e : etc_count k arm m c n i = fun x => INR m + K * rind E x).
    { apply path_forall; intro x. rewrite (etc_count_split n hn i x). apply ap, ap.
      destruct (dec (c x = i)) as [h | h].
      - rewrite (ind_in _ h), rind_in; [reflexivity | exact h].
      - rewrite (ind_out _ h), rind_out; [reflexivity | exact h]. }
    rewrite e.
    pose proof (measurable_rind E (mc i)) as mr.
    assert (ir : IsIntegrable (pmeasure P) (fun x => K * rind E x)).
    { pose proof (integrable_prind P E (mc i)) as ii.
      apply (integrable_scal _ K (rind E)). }
    pose proof (integrable_const P (INR m)) as ic.
    rewrite (expectation_plus P (fun _ => INR m) (fun x => K * rind E x)).
    rewrite expectation_const, (expectation_scal P K (rind E)), (expectation_rind P E (mc i)).
    - reflexivity.
    - exact _.
  Qed.

  (** Theorem 6.1, for the pseudo-regret. *)
  Theorem etc_regret (n : nat) (hn : (m * S k <= n)%nat)
    : sum_fin (S k) (fun i => gap mu best i * expectation P (etc_count k arm m c n i))
      ≤ INR m * sum_fin (S k) (gap mu best)
        + (INR n - INR (m * S k)%nat)
          * sum_fin (S k) (fun i => gap mu best i
                                    * exp (- (INR m * (gap mu best i * gap mu best i)) / 4)).
  Proof.
    set (K := INR n - INR (m * S k)%nat).
    assert (hK : 0 ≤ K) by (unfold K; pose proof (INR_le _ _ hn); linarith).
    set (B := fun i => exp (- (INR m * (gap mu best i * gap mu best i)) / 4)).
    (* Term by term: [Δ_i (m + K P (c = i)) ≤ m Δ_i + K Δ_i e^{-m Δ_i² / 4}]. *)
    assert (pt : forall i, gap mu best i * expectation P (etc_count k arm m c n i)
                           ≤ INR m * gap mu best i + K * (gap mu best i * B i)).
    { intro i. rewrite (expect_etc_count n hn i).
      assert (hg : 0 ≤ gap mu best i) by (unfold gap; pose proof (hbest i); linarith).
      pose proof (Rmult_le_compat_l _ _ _ hK (prob_commit_le i)) as h1.
      pose proof (Rmult_le_compat_l _ _ _ hg h1) as h2.
      fold K. unfold B.
      refine (Rle_rewrite_l (x := INR m * gap mu best i
                                  + gap mu best i * (K * P (fun x => Build_HProp (c x = i))))
                _ _); [ring_paths |].
      refine (Rle_rewrite_r (y := INR m * gap mu best i
                                  + gap mu best i
                                    * (K * exp (- (INR m * (gap mu best i * gap mu best i)) / 4)))
                _ _); [ring_paths |].
      exact (Rplus_le_compat_l _ _ _ h2). }
    refine (Rle_trans _ _ _ (sum_fin_le _ _ _ pt) _).
    rewrite sum_fin_plus, <- !sum_fin_mult_l. exact (Rle_refl _).
  Qed.

End Regret.

(** * 3. Committing by [fin_argmax] *)

Section CommitArgmax.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (k : nat) (mu : Fin (S k) -> R) (best : Fin (S k)) (hbest : forall j, mu j ≤ mu best)
    (arm : nat -> Fin (S k)) (f : nat -> X -> R)
    (mf : forall t, IsMeasurableMap (f t)) (hind : IndependentRVSeq P f)
    (hsg : forall t, SubGaussian P (fun x => f t x - mu (arm t)) 1)
    (m : nat) (hm : (0 < m)%nat)
    (hcount : forall i, sum_range (fun t => ind (arm t = i)) (m * S k)%nat = INR m).

  (** Theorem 6.1, for the pseudo-regret, with [fin_argmax] as the commit rule. *)
  Corollary etc_regret_fin_argmax (n : nat) (hn : (m * S k <= n)%nat)
    : sum_fin (S k) (fun i => gap mu best i
                              * expectation P (etc_count k arm m (commit k arm f m) n i))
      ≤ INR m * sum_fin (S k) (gap mu best)
        + (INR n - INR (m * S k)%nat)
          * sum_fin (S k) (fun i => gap mu best i
                                    * exp (- (INR m * (gap mu best i * gap mu best i)) / 4)).
  Proof.
    refine (etc_regret P k mu best hbest arm f mf hind hsg m hm hcount (commit k arm f m) _ _
              n hn).
    - intros x j. exact ((fin_argmax k (fun i => explore_mean k arm f m i x)).2 j).
    - intro i. exact (measurable_fin_argmax k _ (measurable_explore_mean k arm f mf m) i).
  Qed.

End CommitArgmax.
