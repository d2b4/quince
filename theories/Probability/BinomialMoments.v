(** The binomial distribution and its moments. The mass [binp n k] of
    [k] successes in [n] independent trials of success probability [p]
    is given by its recursion in [n]: one trial more either succeeds,
    with probability [p], after [k - 1] successes, or fails, with
    probability [1 - p], after [k]. It vanishes above [n]. Splitting
    the last trial the same way, an expectation over [n + 1] trials is
    [p] times the expectation over [n] trials of the function shifted
    by one plus [1 - p] times the unshifted one. By induction the masses
    sum to [1], the mean is [n p], the second moment is
    [n p + n (n - 1) p²], and the variance is [n p (1 - p)]. For
    [0 ≤ p ≤ 1] the masses are non-negative, and the distribution is a
    finite probability space on [Fin (S n)].

    Original; the moments are proved by the recursion in the number of
    trials, not through binomial coefficients, and StatsBook's binomial
    files, which the layer table keeps Probability from importing, are
    not used.

    Contents:
    1. The mass function
    2. Expectations and their recursion
    3. The moments
    4. The binomial space

    Layer: Probability.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Sum.
From Quince.Probability Require Import FiniteSpace Expectation.
Local Open Scope hierarchy_scope.

Section Binomial.

  Context (p : R).

  (** * 1. The mass function *)

  Fixpoint binp (n k : nat) : R :=
    match n with
    | O => match k with O => 1 | S _ => 0 end
    | S n' => match k with
              | O => (1 - p) * binp n' O
              | S k' => p * binp n' k' + (1 - p) * binp n' (S k')
              end
    end.

  Example binp_1_1 : binp 1 1 = p * 1 + (1 - p) * 0 := idpath.

  Lemma binp_support `{ua : Univalence} (n k : nat) : (n < k)%nat -> binp n k = 0.
  Proof.
    revert k. induction n as [| n IH]; intros [| k] h.
    - destruct (not_lt_zero_r _ h).
    - reflexivity.
    - destruct (not_lt_zero_r _ h).
    - change (p * binp n k + (1 - p) * binp n (S k) = 0).
      pose proof (leq_pred' h) as h'.
      rewrite (IH k h'), (IH (S k) (leq_succ_r h')). cring_paths.
  Qed.

  (** * 2. Expectations and their recursion *)

  Definition bin_expect (n : nat) (g : nat -> R) : R := sum_f_R0 (fun k => g k * binp n k) n.

  Example bin_expect_0 (g : nat -> R) : bin_expect O g = 0 + g O * 1 := idpath.

  Lemma bin_expect_ext (n : nat) (g h : nat -> R) (e : forall k, g k = h k)
    : bin_expect n g = bin_expect n h.
  Proof. apply sum_eq. intros k _. rewrite (e k). reflexivity. Qed.

  Lemma bin_expect_plus `{ua : Univalence} (n : nat) (g h : nat -> R)
    : bin_expect n (fun k => g k + h k) = bin_expect n g + bin_expect n h.
  Proof.
    unfold bin_expect. rewrite <- plus_sum. apply sum_eq. intros k _. cring_paths.
  Qed.

  Lemma bin_expect_scal `{ua : Univalence} (n : nat) (c : R) (g : nat -> R)
    : bin_expect n (fun k => c * g k) = c * bin_expect n g.
  Proof.
    unfold bin_expect. rewrite <- sum_f_R0_scal. apply sum_eq. intros k _. cring_paths.
  Qed.

  Theorem bin_expect_succ `{ua : Univalence} (n : nat) (g : nat -> R)
    : bin_expect (S n) g = p * bin_expect n (fun k => g (S k)) + (1 - p) * bin_expect n g.
  Proof.
    unfold bin_expect.
    set (T := sum_f_R0 (fun k => g k * binp n k) (S n)).
    assert (h1 : T = g O * binp n O + sum_f_R0 (fun i => g (S i) * binp n (S i)) n).
    { exact (decomp_sum _ (S n) (leq_succ (leq_zero_l n))). }
    assert (h2 : T = sum_f_R0 (fun k => g k * binp n k) n).
    { unfold T. rewrite tech5, (binp_support n (S n) (leq_refl _)). cring_paths. }
    assert (split : sum_f_R0 (fun i => g (S i) * (p * binp n i + (1 - p) * binp n (S i))) n
                    = p * sum_f_R0 (fun i => g (S i) * binp n i) n
                      + (1 - p) * sum_f_R0 (fun i => g (S i) * binp n (S i)) n).
    { rewrite <- !sum_f_R0_scal, <- plus_sum. apply sum_eq. intros i _. cring_paths. }
    rewrite (decomp_sum _ (S n) (leq_succ (leq_zero_l n))).
    change (g O * ((1 - p) * binp n O)
            + sum_f_R0 (fun i => g (S i) * (p * binp n i + (1 - p) * binp n (S i))) n
            = p * sum_f_R0 (fun i => g (S i) * binp n i) n
              + (1 - p) * sum_f_R0 (fun k => g k * binp n k) n).
    rewrite split, <- h2, h1. cring_paths.
  Qed.

  (** * 3. The moments *)

  Theorem bin_total `{ua : Univalence} (n : nat) : bin_expect n (fun _ => 1) = 1.
  Proof.
    induction n as [| n IH].
    - change (0 + 1 * 1 = (1 : R)). cring_paths.
    - rewrite bin_expect_succ, IH. cring_paths.
  Qed.

  Theorem bin_mean `{ua : Univalence} (n : nat) : bin_expect n INR = INR n * p.
  Proof.
    induction n as [| n IH].
    - change (0 + 0 * 1 = 0 * p :> R). cring_paths.
    - rewrite bin_expect_succ, IH.
      change (p * bin_expect n (fun k => 1 + INR k) + (1 - p) * (INR n * p) = (1 + INR n) * p).
      rewrite bin_expect_plus, bin_total, IH. cring_paths.
  Qed.

  Theorem bin_second `{ua : Univalence} (n : nat)
    : bin_expect n (fun k => INR k * INR k) = INR n * p + INR n * (INR n - 1) * (p * p).
  Proof.
    induction n as [| n IH].
    - change (0 + 0 * 0 * 1 = 0 * p + 0 * (0 - 1) * (p * p) :> R). cring_paths.
    - rewrite bin_expect_succ, IH.
      assert (e : bin_expect n (fun k => INR (S k) * INR (S k))
                  = bin_expect n (fun k => INR k * INR k) + 2 * bin_expect n INR
                    + bin_expect n (fun _ => 1)).
      { rewrite <- bin_expect_scal, <- !bin_expect_plus. apply bin_expect_ext. intro k.
        change ((1 + INR k) * (1 + INR k) = INR k * INR k + 2 * INR k + 1). cring_paths. }
      rewrite e, IH, bin_mean, bin_total. change (INR (S n)) with (1 + INR n). cring_paths.
  Qed.

  Theorem bin_variance `{ua : Univalence} (n : nat)
    : bin_expect n (fun k => (INR k - INR n * p) * (INR k - INR n * p)) = INR n * p * (1 - p).
  Proof.
    assert (e : forall k, (INR k - INR n * p) * (INR k - INR n * p)
                          = INR k * INR k + (neg (2 * (INR n * p)) * INR k
                                             + (INR n * p * (INR n * p)) * 1)).
    { intro k. cring_paths. }
    rewrite (bin_expect_ext n _ _ e), !bin_expect_plus, !bin_expect_scal.
    rewrite bin_second, bin_mean, bin_total. cring_paths.
  Qed.

  (** * 4. The binomial space *)

  Context (hp0 : 0 ≤ p) (hp1 : p ≤ 1).

  Lemma binp_nonneg `{ua : Univalence} (n k : nat) : 0 ≤ binp n k.
  Proof.
    pose proof (Rle_rewrite_l (Rplus_opp_r p) (Rplus_le_compat_r _ _ (- p) hp1)) as q0.
    change (0 ≤ 1 - p) in q0.
    revert k. induction n as [| n IH]; intros [| k].
    - exact (Rlt_le_incl _ _ Rlt_0_1).
    - exact (Rle_refl 0).
    - exact (Rmult_le_pos _ _ q0 (IH O)).
    - refine (Rle_rewrite_l (Rplus_0_l 0) (Rplus_le_compat _ _ _ _ _ _)).
      + exact (Rmult_le_pos _ _ hp0 (IH k)).
      + exact (Rmult_le_pos _ _ q0 (IH (S k))).
  Qed.

  Lemma binp_sum `{ua : Univalence} (n : nat) : sum_f_R0 (binp n) n = 1.
  Proof.
    refine (_ @ bin_total n). apply sum_eq. intros k _. cring_paths.
  Qed.

  Definition binomial_space `{ua : Univalence} (n : nat) : FinProbSpace
    := pmf_space n (binp n) (binp_nonneg n) (binp_sum n).

  Example binomial_space_mass `{ua : Univalence} (n : nat) (k : Fin (S n))
    : fp_mass (binomial_space n) k = binp n (fin_to_nat k) := idpath.

  Corollary expect_binomial_space `{ua : Univalence} (n : nat) (g : nat -> R)
    : expect (binomial_space n) (fun k => g (fin_to_nat k)) = bin_expect n g.
  Proof. exact (expect_pmf_space n (binp n) (binp_nonneg n) (binp_sum n) g). Qed.

End Binomial.
