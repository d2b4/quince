(** The regret decomposition, Lemma 4.5, for UCB on the reward-stack
    model: when the stacks' entries are one independent family with
    arm means [μ_i], [E [Σ_{t<n} X_t] = Σ_i μ_i E T_i(n)], so the regret
    [n μ_* - E [Σ_{t<n} X_t]] equals the pseudo-regret
    [Σ_i Δ_i E T_i(n)] ([ucb_regret_decomposition]), and Theorem 7.1
    bounds the regret itself ([ucb_regret_bound]).

    Original, following Lattimore and Szepesvári, Bandit Algorithms
    (Cambridge University Press, 2020), authors' free online edition:
    Lemma 4.5, p. 62, and its proof, p. 63; the reward-stack model,
    section 4.6, p. 65; Theorem 7.1, p. 105. The book conditions on
    [A_t]; here the sum over rounds is a sum over the stacks
    ([UCBLocal.ucb_reward_below]), and each term
    [1{s < T_i(n)} X_{s,i}] has expectation [μ_i P (s < T_i(n))] by the
    independence of the event and the entry
    ([UCBEntry.gt_ind_independent]).

    Contents:
    1. Lemma 4.5 for UCB
    2. Theorem 7.1 for the regret

    Layer: Learning.
    Dependencies: UCBEntry, UCBLocal, StackRun, UCBRegret, UCBCounts,
    UCB, ExploreCommit; Probability IndependentReindex,
    IndependentProduct, VarianceSum, FiniteLebesgue, SubGaussian,
    Independence, LebesgueExpectation, ProbabilityMeasure; Measure
    MeasurableReal, MeasurableMap, Integrable, Borel, SigmaAlgebra;
    Analysis Continuity, Ln; Combinatorics FiniteSum, FiniteSumRing,
    ListSum; Reals Axioms, Derived, Ring, Order, Inequalities,
    Archimedean, Abs; Hierarchy FinSets, RangeSum, Operations,
    Notations, Projective; HoTT Basics, Types, Truncations,
    ExcludedMiddle, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets RangeSum Operations Notations Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Archimedean Abs.
From Quince.Analysis Require Import Continuity Ln.
From Quince.Combinatorics Require Import FiniteSum FiniteSumRing ListSum.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal Integrable.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence
  IndependentProduct IndependentReindex VarianceSum FiniteLebesgue SubGaussian.
From Quince.Learning Require Import ExploreCommit UCB UCBCounts UCBRegret StackRun UCBLocal
  UCBEntry.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. Lemma 4.5 for UCB *)

Section Expectation.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (k : nat) (Z : nat -> X -> R) (mZ : forall j, IsMeasurableMap (Z j))
    (hZ : IndependentRVSeq P Z)
    (enc : Fin (S k) -> nat -> nat)
    (henc : forall i s j r, enc i s = enc j r -> ((i = j) * (s = r))%type)
    (mu : Fin (S k) -> R) (iZ : forall i s, IsIntegrable (pmeasure P) (Z (enc i s)))
    (hmu : forall i s, expectation P (Z (enc i s)) = mu i)
    (delta : R).

  (** [E [1{s < T_i(n)} X_{s,i}] = μ_i P (s < T_i(n))]. *)
  Lemma expect_gt_reward (n : nat) (i : Fin (S k)) (s : nat)
    : IsIntegrable (pmeasure P) (fun x => gt_ind k Z enc delta n i s x * Z (enc i s) x)
      * (expectation P (fun x => gt_ind k Z enc delta n i s x * Z (enc i s) x)
         = expectation P (gt_ind k Z enc delta n i s) * mu i).
  Proof.
    pose proof (integrable_gt_ind P k Z mZ enc delta n i s). pose proof (iZ i s).
    (* The identity on the entry's side is measurable through continuity,
       which leaves its universes free; [measurable_idmap] does not. *)
    simple refine (let q := independent_product P _ _
                     (gt_ind_independent P k Z mZ hZ enc henc delta n i s (fun y => y) (fun y => y)
                        _ _) in _).
    2: exact (fst q, snd q @ ap _ (hmu i s)).
    exact (borel_continuous_R (fun y => y) (IsContinuous0 := iscontinuous_of_pt _ continuity_pt_id)).
  Qed.

  (** Lemma 4.5's sum over arms: [E [Σ_{t<n} X_t] = Σ_i μ_i E T_i(n)]. *)
  Theorem ucb_expected_reward (n : nat)
    : expectation P (fun x => sum_range (ucb_reward delta (table k (stack_rw k Z enc) x)) n)
      = sum_fin (S k) (fun i => mu i
          * expectation P (fun x => INR (ucb_counts delta (table k (stack_rw k Z enc) x) n i))).
  Proof.
    set (g := fun i s x => gt_ind k Z enc delta n i s x * Z (enc i s) x).
    assert (e : (fun x => sum_range (ucb_reward delta (table k (stack_rw k Z enc) x)) n)
                = fun x => sum_fin (S k) (fun i => sum_range (fun s => g i s x) n)).
    { apply path_forall; intro x. exact (ucb_reward_below delta _ n). }
    rewrite e.
    assert (ig : forall i s, IsIntegrable (pmeasure P) (g i s))
      by (intros i s; exact (fst (expect_gt_reward n i s))).
    assert (igs : forall i, IsIntegrable (pmeasure P) (fun x => sum_range (fun s => g i s x) n))
      by (intro i; exact (integrable_sum_range P (g i) (ig i) n)).
    refine (integral_sum_fin (pmeasure P) (S k) _ igs @ _).
    apply sum_fin_ext; intro i.
    change (expectation P (fun x => sum_range (fun s => g i s x) n)
            = mu i * expectation P
                       (fun x => INR (ucb_counts delta (table k (stack_rw k Z enc) x) n i))).
    rewrite (expectation_sum_range P (g i) (ig i) n).
    refine (fold_range_ext _ _ _ (fun s => expectation P (gt_ind k Z enc delta n i s) * mu i) n
              (fun s _ => snd (expect_gt_reward n i s)) @ _).
    refine ((sum_range_mult_r (mu i) _ n)^ @ _).
    rewrite <- (expectation_sum_range P _ (integrable_gt_ind P k Z mZ enc delta n i) n).
    rewrite (path_forall _ _ (fun x => (count_ind_sum _ n (ucb_counts_le delta
                                         (table k (stack_rw k Z enc) x) n i))^)).
    exact (Rmult_comm _ _).
  Qed.

  (** [Σ_i E T_i(n) = n]. *)
  Lemma ucb_expect_counts_sum (n : nat)
    : sum_fin (S k) (fun i =>
        expectation P (fun x => INR (ucb_counts delta (table k (stack_rw k Z enc) x) n i)))
      = INR n.
  Proof.
    assert (hi : forall i, IsIntegrable (pmeasure P)
        (fun x => INR (ucb_counts delta (table k (stack_rw k Z enc) x) n i))).
    { intro i. pose proof (measurable_count k delta (stack_rw k Z enc) (fun i s => mZ _) n i).
      refine (integrable_bounded P _ (INR n) _). intro x.
      rewrite (Rabs_right _ (INR_nonneg _)). exact (INR_le _ _ (ucb_counts_le _ _ _ _)). }
    refine ((integral_sum_fin (pmeasure P) (S k) _ hi)^ @ _).
    refine (ap (expectation P) (path_forall _ _ (fun x => ucb_counts_sum _ _ n)) @ _).
    exact (expectation_const P _).
  Qed.

  (** Lemma 4.5 for UCB: the regret [n μ_* - E [Σ_{t<n} X_t]] is the
      pseudo-regret [Σ_i Δ_i E T_i(n)]. *)
  Theorem ucb_regret_decomposition (best : Fin (S k)) (n : nat)
    : INR n * mu best
        - expectation P (fun x => sum_range (ucb_reward delta (table k (stack_rw k Z enc) x)) n)
      = sum_fin (S k) (fun i => gap mu best i
          * expectation P (fun x => INR (ucb_counts delta (table k (stack_rw k Z enc) x) n i))).
  Proof.
    rewrite ucb_expected_reward, <- ucb_expect_counts_sum.
    rewrite (sum_fin_mult_r (mu best)), sum_fin_minus.
    apply sum_fin_ext; intro i. unfold gap. ring_paths.
  Qed.

End Expectation.

(** * 2. Theorem 7.1 for the regret *)

Section Bound.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (k : nat) (Z : nat -> X -> R) (mZ : forall j, IsMeasurableMap (Z j))
    (hZ : IndependentRVSeq P Z)
    (enc : Fin (S k) -> nat -> nat)
    (henc : forall i s j r, enc i s = enc j r -> ((i = j) * (s = r))%type)
    (mu : Fin (S k) -> R) (iZ : forall i s, IsIntegrable (pmeasure P) (Z (enc i s)))
    (hmu : forall i s, expectation P (Z (enc i s)) = mu i)
    (best : Fin (S k)) (hbest : forall j, mu j ≤ mu best)
    (hsg : forall i s, SubGaussian P (fun x => Z (enc i s) x - mu i) 1).

  (** Theorem 7.1: UCB with [δ = 1/n²] and [n ≥ 2] has regret
      [n μ_* - E [Σ_{t<n} X_t] ≤ 3 Σ_i Δ_i + Σ_{i : Δ_i > 0} 16 ln n / Δ_i]. *)
  Theorem ucb_regret_bound (n : nat) (hn : (1 < n)%nat)
    : INR n * mu best
        - expectation P (fun x => sum_range (ucb_reward (/ (INR n * INR n))
                                               (table k (stack_rw k Z enc) x)) n)
      ≤ 3 * sum_fin (S k) (gap mu best)
        + sum_fin (S k) (fun i => match Rle_lt_dec (gap mu best i) 0 with
                                  | inl _ => 0
                                  | inr _ => 4 * 4 * ln (INR n) / gap mu best i
                                  end).
  Proof.
    rewrite (ucb_regret_decomposition P k Z mZ hZ enc henc mu iZ hmu _ best n).
    refine (ucb_regret P k mu best hbest (stack_rw k Z enc) (fun i s => mZ _) _ hsg n hn).
    intro i. exact (independent_seq_inj P Z hZ (enc i) (fun s s' e => snd (henc _ _ _ _ e))).
  Qed.

End Bound.
