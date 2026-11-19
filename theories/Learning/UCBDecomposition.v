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
    [A_t]; here UCB is a stack run, [StackRegret] turns the sum over
    rounds into a sum over the stacks, and each term
    [1{s < T_i(n)} X_{s,i}] has expectation [μ_i P (s < T_i(n))] by the
    independence of the event and the entry
    ([UCBEntry.gt_ind_independent]). The entries of one arm share the
    mean [μ_i], and for Theorem 7.1 the sub-Gaussian bound, where the
    book gives them one law [P_i]; in the decomposition [best] may be
    any arm, where the book has [μ_* = max_i μ_i]. The rest of Lemma 4.5,
    for any policy and countably many arms, is [StackRegret]'s and the
    map's row (b4c).

    Contents:
    1. Lemma 4.5 for UCB
    2. Theorem 7.1 for the regret

    Layer: Learning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets RangeSum Notations Projective.
From Quince.Reals Require Import Axioms Derived.
From Quince.Analysis Require Import Continuity Ln.
From Quince.Combinatorics Require Import ListSum.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal Integrable.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence
  IndependentProduct IndependentReindex SubGaussian.
From Quince.Learning Require Import ExploreCommit UCB UCBCounts UCBRegret StackRegret
  UCBLocal UCBEntry.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. Lemma 4.5 for UCB *)

Section Expectation.

  (** [E [1{s < T_i(n)} X_{s,i}] = μ_i P (s < T_i(n))]. *)
  Lemma expect_gt_reward `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : !HasTrChoice 0 nat} {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X}
      (P : (X -> HProp) -> R) `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (k : nat)
      (Z : nat -> X -> R) (mZ : forall j, IsMeasurableMap (Z j)) (hZ : IndependentRVSeq P Z)
      (enc : Fin (S k) -> nat -> nat)
      (henc : forall i s j r, enc i s = enc j r -> ((i = j) * (s = r))%type) (mu : Fin (S k) -> R)
      (iZ : forall i s, IsIntegrable (pmeasure P) (Z (enc i s)))
      (hmu : forall i s, expectation P (Z (enc i s)) = mu i) (delta : R)
      (n : nat) (i : Fin (S k)) (s : nat)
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
    exact (measurable_of_continuity_pt (fun y => y) continuity_pt_id).
  Qed.

  (** UCB's counts and rewards are those of its [StackRun] run. *)
  Lemma ucb_gt_ind_run `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (k : nat) (Z : nat -> X -> R) (enc : Fin (S k) -> nat -> nat) (delta : R)
      (n : nat) (i : Fin (S k)) (s : nat)
    : (fun x => ind (s < run_count (fun x _ => ucb_choice delta (table k (stack_rw k Z enc) x))
                         n i x)%nat)
      = gt_ind k Z enc delta n i s.
  Proof.
    apply path_forall; intro x. unfold run_count, gt_ind. rewrite <- ucb_counts_play. reflexivity.
  Qed.

  Lemma ucb_run_count `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (k : nat) (Z : nat -> X -> R) (enc : Fin (S k) -> nat -> nat) (delta : R)
      (n : nat) (i : Fin (S k))
    : (fun x => INR (run_count (fun x _ => ucb_choice delta (table k (stack_rw k Z enc) x)) n i x))
      = fun x => INR (ucb_counts delta (table k (stack_rw k Z enc) x) n i).
  Proof.
    apply path_forall; intro x. unfold run_count. rewrite <- ucb_counts_play. reflexivity.
  Qed.

  Lemma ucb_run_total `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (k : nat) (Z : nat -> X -> R) (enc : Fin (S k) -> nat -> nat) (delta : R) (n : nat)
    : run_total Z enc (fun x _ => ucb_choice delta (table k (stack_rw k Z enc) x)) n
      = fun x => sum_range (ucb_reward delta (table k (stack_rw k Z enc) x)) n.
  Proof.
    apply path_forall; intro x. unfold run_total.
    apply fold_range_ext; intros t _. symmetry. exact (ucb_reward_stack delta _ t).
  Qed.

  (** Lemma 4.5 for UCB: the regret [n μ_* - E [Σ_{t<n} X_t]] is the
      pseudo-regret [Σ_i Δ_i E T_i(n)]. *)
  Theorem ucb_regret_decomposition `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : !HasTrChoice 0 nat} {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X}
      (P : (X -> HProp) -> R) `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (k : nat)
      (Z : nat -> X -> R) (mZ : forall j, IsMeasurableMap (Z j)) (hZ : IndependentRVSeq P Z)
      (enc : Fin (S k) -> nat -> nat)
      (henc : forall i s j r, enc i s = enc j r -> ((i = j) * (s = r))%type) (mu : Fin (S k) -> R)
      (iZ : forall i s, IsIntegrable (pmeasure P) (Z (enc i s)))
      (hmu : forall i s, expectation P (Z (enc i s)) = mu i) (delta : R)
      (best : Fin (S k)) (n : nat)
    : INR n * mu best
        - expectation P (fun x => sum_range (ucb_reward delta (table k (stack_rw k Z enc) x)) n)
      = sum_fin (S k) (fun i => gap mu best i
          * expectation P (fun x => INR (ucb_counts delta (table k (stack_rw k Z enc) x) n i))).
  Proof.
    set (ch := fun x (_ : nat) => ucb_choice delta (table k (stack_rw k Z enc) x)).
    assert (ig : forall n i s, IsIntegrable (pmeasure P) (fun x => ind (s < run_count ch n i x)%nat)).
    { intros n' i s. unfold ch. rewrite (ucb_gt_ind_run k Z enc delta).
      exact (integrable_gt_ind P k Z mZ enc delta n' i s). }
    assert (hp : forall n i s,
        IsIntegrable (pmeasure P) (fun x => ind (s < run_count ch n i x)%nat * Z (enc i s) x)
        * (expectation P (fun x => ind (s < run_count ch n i x)%nat * Z (enc i s) x)
           = expectation P (fun x => ind (s < run_count ch n i x)%nat) * mu i)).
    { intros n' i s. unfold ch.
      change (fun x => ind (s < run_count (fun x _ => ucb_choice delta (table k (stack_rw k Z enc) x))
                                 n' i x)%nat * Z (enc i s) x)
        with (fun x => (fun x => ind (s < run_count (fun x _ => ucb_choice delta
                                   (table k (stack_rw k Z enc) x)) n' i x)%nat) x * Z (enc i s) x).
      rewrite (ucb_gt_ind_run k Z enc delta). exact (expect_gt_reward P k Z mZ hZ enc henc mu iZ hmu delta n' i s). }
    pose proof (stack_regret_decomposition P k Z enc mu ch ig hp best n) as d.
    unfold ch in d. rewrite (ucb_run_total k Z enc delta) in d.
    refine (d @ sum_fin_ext (S k) _ _ _). intro i. rewrite (ucb_run_count k Z enc delta). reflexivity.
  Qed.

End Expectation.

(** * 2. Theorem 7.1 for the regret *)

Section Bound.

  (** Theorem 7.1: UCB with [δ = 1/n²] and [n ≥ 2] (the book
      takes any horizon) has regret
      [n μ_* - E [Σ_{t<n} X_t] ≤ 3 Σ_i Δ_i + Σ_{i : Δ_i > 0} 16 ln n / Δ_i]. *)
  Theorem ucb_regret_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : !HasTrChoice 0 nat} {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X}
      (P : (X -> HProp) -> R) `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (k : nat)
      (Z : nat -> X -> R) (mZ : forall j, IsMeasurableMap (Z j)) (hZ : IndependentRVSeq P Z)
      (enc : Fin (S k) -> nat -> nat)
      (henc : forall i s j r, enc i s = enc j r -> ((i = j) * (s = r))%type) (mu : Fin (S k) -> R)
      (iZ : forall i s, IsIntegrable (pmeasure P) (Z (enc i s)))
      (hmu : forall i s, expectation P (Z (enc i s)) = mu i) (best : Fin (S k))
      (hbest : forall j, mu j ≤ mu best)
      (hsg : forall i s, SubGaussian P (fun x => Z (enc i s) x - mu i) 1)
      (n : nat) (hn : (1 < n)%nat)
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
