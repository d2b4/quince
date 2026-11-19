(** The regret decomposition, Lemma 4.5, for explore-then-commit on the
    reward-stack model, and Theorem 6.1 for the regret itself. When the
    stacks' entries are one independent family [Z (enc i s)] with arm
    means [μ_i], the regret [n μ_* - E [Σ_{t<n} X_t]] of ETC equals its
    pseudo-regret [Σ_i Δ_i E T_i(n)] ([etc_regret_decomposition]); with
    [1]-sub-Gaussian rewards and a schedule playing each arm [m] times,
    [ExploreCommitRegret.etc_regret_fin_argmax] then bounds the regret
    ([etc_regret_bound]).

    Original, following Lattimore and Szepesvári, Bandit Algorithms
    (Cambridge University Press, 2020), authors' free online edition:
    Lemma 4.5, p. 62, and its proof, p. 63; section 4.6, p. 65;
    Theorem 6.1, p. 92 (read on the rendered page). [StackRegret] turns
    the sum over rounds into a sum over the stacks, [ETCEntry] gives the
    independence of each event [{s < T_i(n)}] and its entry, and
    [ETCStack] identifies the schedule's rewards, means and counts with
    [ExploreCommit]'s, the rewards a reindexing of [Z] along an injection
    ([IndependentReindex.independent_seq_inj]). The book's [k] arms are
    [Fin (S k)] here, its schedule [(t mod k) + 1] any [arm] with [m]
    plays of each arm, and ties in its argmax go by [fin_argmax]
    ([ETCStack]). The entries of one arm share the mean [μ_i], and for
    Theorem 6.1 the sub-Gaussian bound, where the book gives them one law
    [P_i]; in the decomposition [best] may be any arm, where the book has
    [μ_* = max_i μ_i]. The rest of Lemma 4.5 is [StackRegret]'s and the
    map's row (b4c).

    Contents:
    1. Lemma 4.5 for ETC
    2. Theorem 6.1 for the regret
    3. Examples

    Layer: Learning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets RangeSum Notations Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs.
From Quince.Analysis Require Import Continuity Exp.
From Quince.Combinatorics Require Import ListSum.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal Integrable.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence
  IndependentProduct IndependentReindex SubGaussian.
From Quince.Learning Require Import ExploreCommit ExploreCommitRegret StackRun StackRegret ETCStack
  ETCEntry.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. Lemma 4.5 for ETC *)

Section Decomposition.

  Lemma integrable_etc_gt `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (k : nat) (Z : nat -> X -> R)
      (mZ : forall j, IsMeasurableMap (Z j)) (enc : Fin (S k) -> nat -> nat)
      (arm : nat -> Fin (S k)) (m : nat) (n : nat) (i : Fin (S k)) (s : nat)
    : IsIntegrable (pmeasure P) (etc_gt k Z enc arm m n i s).
  Proof.
    pose proof (measurable_etc_gt arm m (fun j r => Z (enc j r)) (fun j r => mZ _) n i s).
    refine (integrable_bounded P _ 1 _). intro x. unfold etc_gt, ind.
    destruct (dec _).
    - rewrite (Rabs_right _ (Rlt_le_incl _ _ Rlt_0_1)). exact (Rle_refl _).
    - rewrite Rabs_R0. exact (Rlt_le_incl _ _ Rlt_0_1).
  Qed.

  (** [E [1{s < T_i(n)} X_{s,i}] = μ_i P (s < T_i(n))]. *)
  Lemma expect_etc_gt `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : !HasTrChoice 0 nat} {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X}
      (P : (X -> HProp) -> R) `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (k : nat)
      (Z : nat -> X -> R) (mZ : forall j, IsMeasurableMap (Z j)) (hZ : IndependentRVSeq P Z)
      (enc : Fin (S k) -> nat -> nat)
      (henc : forall i s j r, enc i s = enc j r -> ((i = j) * (s = r))%type) (mu : Fin (S k) -> R)
      (iZ : forall i s, IsIntegrable (pmeasure P) (Z (enc i s)))
      (hmu : forall i s, expectation P (Z (enc i s)) = mu i) (arm : nat -> Fin (S k)) (m : nat)
      (hcount : forall i, sum_range (fun t => ind (arm t = i)) (m * S k)%nat = INR m)
      (n : nat) (i : Fin (S k)) (s : nat)
    : IsIntegrable (pmeasure P) (fun x => etc_gt k Z enc arm m n i s x * Z (enc i s) x)
      * (expectation P (fun x => etc_gt k Z enc arm m n i s x * Z (enc i s) x)
         = expectation P (etc_gt k Z enc arm m n i s) * mu i).
  Proof.
    pose proof (integrable_etc_gt P k Z mZ enc arm m n i s). pose proof (iZ i s).
    (* As in [UCBDecomposition]: the identity through continuity. *)
    simple refine (let q := independent_product P _ _
                     (etc_gt_independent P k Z mZ hZ enc henc arm m hcount n i s
                        (fun y => y) (fun y => y) _ _) in _).
    2: exact (fst q, snd q @ ap _ (hmu i s)).
    exact (measurable_of_continuity_pt (fun y => y) continuity_pt_id).
  Qed.

  (** Lemma 4.5 for ETC: the regret [n μ_* - E [Σ_{t<n} X_t]] is the
      pseudo-regret [Σ_i Δ_i E T_i(n)]. *)
  Theorem etc_regret_decomposition `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : !HasTrChoice 0 nat} {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X}
      (P : (X -> HProp) -> R) `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (k : nat)
      (Z : nat -> X -> R) (mZ : forall j, IsMeasurableMap (Z j)) (hZ : IndependentRVSeq P Z)
      (enc : Fin (S k) -> nat -> nat)
      (henc : forall i s j r, enc i s = enc j r -> ((i = j) * (s = r))%type) (mu : Fin (S k) -> R)
      (iZ : forall i s, IsIntegrable (pmeasure P) (Z (enc i s)))
      (hmu : forall i s, expectation P (Z (enc i s)) = mu i) (arm : nat -> Fin (S k)) (m : nat)
      (hcount : forall i, sum_range (fun t => ind (arm t = i)) (m * S k)%nat = INR m)
      (best : Fin (S k)) (n : nat)
    : INR n * mu best
        - expectation P (run_total Z enc (fun x => etc_choice arm m (fun i s => Z (enc i s) x)) n)
      = sum_fin (S k) (fun i => gap mu best i
          * expectation P (fun x =>
              INR (play_counts (etc_choice arm m (fun i s => Z (enc i s) x)) n i))).
  Proof.
    exact (stack_regret_decomposition P k Z enc mu
             (fun x => etc_choice arm m (fun i s => Z (enc i s) x))
             (integrable_etc_gt P k Z mZ enc arm m) (expect_etc_gt P k Z mZ hZ enc henc mu iZ hmu arm m hcount) best n).
  Qed.

End Decomposition.

(** * 2. Theorem 6.1 for the regret *)

Section Bound.

  (** Theorem 6.1: for [n ≥ m (k + 1)], ETC's regret is at most
      [m Σ_i Δ_i + (n - m (k + 1)) Σ_i Δ_i e^{-m Δ_i² / 4}]. *)
  Theorem etc_regret_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : !HasTrChoice 0 nat} {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X}
      (P : (X -> HProp) -> R) `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (k : nat)
      (Z : nat -> X -> R) (mZ : forall j, IsMeasurableMap (Z j)) (hZ : IndependentRVSeq P Z)
      (enc : Fin (S k) -> nat -> nat)
      (henc : forall i s j r, enc i s = enc j r -> ((i = j) * (s = r))%type) (mu : Fin (S k) -> R)
      (iZ : forall i s, IsIntegrable (pmeasure P) (Z (enc i s)))
      (hmu : forall i s, expectation P (Z (enc i s)) = mu i) (best : Fin (S k))
      (hbest : forall j, mu j ≤ mu best)
      (hsg : forall i s, SubGaussian P (fun x => Z (enc i s) x - mu i) 1) (arm : nat -> Fin (S k))
      (m : nat) (hm : (0 < m)%nat)
      (hcount : forall i, sum_range (fun t => ind (arm t = i)) (m * S k)%nat = INR m)
      (n : nat) (hn : (m * S k <= n)%nat)
    : INR n * mu best
        - expectation P (run_total Z enc (fun x => etc_choice arm m (fun i s => Z (enc i s) x)) n)
      ≤ INR m * sum_fin (S k) (gap mu best)
        + (INR n - INR (m * S k)%nat)
          * sum_fin (S k) (fun i => gap mu best i
                                    * exp (- (INR m * (gap mu best i * gap mu best i)) / 4)).
  Proof.
    rewrite (etc_regret_decomposition P k Z mZ hZ enc henc mu iZ hmu arm m hcount best n).
    pose proof (etc_regret_fin_argmax P k mu best hbest arm (sched_reward arm Z enc)
                  (fun t => mZ _)
                  (independent_seq_inj P Z hZ
                     (fun t => enc (arm t) (play_counts (sched_choice arm) t (arm t)))
                     (sched_inj arm enc henc))
                  (fun t => hsg (arm t) _) m hm hcount n hn) as r.
    refine (Rle_rewrite_l _ r). apply sum_fin_ext; intro i. apply ap.
    apply ap. apply path_forall; intro x. exact (etc_count_stack arm m Z enc hcount n i x).
  Qed.

End Bound.

(** * 3. Examples *)

(** ETC's total reward on one arm whose [s]-th reward is [1]. *)
Example etc_run_total_ones `{lem : ExcludedMiddle} `{ua : Univalence} {X : Type} (x : X)
  : run_total (fun _ _ => 1) (fun _ s => s)
      (fun x => etc_choice (k := 0) (fun _ => inr tt) 1 (fun i s => (1 : R))) 2 x = 1 + 1.
Proof. unfold run_total, stack_reward. change (0 + 1 + 1 = 1 + 1). cring_paths. Qed.
