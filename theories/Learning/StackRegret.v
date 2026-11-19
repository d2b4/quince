(** The regret decomposition, Lemma 4.5, for any policy on the
    reward-stack model whose events [{s < T_i(n)}] are independent of
    the entries [X_{s,i}]: when [E[1{s < T_i(n)} X_{s,i}] =
    μ_i P(s < T_i(n))] for every arm [i] and count [s],
    [E [Σ_{t<n} X_t] = Σ_i μ_i E T_i(n)] ([stack_expected_reward]) and the
    regret [n μ_* - E [Σ_{t<n} X_t]] is the pseudo-regret
    [Σ_i Δ_i E T_i(n)] ([stack_regret_decomposition]). The choice [ch x]
    may depend on the outcome [x] in any way; the hypotheses [ig] and
    [hp], the product formula above, are the policy's to prove
    ([UCBEntry], [ETCEntry]).

    Original, following Lattimore and Szepesvári, Bandit Algorithms
    (Cambridge University Press, 2020), authors' free online edition:
    Lemma 4.5, p. 62, and its proof, p. 63; the reward-stack model,
    section 4.6, p. 65. The sum over rounds is a sum over the stacks
    ([StackRun.stack_reward_below]). The book's lemma is for any policy,
    a kernel on the history (Definition 4.7, p. 64), on any stochastic
    bandit with finite or countable arms; here the arms are [Fin (S k)],
    the run is on the stack model, and [best] may be any arm, where the
    book has [μ_* = max_i μ_i] ((4.1), p. 60). The rest is the map's
    row (b4c).

    Contents:
    1. The run at an outcome
    2. Lemma 4.5
    3. Examples

    Layer: Learning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets RangeSum Notations CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Combinatorics Require Import FiniteSumRing ListSum.
From Quince.Measure Require Import SigmaAlgebra Integrable IntegralLinear.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation VarianceSum.
From Quince.Learning Require Import ExploreCommit UCB StackRun.

Local Open Scope hierarchy_scope.

(** * 1. The run at an outcome *)

Section Outcome.

  (** [T_i(n)] at the outcome [x], the choice [ch x] run on the stacks
      [s ↦ Z (enc i s) x]. *)
  Definition run_count
      {X : Type} {k : nat} (ch : X -> nat -> (Fin (S k) -> nat) -> Fin (S k))
      (n : nat) (i : Fin (S k)) (x : X) : nat := play_counts (ch x) n i.

  (** [Σ_{t<n} X_t] at the outcome [x]. *)
  Definition run_total
      {X : Type} {k : nat} (Z : nat -> X -> R) (enc : Fin (S k) -> nat -> nat)
      (ch : X -> nat -> (Fin (S k) -> nat) -> Fin (S k)) (n : nat) (x : X) : R
    := sum_range (stack_reward (ch x) (fun i s => Z (enc i s) x)) n.

End Outcome.

(** * 2. Lemma 4.5 *)

Section Decomposition.

  Lemma run_count_sum_ind `{ua : Univalence}
      {X : Type} (k : nat) (ch : X -> nat -> (Fin (S k) -> nat) -> Fin (S k))
      (n : nat) (i : Fin (S k))
    : (fun x => INR (run_count ch n i x))
      = fun x => sum_range (fun s => ind (s < run_count ch n i x)%nat) n.
  Proof.
    apply path_forall; intro x. exact (count_ind_sum _ n (play_counts_le _ n i)).
  Qed.

  Lemma integrable_run_count `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (k : nat)
      (ch : X -> nat -> (Fin (S k) -> nat) -> Fin (S k))
      (ig : forall n i s, IsIntegrable (pmeasure P) (fun x => ind (s < run_count ch n i x)%nat))
      (n : nat) (i : Fin (S k))
    : IsIntegrable (pmeasure P) (fun x => INR (run_count ch n i x)).
  Proof.
    rewrite (run_count_sum_ind k ch).
    exact (integrable_sum_range P (fun s x => ind (s < run_count ch n i x)%nat) (ig n i) n).
  Qed.

  (** [E [Σ_{t<n} X_t] = Σ_i μ_i E T_i(n)]. *)
  Theorem stack_expected_reward `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (k : nat) (Z : nat -> X -> R)
      (enc : Fin (S k) -> nat -> nat) (mu : Fin (S k) -> R)
      (ch : X -> nat -> (Fin (S k) -> nat) -> Fin (S k))
      (ig : forall n i s, IsIntegrable (pmeasure P) (fun x => ind (s < run_count ch n i x)%nat))
      (hp : forall n i s,
        IsIntegrable (pmeasure P) (fun x => ind (s < run_count ch n i x)%nat * Z (enc i s) x)
        * (expectation P (fun x => ind (s < run_count ch n i x)%nat * Z (enc i s) x)
           = expectation P (fun x => ind (s < run_count ch n i x)%nat) * mu i))
      (n : nat)
    : expectation P (run_total Z enc ch n)
      = sum_fin (S k) (fun i => mu i * expectation P (fun x => INR (run_count ch n i x))).
  Proof.
    set (g := fun i s x => ind (s < run_count ch n i x)%nat * Z (enc i s) x).
    assert (e : run_total Z enc ch n
                = fun x => sum_fin (S k) (fun i => sum_range (fun s => g i s x) n)).
    { apply path_forall; intro x. exact (stack_reward_below (ch x) _ n). }
    rewrite e.
    assert (igs : forall i, IsIntegrable (pmeasure P) (fun x => sum_range (fun s => g i s x) n))
      by (intro i; exact (integrable_sum_range P (g i) (fun s => fst (hp n i s)) n)).
    refine (integral_sum_fin (pmeasure P) (S k) _ igs @ _).
    apply sum_fin_ext; intro i.
    change (expectation P (fun x => sum_range (fun s => g i s x) n)
            = mu i * expectation P (fun x => INR (run_count ch n i x))).
    rewrite (expectation_sum_range P (g i) (fun s => fst (hp n i s)) n).
    refine (fold_range_ext _ _ _
              (fun s => expectation P (fun x => ind (s < run_count ch n i x)%nat) * mu i) n
              (fun s _ => snd (hp n i s)) @ _).
    refine ((sum_range_mult_r (mu i) _ n)^ @ _).
    rewrite <- (expectation_sum_range P _ (ig n i) n), <- (run_count_sum_ind k ch).
    exact (Rmult_comm _ _).
  Qed.

  (** [Σ_i E T_i(n) = n]. *)
  Lemma expect_run_counts_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (k : nat)
      (ch : X -> nat -> (Fin (S k) -> nat) -> Fin (S k))
      (ig : forall n i s, IsIntegrable (pmeasure P) (fun x => ind (s < run_count ch n i x)%nat))
      (n : nat)
    : sum_fin (S k) (fun i => expectation P (fun x => INR (run_count ch n i x))) = INR n.
  Proof.
    refine ((integral_sum_fin (pmeasure P) (S k) _ (integrable_run_count P k ch ig n))^ @ _).
    refine (ap (expectation P) (path_forall _ _ (fun x => play_counts_sum (ch x) n)) @ _).
    exact (expectation_const P _).
  Qed.

  (** Lemma 4.5: the regret [n μ_* - E [Σ_{t<n} X_t]] is the
      pseudo-regret [Σ_i Δ_i E T_i(n)]. *)
  Theorem stack_regret_decomposition `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (k : nat) (Z : nat -> X -> R)
      (enc : Fin (S k) -> nat -> nat) (mu : Fin (S k) -> R)
      (ch : X -> nat -> (Fin (S k) -> nat) -> Fin (S k))
      (ig : forall n i s, IsIntegrable (pmeasure P) (fun x => ind (s < run_count ch n i x)%nat))
      (hp : forall n i s,
        IsIntegrable (pmeasure P) (fun x => ind (s < run_count ch n i x)%nat * Z (enc i s) x)
        * (expectation P (fun x => ind (s < run_count ch n i x)%nat * Z (enc i s) x)
           = expectation P (fun x => ind (s < run_count ch n i x)%nat) * mu i))
      (best : Fin (S k)) (n : nat)
    : INR n * mu best - expectation P (run_total Z enc ch n)
      = sum_fin (S k) (fun i => gap mu best i
                                * expectation P (fun x => INR (run_count ch n i x))).
  Proof.
    rewrite (stack_expected_reward P k Z enc mu ch ig hp), <- (expect_run_counts_sum P k ch ig).
    rewrite (sum_fin_mult_r (mu best)), sum_fin_minus.
    apply sum_fin_ext; intro i. unfold gap. cring_paths.
  Qed.

End Decomposition.

(** * 3. Examples *)

(** One arm that is always played: [T(n) = n]. *)
Example run_count_one_arm {X : Type} (ch : X -> nat -> (Fin 1 -> nat) -> Fin 1) (n : nat) (x : X)
  : run_count ch n (inr tt) x = n.
Proof.
  unfold run_count. induction n as [| n IH]; [reflexivity |].
  cbn [play_counts]. unfold bump.
  destruct (ch x n (play_counts (ch x) n)) as [[] | []].
  destruct (dec _) as [_ | q]; [exact (ap S IH) | elim (q idpath)].
Qed.

(** One arm whose [s]-th reward is [1]: the first [n] rounds pay [n]. *)
Example run_total_ones `{ua : Univalence}
    {X : Type} (ch : X -> nat -> (Fin 1 -> nat) -> Fin 1) (x : X)
  : run_total (fun _ _ => 1) (fun _ s => s) ch 2 x = 1 + 1.
Proof. unfold run_total, stack_reward. change (0 + 1 + 1 = 1 + 1). cring_paths. Qed.
