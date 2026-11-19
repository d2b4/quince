(** UCB on the reward-stack model reads each arm's stack only below its
    count. UCB is a [StackRun] run ([ucb_reward_below]), and runs on two
    tables that agree below [s] in arm [i]'s stack and below [n] in the
    others have the same event [{s < T_i(n)}] ([ucb_count_gt_local]):
    whether arm [i] reads its [s]-th entry in [n] rounds is decided
    before that entry is read.

    Original, following Lattimore and Szepesvári, Bandit Algorithms
    (Cambridge University Press, 2020), authors' free online edition:
    the reward-stack model, section 4.6, p. 65, and the proof of
    Lemma 4.5, p. 63, which uses that the reward of round [t] has mean
    [μ_{A_t}] given [A_t]; here that is the locality of the run.

    Contents:
    1. UCB as a stack run
    2. Runs on tables that agree below the counts
    3. Examples

    Layer: Learning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets RangeSum Operations Notations.
From Quince.Reals Require Import Axioms.
From Quince.Combinatorics Require Import ListSum.
From Quince.Learning Require Import ExploreCommit UCB StackRun.

Local Open Scope hierarchy_scope.

(** * 1. UCB as a stack run *)

Section Local.

  (** [X_t = y_{A_t} (T_{A_t}(t))], UCB's reward in round [t + 1]. *)
  Definition ucb_reward `{lem : ExcludedMiddle} `{ua : Univalence}
      {k : nat} (delta : R) (y : Fin (S k) -> nat -> R) (t : nat) : R
    := y (ucb_arm delta y t) (ucb_counts delta y t (ucb_arm delta y t)).

  Lemma ucb_counts_play `{lem : ExcludedMiddle} `{ua : Univalence}
      {k : nat} (delta : R) (y : Fin (S k) -> nat -> R) (t : nat)
    : ucb_counts delta y t = play_counts (fun _ => ucb_choice delta y) t.
  Proof.
    induction t as [| t IH]; [reflexivity |].
    cbn [ucb_counts play_counts]. rewrite IH. reflexivity.
  Qed.

  Lemma ucb_reward_stack `{lem : ExcludedMiddle} `{ua : Univalence}
      {k : nat} (delta : R) (y : Fin (S k) -> nat -> R) (t : nat)
    : ucb_reward delta y t = stack_reward (fun _ => ucb_choice delta y) y t.
  Proof. unfold ucb_reward, ucb_arm, stack_reward, play_arm. rewrite (ucb_counts_play delta). reflexivity. Qed.

  (** [Σ_{t<n} X_t = Σ_i Σ_{s<n} 1{s < T_i(n)} y_i s]. *)
  Lemma ucb_reward_below `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {k : nat} (delta : R) (y : Fin (S k) -> nat -> R) (n : nat)
    : sum_range (ucb_reward delta y) n
      = sum_fin (S k) (fun i => sum_range (fun s => ind (s < ucb_counts delta y n i)%nat * y i s) n).
  Proof.
    rewrite (path_forall _ _ (ucb_reward_stack delta y)), stack_reward_below.
    apply sum_fin_ext. intro i. rewrite (ucb_counts_play delta). reflexivity.
  Qed.

  (** * 2. Runs on tables that agree below the counts *)

  (** [y] and [y'] agree at every entry of arm [j] below [b j]. *)
  Definition AgreeBelow {k : nat} (y y' : Fin (S k) -> nat -> R) (b : Fin (S k) -> nat) : Type
    := forall j r, (r < b j)%nat -> y j r = y' j r.

  (** UCB's choice reads each arm's stack only below its count. *)
  Lemma ucb_choice_local `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {k : nat} (delta : R) (y y' : Fin (S k) -> nat -> R) (c : Fin (S k) -> nat)
    (h : AgreeBelow y y' c)
    : ucb_choice delta y c = ucb_choice delta y' c.
  Proof.
    unfold ucb_choice.
    assert (e : (fun i => ucb_index delta y i (c i)) = (fun i => ucb_index delta y' i (c i))).
    { apply path_forall; intro i. unfold ucb_index, stack_mean.
      change (sum_range (y i) (c i)) with (fold_range plus 0 (y i) (c i)).
      rewrite (fold_range_ext _ _ (y i) (y' i) (c i) (h i)). reflexivity. }
    rewrite e. reflexivity.
  Qed.

  (** While the counts stay below [b], runs on tables agreeing below [b] agree. *)
  Lemma ucb_counts_local `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {k : nat} (delta : R) (y y' : Fin (S k) -> nat -> R) (b : Fin (S k) -> nat)
    (h : AgreeBelow y y' b) (t : nat) (hb : forall j, (ucb_counts delta y t j <= b j)%nat)
    : ucb_counts delta y t = ucb_counts delta y' t.
  Proof.
    induction t as [| t IH]; [reflexivity |].
    cbn [ucb_counts] in *.
    assert (hb' : forall j, (ucb_counts delta y t j <= b j)%nat)
      by exact (fun j => leq_trans (bump_ge _ _ j) (hb j)).
    assert (hc : AgreeBelow y y' (ucb_counts delta y t))
      by exact (fun j r lr => h j r (leq_trans lr (hb' j))).
    rewrite <- (IH hb'), (ucb_choice_local delta _ _ _ hc). reflexivity.
  Qed.

  (** [s] for arm [i], [n] for the others. *)
  Definition below_bound {k : nat} (i : Fin (S k)) (s n : nat) (j : Fin (S k)) : nat
    := if dec (j = i) then s else n.

  Lemma ucb_count_le_local `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {k : nat} (delta : R) (y y' : Fin (S k) -> nat -> R) (i : Fin (S k)) (s n : nat)
    (h : AgreeBelow y y' (below_bound i s n)) (hs : (ucb_counts delta y n i <= s)%nat)
    : (ucb_counts delta y' n i <= s)%nat.
  Proof.
    assert (hb : forall j, (ucb_counts delta y n j <= below_bound i s n j)%nat).
    { intro j. unfold below_bound. destruct (dec (j = i)) as [p | _].
      - destruct p. exact hs.
      - exact (ucb_counts_le _ _ _ _). }
    rewrite <- (ucb_counts_local delta y y' _ h n hb). exact hs.
  Qed.

  (** Whether arm [i] reads its [s]-th entry in [n] rounds depends only on
      the entries below [s] in its stack and below [n] in the others. *)
  Lemma ucb_count_gt_local `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {k : nat} (delta : R) (y y' : Fin (S k) -> nat -> R) (i : Fin (S k)) (s n : nat)
    (h : AgreeBelow y y' (below_bound i s n))
    : (s < ucb_counts delta y n i)%nat <-> (s < ucb_counts delta y' n i)%nat.
  Proof.
    assert (h' : AgreeBelow y' y (below_bound i s n)) by exact (fun j r l => (h j r l)^).
    split; intro l; apply (fst lt_iff_not_geq); intro g.
    - exact (snd lt_iff_not_geq l (ucb_count_le_local delta y' y i s n h' g)).
    - exact (snd lt_iff_not_geq l (ucb_count_le_local delta y y' i s n h g)).
  Qed.

End Local.

(** * 3. Examples *)

Example agree_below_refl {k : nat} (y : Fin (S k) -> nat -> R) (b : Fin (S k) -> nat)
  : AgreeBelow y y b
  := fun _ _ _ => idpath.

Example below_bound_self : below_bound (k := 1) (inr tt) 2 5 (inr tt) = 2%nat.
Proof. reflexivity. Qed.

Example below_bound_other : below_bound (k := 1) (inr tt) 2 5 (inl (inr tt)) = 5%nat.
Proof. reflexivity. Qed.

(** With one arm whose [s]-th reward is [s], round [t + 1] pays [t]. *)
Example ucb_reward_one_arm `{lem : ExcludedMiddle} `{ua : Univalence} (delta : R) (t : nat)
  : ucb_reward (k := 0) delta (fun _ s => INR s) t = INR t.
Proof. unfold ucb_reward. rewrite ucb_arm_one_arm, ucb_counts_one_arm. reflexivity. Qed.
