(** Explore-then-commit on the reward-stack model. ETC plays the
    schedule [arm t] in its first [m (k + 1)] rounds and then the arm
    whose mean over its first [m] entries is largest ([etc_choice]).
    The schedule alone is a stack run too ([sched_choice]); its rewards
    [sched_reward t] read the entries [enc (arm t) (T_{arm t}(t))] of an
    injective [enc], a reindexing along an injection ([sched_inj]).
    When each arm has [m] plays in the schedule, [ExploreCommit]'s
    explore means on these rewards are the stack means at [m]
    ([explore_mean_stack]), and [ExploreCommit]'s counts are ETC's
    counts on the stacks ([etc_count_stack]).

    Original, following Lattimore and Szepesvári, Bandit Algorithms
    (Cambridge University Press, 2020), authors' free online edition:
    Algorithm 1, p. 92, and the
    reward-stack model, section 4.6, p. 65. The book's [k] arms are
    [Fin (S k)] here. Its schedule is [(t mod k) + 1] and its argmax
    breaks ties arbitrarily; here the schedule is any [arm] and ties go
    by [fin_argmax].

    Contents:
    1. The policy
    2. The schedule's rewards
    3. Examples

    Layer: Learning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets RangeSum Notations.
From Quince.Reals Require Import Axioms Archimedean.
From Quince.Analysis Require Import FiniteArgmax.
From Quince.Learning Require Import ExploreCommit UCB StackRun.

Local Open Scope hierarchy_scope.

(** * 1. The policy *)

Section Policy.

  Context {k : nat} (arm : nat -> Fin (S k)) (m : nat).

  (** The schedule: round [t + 1] plays [arm t]. *)
  Definition sched_choice (t : nat) (c : Fin (S k) -> nat) : Fin (S k) := arm t.

  (** The commit: an arm whose mean over its first [m] entries is largest. *)
  Definition stack_commit `{lem : ExcludedMiddle} `{ua : Univalence}
      (y : Fin (S k) -> nat -> R) : Fin (S k)
    := (fin_argmax k (fun i => stack_mean y i m)).1.

  (** ETC: the schedule for [m (k + 1)] rounds, then the commit. *)
  Definition etc_choice `{lem : ExcludedMiddle} `{ua : Univalence}
      (y : Fin (S k) -> nat -> R) (t : nat) (c : Fin (S k) -> nat)
    : Fin (S k)
    := if dec (t < m * S k)%nat then arm t else stack_commit y.

  (** In the explore phase ETC's counts are the schedule's. *)
  Lemma etc_counts_explore `{lem : ExcludedMiddle} `{ua : Univalence}
      (y : Fin (S k) -> nat -> R) (t : nat) (lt : (t <= m * S k)%nat)
    : play_counts (etc_choice y) t = play_counts sched_choice t.
  Proof.
    apply play_counts_ext. intros t' c l. unfold etc_choice, sched_choice.
    destruct (dec (t' < m * S k)%nat) as [_ | nl]; [reflexivity | elim (nl (leq_trans l lt))].
  Qed.

  Context (hcount : forall i, sum_range (fun t => ind (arm t = i)) (m * S k)%nat = INR m).

  (** The schedule plays each arm [m] times. *)
  Lemma sched_counts_end `{ua : Univalence}
      (i : Fin (S k)) : play_counts sched_choice (m * S k) i = m.
  Proof. apply INR_inj. rewrite (play_counts_ind _). exact (hcount i). Qed.

  (** After the explore phase ETC has played each arm at least [m] times. *)
  Lemma etc_counts_ge `{lem : ExcludedMiddle} `{ua : Univalence}
      (y : Fin (S k) -> nat -> R) (n : nat) (hn : (m * S k <= n)%nat)
    (i : Fin (S k))
    : (m <= play_counts (etc_choice y) n i)%nat.
  Proof.
    assert (e : n = (m * S k + (n - m * S k))%nat) by exact (nat_add_sub_r_cancel hn)^.
    rewrite e. refine (leq_trans _ (play_counts_mono _ _ _ _)).
    rewrite (etc_counts_explore y _ (leq_refl _)), sched_counts_end. exact (leq_refl _).
  Qed.

End Policy.

(** The schedule reads each entry of each stack at most once. *)
Lemma sched_inj {k : nat} (arm : nat -> Fin (S k)) (enc : Fin (S k) -> nat -> nat)
  (henc : forall i s j r, enc i s = enc j r -> ((i = j) * (s = r))%type) (t t' : nat)
  (e : enc (arm t) (play_counts (sched_choice arm) t (arm t))
       = enc (arm t') (play_counts (sched_choice arm) t' (arm t')))
  : t = t'.
Proof.
  destruct (henc _ _ _ _ e) as [p q]. rewrite <- p in q.
  destruct (nat_trichotomy t t') as [[l | r] | g].
  - pose proof (play_counts_lt (sched_choice arm) t t' l) as h.
    change (play_counts (sched_choice arm) t (arm t)
            < play_counts (sched_choice arm) t' (arm t))%nat in h.
    rewrite q in h. elim (lt_irrefl _ h).
  - exact r.
  - pose proof (play_counts_lt (sched_choice arm) t' t g) as h.
    change (play_counts (sched_choice arm) t' (arm t')
            < play_counts (sched_choice arm) t (arm t'))%nat in h.
    rewrite <- p, q in h. elim (lt_irrefl _ h).
Qed.

(** * 2. The schedule's rewards *)

Section Explore.

  Context `{Funext} {X : Type} {k : nat} (arm : nat -> Fin (S k)) (m : nat) (Z : nat -> X -> R)
    (enc : Fin (S k) -> nat -> nat).

  (** The schedule's reward in round [t + 1]: the next entry of [arm t]'s stack. *)
  Definition sched_reward (t : nat) (x : X) : R
    := stack_reward (sched_choice arm) (fun i s => Z (enc i s) x) t.

  Context (hcount : forall i, sum_range (fun t => ind (arm t = i)) (m * S k)%nat = INR m).

  (** [μ̂_i] is the mean of arm [i]'s first [m] entries. *)
  Lemma explore_mean_stack `{lem : ExcludedMiddle} `{ua : Univalence} (i : Fin (S k)) (x : X)
    : explore_mean k arm sched_reward m i x = stack_mean (fun i s => Z (enc i s) x) i m.
  Proof.
    unfold explore_mean, stack_mean.
    change (sum_range (fun t => ind (play_arm (sched_choice arm) t = i)
                                * stack_reward (sched_choice arm) (fun i s => Z (enc i s) x) t)
              (m * S k) / INR m
            = sum_range (fun s => Z (enc i s) x) m / INR m).
    rewrite (stack_reward_arm _), (sched_counts_end arm m hcount). reflexivity.
  Qed.

  Lemma commit_stack `{lem : ExcludedMiddle} `{ua : Univalence} (x : X)
    : commit k arm sched_reward m x = stack_commit m (fun i s => Z (enc i s) x).
  Proof.
    unfold commit, stack_commit.
    rewrite (path_forall _ _ (fun i => explore_mean_stack i x)). reflexivity.
  Qed.

  (** [ExploreCommit]'s [T_i(n)] is ETC's count on the stacks. *)
  Lemma etc_count_stack `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) (i : Fin (S k)) (x : X)
    : etc_count k arm m (commit k arm sched_reward m) n i x
      = INR (play_counts (etc_choice arm m (fun i s => Z (enc i s) x)) n i).
  Proof.
    rewrite (play_counts_ind _). unfold etc_count. apply fold_range_ext; intros t _.
    unfold play_arm, etc_choice, etc_action. rewrite commit_stack. reflexivity.
  Qed.

End Explore.

(** * 3. Examples *)

Example sched_choice_at : sched_choice (k := 1) (fun t => if dec (t = 0%nat) then inr tt
                                                           else inl (inr tt)) 0 (fun _ => 0%nat)
                          = inr tt.
Proof. reflexivity. Qed.

(** With one arm, the commit is that arm. *)
Example stack_commit_one `{lem : ExcludedMiddle} `{ua : Univalence}
    (m : nat) (y : Fin 1 -> nat -> R) : stack_commit m y = inr tt.
Proof. reflexivity. Qed.

(** One arm, explored once: round [3] is past the explore phase. *)
Example etc_choice_commit `{lem : ExcludedMiddle} `{ua : Univalence} (y : Fin 1 -> nat -> R)
  : etc_choice (k := 0) (fun _ => inr tt) 1 y 2 (fun _ => 0%nat) = stack_commit 1 y.
Proof. reflexivity. Qed.

(** One arm whose [s]-th entry is [s]: the schedule's round [3] reads entry [2]. *)
Example sched_reward_one_arm
  : sched_reward (X := Unit) (k := 0) (fun _ => inr tt) (fun j _ => INR j) (fun _ s => s) 2 tt
    = INR 2.
Proof. reflexivity. Qed.
