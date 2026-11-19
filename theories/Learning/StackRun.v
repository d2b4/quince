(** A bandit run on the reward-stack model. A policy given by its
    choice [ch t c], the arm played in round [t + 1] when the counts
    after [t] rounds are [c], plays arm [A_t = ch t (T(t))] and
    receives [X_t = y_{A_t} (T_{A_t}(t))], the next unread entry of
    that arm's stack. The rewards of the first [n] rounds sum to the
    first [T_i(n)] entries of each stack:
    [Σ_{t<n} X_t = Σ_i Σ_{s<T_i(n)} y_i s = Σ_i Σ_{s<n} 1{s < T_i(n)} y_i s]
    ([stack_reward_below]), the step of Lemma 4.5 that turns a sum over
    rounds into a sum over arms.

    Original, following Lattimore and Szepesvári, Bandit Algorithms
    (Cambridge University Press, 2020), authors' free online edition:
    the reward-stack model, [X_t = X_{T_{A_t}(t), A_t}], section 4.6,
    p. 65, and the proof of Lemma 4.5, p. 63, which introduces the
    indicators [1{A_t = a}]; here the indicators are [1{s < T_i(n)}],
    the form the stack model's independence needs. The book counts rounds
    and entries from [1], and its [T_{A_t}(t)] includes round [t]; here
    both count from [0] and [T_{A_t}(t)] is the count before the round,
    which names the same entry. A policy here reads the round and the
    counts, where the book's reads the history.

    Contents:
    1. Sums below a count
    2. The run
    3. Rewards as sums over arms
    4. Counts and plays
    5. Examples

    Layer: Learning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets RangeSum Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived.
From Quince.Combinatorics Require Import FiniteSum ListSum.
From Quince.Learning Require Import ExploreCommit UCB.

Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. Sums below a count *)

(** For [c ≤ N], [Σ_{s<c} g s = Σ_{s<N} 1{s < c} g s]. *)
Lemma sum_range_below (g : nat -> R) (c N : nat) (h : (c <= N)%nat)
  : sum_range g c = sum_range (fun s => ind (s < c)%nat * g s) N.
Proof.
  assert (eN : N = (c + (N - c))%nat) by exact (nat_add_sub_r_cancel h)^.
  set (d := (N - c)%nat) in *. clearbody d. rewrite eN. clear eN h.
  rewrite sum_range_add.
  assert (e1 : sum_range (fun s => ind (s < c)%nat * g s) c = sum_range g c).
  { apply fold_range_ext. intros s ls. rewrite (ind_in _ ls). exact (Rmult_1_l _). }
  assert (e2 : sum_range (fun s => ind (c + s < c)%nat * g (c + s)%nat) d = 0).
  { refine (fold_range_ext _ _ _ (fun _ => 0) d _ @ fold_range_unit (IsMonoid0 := R_plus_monoid) d).
    intros s _.
    assert (nl : ~ (c + s < c)%nat).
    { intro l. exact (lt_irrefl c (lt_leq_lt_trans (leq_add_r c s) l)). }
    rewrite (ind_out _ nl). cring_paths. }
  rewrite e1, e2. symmetry. exact (Rplus_0_r _).
Qed.

(** For [c ≤ N], [c = Σ_{s<N} 1{s < c}]. *)
Lemma count_ind_sum (c N : nat) (h : (c <= N)%nat)
  : INR c = sum_range (fun s => ind (s < c)%nat) N.
Proof.
  refine (_ @ sum_range_below (fun _ => (1 : R)) c N h @ _).
  - induction c as [| c IH]; [reflexivity |].
    change (1 + INR c = sum_range (fun _ => (1 : R)) c + 1).
    rewrite (IH (leq_trans (leq_succ_r (leq_refl c)) h)). exact (Rplus_comm _ _).
  - apply fold_range_ext. intros s _. exact (Rmult_1_r _).
Qed.

(** * 2. The run *)

Section Run.

  Context {k : nat} (ch : nat -> (Fin (S k) -> nat) -> Fin (S k)).

  (** [T_i(t)], the number of plays of arm [i] in the first [t] rounds. *)
  Fixpoint play_counts (t : nat) : Fin (S k) -> nat
    := match t with
       | O => fun _ => O
       | S t => bump (play_counts t) (ch t (play_counts t))
       end.

  (** [A_t], the arm played in round [t + 1]. *)
  Definition play_arm (t : nat) : Fin (S k) := ch t (play_counts t).

  (** [X_t], the reward of round [t + 1]: the next entry of [A_t]'s stack. *)
  Definition stack_reward (y : Fin (S k) -> nat -> R) (t : nat) : R
    := y (play_arm t) (play_counts t (play_arm t)).

  Lemma bump_ge (c : Fin (S k) -> nat) (a i : Fin (S k)) : (c i <= bump c a i)%nat.
  Proof.
    unfold bump; destruct (dec (i = a)); [exact (leq_succ_r (leq_refl _)) | exact (leq_refl _)].
  Qed.

  Lemma play_counts_le (t : nat) (i : Fin (S k)) : (play_counts t i <= t)%nat.
  Proof.
    induction t as [|t IH].
    - exact _.
    - cbn [play_counts]. exact (leq_trans (bump_le _ _ _) (leq_succ IH)).
  Qed.

  Theorem play_counts_sum (t : nat)
    : sum_fin (S k) (fun i => INR (play_counts t i)) = INR t.
  Proof.
    induction t as [|t IH].
    - exact (sum_fin_zero (S k)).
    - cbn [play_counts]. refine (sum_fin_bump _ _ @ _).
      rewrite IH. exact (Rplus_comm _ _).
  Qed.

  (** * 3. Rewards as sums over arms *)

  (** One more play of [a] reads one more entry of [a]'s stack. *)
  Lemma stack_sum_bump (y : Fin (S k) -> nat -> R) (c : Fin (S k) -> nat) (a : Fin (S k))
    : sum_fin (S k) (fun i => sum_range (y i) (bump c a i))
      = sum_fin (S k) (fun i => sum_range (y i) (c i)) + y a (c a).
  Proof.
    refine (sum_fin_ext (S k) _
              (fun i => sum_range (y i) (c i) + (if dec (i = a) then y a (c a) else 0)) _
              @ sum_fin_plus (S k) _ _ @ ap (plus _) _).
    - intro i; unfold bump; destruct (dec (i = a)) as [p | _].
      + destruct p. reflexivity.
      + symmetry; exact (Rplus_0_r _).
    - refine (sum_fin_single (S k) _ a _ @ _).
      + intros j nj; destruct (dec (j = a)) as [p | _]; [elim (nj p) | reflexivity].
      + destruct (dec (a = a)) as [_ | na]; [reflexivity | elim (na idpath)].
  Qed.

  (** [Σ_{t<n} X_t = Σ_i Σ_{s<T_i(n)} y_i s]. *)
  Theorem stack_reward_sum (y : Fin (S k) -> nat -> R) (n : nat)
    : sum_range (stack_reward y) n = sum_fin (S k) (fun i => sum_range (y i) (play_counts n i)).
  Proof.
    induction n as [| n IH].
    - exact (sum_fin_zero (S k))^.
    - change (sum_range (stack_reward y) n + stack_reward y n
              = sum_fin (S k) (fun i => sum_range (y i)
                                          (bump (play_counts n) (ch n (play_counts n)) i))).
      rewrite stack_sum_bump, IH. reflexivity.
  Qed.

  (** [Σ_{t<n} X_t = Σ_i Σ_{s<n} 1{s < T_i(n)} y_i s]. *)
  Corollary stack_reward_below (y : Fin (S k) -> nat -> R) (n : nat)
    : sum_range (stack_reward y) n
      = sum_fin (S k) (fun i => sum_range (fun s => ind (s < play_counts n i)%nat * y i s) n).
  Proof.
    refine (stack_reward_sum y n @ sum_fin_ext (S k) _ _ _).
    intro i. exact (sum_range_below (y i) _ n (play_counts_le n i)).
  Qed.

  (** * 4. Counts and plays *)

  (** [T_i(n) = Σ_{t<n} 1{A_t = i}]. *)
  Lemma play_counts_ind (n : nat) (i : Fin (S k))
    : INR (play_counts n i) = sum_range (fun t => ind (play_arm t = i)) n.
  Proof.
    induction n as [| n IH]; [reflexivity |].
    change (INR (bump (play_counts n) (play_arm n) i)
            = sum_range (fun t => ind (play_arm t = i)) n + ind (play_arm n = i)).
    rewrite <- IH. unfold bump, ind. destruct (dec (i = play_arm n)) as [p | np].
    - destruct (dec (play_arm n = i)) as [_ | q]; [| elim (q p^)]. exact (Rplus_comm _ _).
    - destruct (dec (play_arm n = i)) as [q | _]; [elim (np q^) |]. symmetry. exact (Rplus_0_r _).
  Qed.

  Lemma play_counts_mono (t d : nat) (i : Fin (S k))
    : (play_counts t i <= play_counts (t + d) i)%nat.
  Proof.
    induction d as [| d IH].
    - rewrite nat_add_zero_r. exact (leq_refl _).
    - rewrite nat_add_succ_r. cbn [play_counts].
      exact (leq_trans IH (bump_ge _ _ _)).
  Qed.

  (** A later round has more plays of the arm played now. *)
  Lemma play_counts_lt (t t' : nat) (lt : (t < t')%nat)
    : (play_counts t (play_arm t) < play_counts t' (play_arm t))%nat.
  Proof.
    assert (e : t' = (S t + (t' - S t))%nat) by exact (nat_add_sub_r_cancel lt)^.
    rewrite e. refine (leq_trans _ (play_counts_mono (S t) _ _)).
    cbn [play_counts]. unfold bump, play_arm.
    destruct (dec (ch t (play_counts t) = ch t (play_counts t))) as [_ | q];
      [exact (leq_refl _) | elim (q idpath)].
  Qed.

  (** Arm [i]'s rewards in the first [n] rounds are its first [T_i(n)] entries. *)
  Theorem stack_reward_arm (y : Fin (S k) -> nat -> R) (n : nat) (i : Fin (S k))
    : sum_range (fun t => ind (play_arm t = i) * stack_reward y t) n
      = sum_range (y i) (play_counts n i).
  Proof.
    induction n as [| n IH]; [reflexivity |].
    change (sum_range (fun t => ind (play_arm t = i) * stack_reward y t) n
              + ind (play_arm n = i) * stack_reward y n
            = sum_range (y i) (bump (play_counts n) (play_arm n) i)).
    rewrite IH. unfold bump, ind, stack_reward. destruct (dec (i = play_arm n)) as [p | np].
    - rewrite <- p. destruct (dec (i = i)) as [_ | q]; [| elim (q idpath)].
      rewrite Rmult_1_l. reflexivity.
    - destruct (dec (play_arm n = i)) as [q | _]; [elim (np q^) |].
      change (sum_range (y i) (play_counts n i) + 0 * stack_reward y n
              = sum_range (y i) (play_counts n i)).
      cring_paths.
  Qed.

End Run.

(** Runs whose choices agree in the first [n] rounds agree on the counts. *)
Lemma play_counts_ext {k : nat} (ch ch' : nat -> (Fin (S k) -> nat) -> Fin (S k)) (n : nat)
  (h : forall t c, (t < n)%nat -> ch t c = ch' t c)
  : play_counts ch n = play_counts ch' n.
Proof.
  induction n as [| n IH]; [reflexivity |].
  cbn [play_counts].
  rewrite (IH (fun t c l => h t c (leq_succ_r l))), (h n _ (leq_refl _)). reflexivity.
Qed.

(** * 5. Examples *)

(** Alternating two arms: after three rounds the first arm has two plays. *)
Example play_counts_alternate
  : play_counts (k := 1) (fun t _ => if dec (t = 1%nat) then inr tt else inl (inr tt)) 3
      (inl (inr tt)) = 2%nat.
Proof. reflexivity. Qed.

Example play_arm_alternate
  : play_arm (k := 1) (fun t _ => if dec (t = 1%nat) then inr tt else inl (inr tt)) 1 = inr tt.
Proof. reflexivity. Qed.

(** One arm whose [s]-th reward is [s]: round [3] reads entry [2]. *)
Example stack_reward_one_arm
  : stack_reward (k := 0) (fun _ _ => inr tt) (fun _ s => INR s) 2 = INR 2.
Proof. reflexivity. Qed.

End Classical.
