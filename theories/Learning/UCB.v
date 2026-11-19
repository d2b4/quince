(** The upper confidence bound policy UCB(δ) on a table of rewards, and
    the deterministic half of its analysis. Arm [i]'s [s]-th reward is
    [y i s]; after [s] plays its mean is [μ̂_{i s}] and its index is
    [μ̂_{i s} + √(2 ln (1/δ) / s)]. In each round UCB plays an arm not
    yet played if there is one, and otherwise an arm whose index at its
    current count is largest. [ucb_counts y t i] is the number of plays
    of arm [i] in the first [t] rounds; the counts sum to [t]. The good
    event lemma: if the best arm's index is above [μ_*] at every count
    [1 ≤ s ≤ n], and arm [i]'s index at count [u ≥ 1] is below [μ_*],
    then arm [i] is played at most [u] times in [n] rounds.

    Original, following Lattimore and Szepesvári, Bandit Algorithms
    (Cambridge University Press, 2020), authors' free online edition:
    Algorithm 3 and the index (7.2), p. 103; the reward-stack model,
    [X_t = X_{T_{A_t}(t), A_t}], and the good event [G_i] with
    [T_i(n) ≤ u_i] on it, in the proof of Theorem 7.1, pp. 105-106 (read
    on the rendered pages). The book's index is [∞] at count [0]; here an
    unplayed arm is played first, which is the same choice. Ties are
    broken by [fin_argmax], where the book breaks them arbitrarily.

    Contents:
    1. The run
    2. Counting plays
    3. The good event
    4. Examples

    Layer: Learning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets RangeSum Operations Notations CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities.
From Quince.Analysis Require Import Ln Sqrt FiniteArgmax.
From Quince.Combinatorics Require Import FiniteSum ListSum.

Local Open Scope hierarchy_scope.

(** * 1. The run *)

Section Run.

  Context {k : nat} (delta : R).

  (** The mean of arm [i]'s first [s] rewards. *)
  Definition stack_mean `{lem : ExcludedMiddle} `{ua : Univalence}
      (y : Fin (S k) -> nat -> R) (i : Fin (S k)) (s : nat) : R
    := sum_range (y i) s / INR s.

  (** The index of arm [i] after [s] plays. *)
  Definition ucb_index `{lem : ExcludedMiddle} `{ua : Univalence}
      (y : Fin (S k) -> nat -> R) (i : Fin (S k)) (s : nat) : R
    := stack_mean y i s + sqrt (2 * ln (/ delta) / INR s).

  (** [1] on the arms with count [0]. *)
  Definition unplayed (c : Fin (S k) -> nat) (i : Fin (S k)) : R
    := if dec (c i = 0%nat) then 1 else 0.

  (** The arm played when the counts are [c]: an unplayed one if there
      is one, else one whose index is largest. *)
  Definition ucb_choice `{lem : ExcludedMiddle} `{ua : Univalence}
      (y : Fin (S k) -> nat -> R) (c : Fin (S k) -> nat) : Fin (S k)
    := let z := (fin_argmax k (unplayed c)).1 in
       if dec (c z = 0%nat) then z else (fin_argmax k (fun i => ucb_index y i (c i))).1.

  (** The counts after one more play of [a]. *)
  Definition bump (c : Fin (S k) -> nat) (a : Fin (S k)) (i : Fin (S k)) : nat
    := if dec (i = a) then S (c i) else c i.

  (** The number of plays of each arm in the first [t] rounds. *)
  Fixpoint ucb_counts `{lem : ExcludedMiddle} `{ua : Univalence}
      (y : Fin (S k) -> nat -> R) (t : nat) : Fin (S k) -> nat
    := match t with
       | O => fun _ => O
       | S t => bump (ucb_counts y t) (ucb_choice y (ucb_counts y t))
       end.

  (** The arm played in round [t + 1]. *)
  Definition ucb_arm `{lem : ExcludedMiddle} `{ua : Univalence}
      (y : Fin (S k) -> nat -> R) (t : nat) : Fin (S k)
    := ucb_choice y (ucb_counts y t).

  (** * 2. Counting plays *)

  Lemma bump_le (c : Fin (S k) -> nat) (a i : Fin (S k)) : (bump c a i <= S (c i))%nat.
  Proof. unfold bump; destruct (dec (i = a)); [exact _ | exact _]. Qed.

  Lemma bump_out (c : Fin (S k) -> nat) (a i : Fin (S k)) (n : i <> a) : bump c a i = c i.
  Proof. unfold bump; destruct (dec (i = a)) as [p | _]; [elim (n p) | reflexivity]. Qed.

  Lemma sum_fin_bump `{ua : Univalence} (c : Fin (S k) -> nat) (a : Fin (S k))
    : sum_fin (S k) (fun i => INR (bump c a i)) = sum_fin (S k) (fun i => INR (c i)) + 1.
  Proof.
    refine (sum_fin_ext (S k) _ (fun i => INR (c i) + (if dec (i = a) then 1 else 0)) _
              @ sum_fin_plus (S k) _ _ @ ap (plus _) _).
    - intro i; unfold bump; destruct (dec (i = a)).
      + exact (Rplus_comm _ _).
      + symmetry; exact (Rplus_0_r _).
    - refine (sum_fin_single (S k) _ a _ @ _).
      + intros j nj; destruct (dec (j = a)) as [p | _]; [elim (nj p) | reflexivity].
      + destruct (dec (a = a)) as [_ | na]; [reflexivity | elim (na idpath)].
  Qed.

  Theorem ucb_counts_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      (y : Fin (S k) -> nat -> R) (t : nat)
    : sum_fin (S k) (fun i => INR (ucb_counts y t i)) = INR t.
  Proof.
    induction t as [|t IH].
    - exact (sum_fin_zero (S k)).
    - cbn [ucb_counts]. refine (sum_fin_bump _ _ @ _).
      rewrite IH. exact (Rplus_comm _ _).
  Qed.

  Lemma ucb_counts_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (y : Fin (S k) -> nat -> R) (t : nat) (i : Fin (S k))
    : (ucb_counts y t i <= t)%nat.
  Proof.
    induction t as [|t IH].
    - exact _.
    - cbn [ucb_counts]. exact (leq_trans (bump_le _ _ _) (leq_succ IH)).
  Qed.

  (** * 3. The good event *)

  (** While some arm is unplayed, an unplayed arm is played. *)
  Lemma ucb_choice_unplayed `{lem : ExcludedMiddle} `{ua : Univalence}
      (y : Fin (S k) -> nat -> R) (c : Fin (S k) -> nat)
    (j : Fin (S k)) (hj : c j = 0%nat)
    : c (ucb_choice y c) = 0%nat.
  Proof.
    unfold ucb_choice.
    destruct (fin_argmax k (unplayed c)) as [z hz]; cbn.
    destruct (dec (c z = 0%nat)) as [p | np]; [exact p |].
    pose proof (hz j) as h. unfold unplayed in h.
    destruct (dec (c j = 0%nat)) as [_ | nj]; [| elim (nj hj)].
    destruct (dec (c z = 0%nat)) as [p | _]; [elim (np p) |].
    elim (Rlt_not_le _ _ Rlt_0_1 h).
  Qed.

  (** When an arm with count [u ≥ 1] is played, every arm has been
      played and the played arm's index is at least the best arm's. *)
  Lemma ucb_choice_played `{lem : ExcludedMiddle} `{ua : Univalence}
      (y : Fin (S k) -> nat -> R) (c : Fin (S k) -> nat)
    (b : Fin (S k)) (hc : (0 < c (ucb_choice y c))%nat)
    : (0 < c b)%nat * (ucb_index y b (c b) ≤ ucb_index y (ucb_choice y c) (c (ucb_choice y c))).
  Proof.
    unfold ucb_choice in *.
    destruct (fin_argmax k (unplayed c)) as [z hz]; cbn in *.
    destruct (dec (c z = 0%nat)) as [p | np].
    - rewrite p in hc. elim (lt_irrefl _ hc).
    - split; [| exact ((fin_argmax k (fun i => ucb_index y i (c i))).2 b)].
      pose proof (hz b) as hb. unfold unplayed in hb.
      destruct (dec (c b = 0%nat)) as [e | nb].
      + destruct (dec (c z = 0%nat)) as [p | _]; [elim (np p) |].
        elim (Rlt_not_le _ _ Rlt_0_1 hb).
      + revert nb; destruct (c b); intro nb; [elim (nb idpath) | exact _].
  Qed.

  Theorem ucb_good_event `{lem : ExcludedMiddle} `{ua : Univalence}
      (y : Fin (S k) -> nat -> R) (mu_best : R)
    (best i : Fin (S k)) (n u : nat) (hu : (0 < u)%nat)
    (h1 : forall s, (0 < s)%nat -> (s <= n)%nat -> mu_best < ucb_index y best s)
    (h2 : ucb_index y i u < mu_best)
    : (ucb_counts y n i <= u)%nat.
  Proof.
    enough (forall t, (t <= n)%nat -> (ucb_counts y t i <= u)%nat) as H
      by exact (H n (leq_refl n)).
    induction t as [|t IH]; intro ht.
    - exact _.
    - cbn [ucb_counts].
      pose proof (IH (leq_trans (leq_succ_r (leq_refl t)) ht)) as IHt.
      set (c := ucb_counts y t) in *.
      destruct (dec (i = ucb_choice y c)) as [p | np].
      2: { rewrite (bump_out c _ i np). exact IHt. }
      destruct (leq_dichotomy u (c i)) as [hui | hiu].
      2: { exact (leq_trans (bump_le _ _ _) hiu). }
      apply Empty_rec.
      pose proof (leq_antisym IHt hui) as e.
      assert (hc : (0 < c (ucb_choice y c))%nat) by (rewrite <- p, e; exact hu).
      destruct (ucb_choice_played y c best hc) as [hb hle].
      rewrite <- p, e in hle.
      refine (Rlt_not_le _ _ (Rlt_trans _ _ _ h2 (h1 (c best) hb _)) hle).
      exact (leq_trans (ucb_counts_le y t best)
               (leq_trans (leq_succ_r (leq_refl t)) ht)).
  Qed.

End Run.

(** * 4. Examples *)

Example stack_mean_const `{lem : ExcludedMiddle} `{ua : Univalence}
    : stack_mean (k := 0) (fun _ _ => 2) (inr tt) 1 = 2.
Proof.
  unfold stack_mean; cbn. cfield_paths. positivity.
Qed.

(** With [δ = 1] the bonus vanishes. *)
Example ucb_index_one `{lem : ExcludedMiddle} `{ua : Univalence}
    : ucb_index (k := 0) 1 (fun _ _ => 2) (inr tt) 1 = 2.
Proof.
  unfold ucb_index. rewrite stack_mean_const.
  assert (e : / 1 = (1 : R)).
  { cfield_paths. }
  rewrite e, ln_1.
  assert (z : (2 * 0) / INR 1 = (0 : R)).
  { cfield_paths. repeat split; positivity. }
  rewrite z, sqrt_0. exact (Rplus_0_r 2).
Qed.

Example unplayed_zero : unplayed (k := 1) (fun _ => 0%nat) (inr tt) = 1.
Proof. reflexivity. Qed.

Example bump_hit : bump (k := 1) (fun _ => 0%nat) (inr tt) (inr tt) = 1%nat.
Proof. reflexivity. Qed.

Example bump_miss : bump (k := 1) (fun _ => 0%nat) (inr tt) (inl (inr tt)) = 0%nat.
Proof. reflexivity. Qed.

Example ucb_choice_one_arm `{lem : ExcludedMiddle} `{ua : Univalence}
    (delta : R) (y : Fin 1 -> nat -> R) (c : Fin 1 -> nat)
  : ucb_choice delta y c = inr tt.
Proof. unfold ucb_choice; destruct (dec _); reflexivity. Qed.

Example ucb_arm_one_arm `{lem : ExcludedMiddle} `{ua : Univalence}
    (delta : R) (y : Fin 1 -> nat -> R) (t : nat)
  : ucb_arm delta y t = inr tt.
Proof. exact (ucb_choice_one_arm _ _ _). Qed.

(** With one arm, every round plays it. *)
Example ucb_counts_one_arm `{lem : ExcludedMiddle} `{ua : Univalence}
    (delta : R) (y : Fin 1 -> nat -> R) (t : nat)
  : ucb_counts (k := 0) delta y t (inr tt) = t.
Proof.
  induction t as [|t IH]; [reflexivity |].
  cbn [ucb_counts]. unfold bump.
  destruct (ucb_choice delta y (ucb_counts delta y t)) as [[] | []].
  destruct (dec _) as [_ | n]; [exact (ap S IH) | elim (n idpath)].
Qed.

(** With two arms, the first two rounds play each arm once. *)
Example ucb_counts_two_arms `{lem : ExcludedMiddle} `{ua : Univalence}
    (delta : R) (y : Fin 2 -> nat -> R) (i : Fin 2)
  : ucb_counts delta y 2 i = 1%nat.
Proof.
  cbn [ucb_counts].
  set (a1 := ucb_choice delta y (fun _ => 0%nat)).
  set (c1 := bump (fun _ => 0%nat) a1).
  assert (e1 : forall j, j <> a1 -> c1 j = 0%nat) by (intros j nj; exact (bump_out _ _ _ nj)).
  assert (e1' : c1 a1 = 1%nat).
  { unfold c1, bump. destruct (dec (a1 = a1)) as [_ | n]; [reflexivity | elim (n idpath)]. }
  assert (h2 : c1 (ucb_choice delta y c1) = 0%nat).
  { clearbody c1. destruct a1 as [[[] | []] | []].
    - exact (ucb_choice_unplayed delta y c1 (inr tt) (e1 _ (fun p => inl_ne_inr _ _ p^))).
    - exact (ucb_choice_unplayed delta y c1 (inl (inr tt)) (e1 _ (fun p => inl_ne_inr _ _ p))). }
  set (a2 := ucb_choice delta y c1) in *.
  clearbody a2 c1 a1. unfold bump.
  destruct i as [[[] | []] | []], a1 as [[[] | []] | []], a2 as [[[] | []] | []].
  all: destruct (dec _) as [p | np];
    first [ exact (ap S h2) | exact e1'
          | (rewrite h2 in e1'; elim (neq_nat_zero_succ _ e1'))
          | elim (np idpath) | elim (inl_ne_inr _ _ p) | elim (inr_ne_inl _ _ p) ].
Qed.
