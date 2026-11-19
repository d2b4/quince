(** The optimal arms keep a positive share along exact softmax policy
    gradient on a bandit, from any start and for any step [0 < η < 2].
    Write [π_t(A⋆)] for the summed weight of the arms with the optimal
    reward. Once the value has passed every sub-optimal reward
    (BanditEventually), at a time [t₁], each step raises the scores of
    the optimal arms and lowers the others, so [π_t(A⋆)] increases
    after [t₁]; before it there are finitely many positive values. So
    [inf_t π_t(A⋆) > 0], Mei et al.'s lemma 5 in the form of their
    remark on non-unique optimal actions. BanditLower draws the rate.
    Example: on one arm the optimal share is 1.

    Original, following Mei, Xiao, Szepesvári and Schuurmans, "On the
    global convergence rates of softmax policy gradient methods", arXiv
    2005.06392v3, lemma 5 (page 4, proved on pages 15 to 18, theirs
    for [η = 2/5] and a unique optimal arm) and the remark on
    non-unique optimal actions (page 5); the rate of their theorem 2 is
    BanditLower's; nothing copied.

    Contents:
    1. The optimal share
    2. It is bounded below
    3. Examples

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core
  ExcludedMiddle.
From Quince.Hierarchy Require Import List Notations CRingTactic.
From Quince.Combinatorics Require Import ListSum ListSumMap.
From Quince.Reals Require Import Axioms Derived Order Inequalities Ring.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp.
From Quince.MDP Require Import SoftmaxPolicy BanditSoftmax BanditAscent
  BanditLists BanditMonotone BanditEventually.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. The optimal share *)

Section Share.

  Context {B : Type} (l : list B) (r : B -> R) (astar : B).

  (** [1] on the arms whose reward is at least [r(a⋆)]. *)
  Definition opt_ind `{lem : ExcludedMiddle} `{ua : Univalence} (a : B) : R
    := match Rle_lt_dec (r astar) (r a) with inl _ => 1 | inr _ => 0 end.

  Definition opt_share `{lem : ExcludedMiddle} `{ua : Univalence}
      (θ : B -> R) : R := list_sum (list_map (fun a => opt_ind a * bandit_pi l θ a) l).

  Lemma opt_cases `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : B) : ((opt_ind a = 1) * (r astar ≤ r a)) + ((opt_ind a = 0) * (r a < r astar)).
  Proof.
    unfold opt_ind. destruct (Rle_lt_dec (r astar) (r a)) as [h | h]; [left | right];
      exact (idpath, h).
  Qed.

  Lemma opt_ind_bounds `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : B) : (0 ≤ opt_ind a) * (opt_ind a ≤ 1).
  Proof.
    pose proof Rlt_0_1.
    destruct (opt_cases a) as [[e _] | [e _]]; rewrite e; split; linarith.
  Qed.

End Share.

#[local] Set Default Proof Using "All".

Section Lower.

  Context `{Funext} {B : Type} (l : list B) (ne : l <> nil) (r : B -> R)
    (hr0 : forall b, InList b l -> 0 ≤ r b) (hr1 : forall b, InList b l -> r b ≤ 1)
    (η : R) (hη0 : 0 < η) (hη2 : η < 2)
    (astar : B) (ia : InList astar l) (hopt : forall b, InList b l -> r b ≤ r astar)
    (θ1 : B -> R).

  Local Notation th t := (bandit_iter l r η θ1 t).
  Local Notation V t := (bandit_value l r (th t)).
  Local Notation p t := (bandit_pi l (th t)).
  Local Notation g t := (bandit_grad l r (th t)).
  Local Notation G t := (list_sum (list_map (fun b => g t b * g t b) l)).
  Local Notation K := (INR (length l)).
  Local Notation opt := (opt_ind r astar).
  Local Notation pO t := (opt_share l r astar (th t)).

  Lemma share_ge_astar `{lem : ExcludedMiddle} `{ua : Univalence} (t : nat) : p t astar ≤ pO t.
  Proof.
    unfold opt_share.
    refine (Rle_trans _ _ _ _ (list_sum_map_inlist_le _ l (fun a _ => Rmult_le_pos _ _
              (fst (opt_ind_bounds r astar a)) (bandit_pi_nonneg l ne (th t) a)) astar ia)).
    unfold opt_ind. destruct (Rle_lt_dec (r astar) (r astar)) as [_ | k].
    - refine (Rle_rewrite_r _ (Rle_refl _)). cring_paths.
    - destruct (Rlt_irrefl _ k).
  Qed.

  Lemma share_pos `{lem : ExcludedMiddle} `{ua : Univalence} (t : nat) : 0 < pO t.
  Proof. exact (Rlt_le_trans _ _ _ (bandit_pi_pos l ne (th t) astar) (share_ge_astar t)). Qed.

  Lemma value_le_opt `{lem : ExcludedMiddle} `{ua : Univalence} (t : nat) : V t ≤ r astar.
  Proof.
    pose proof (fst (bandit_gap_bounds l ne r hr0 hr1 astar ia hopt (th t))) as k.
    unfold bandit_gap in k. linarith.
  Qed.

  (** * 2. It is bounded below *)

  Section After.

    Context (t1 : nat).

    Local Notation SO t := (list_sum (list_map (fun a => opt a * exp (th t a)) l)).
    Local Notation SS t := (list_sum (list_map (fun a => (1 - opt a) * exp (th t a)) l)).

    Lemma share_split `{lem : ExcludedMiddle} `{ua : Univalence}
        (h1 : forall b, InList b l -> r b < r astar -> r b < V t1)
        (t : nat) : pO t * (SO t + SS t) = SO t.
    Proof.
      assert (eZ : SO t + SS t = softmax_Z (fun _ : Unit => l) (fun _ => th t) tt).
      { rewrite <- list_sum_map_plus. unfold softmax_Z. apply list_sum_map_ext. intros a _.
        cring_paths. }
      assert (eP : pO t = / softmax_Z (fun _ : Unit => l) (fun _ => th t) tt * SO t).
      { rewrite <- list_sum_map_mult_l. unfold opt_share. apply list_sum_map_ext. intros a _.
        unfold bandit_pi, softmax_weight. cring_paths. }
      rewrite eZ, eP.
      pose proof (softmax_Z_pos _ (fun _ : Unit => ne) (fun _ => th t) tt) as hz.
      transitivity ((/ softmax_Z (fun _ : Unit => l) (fun _ => th t) tt
                     * softmax_Z (fun _ : Unit => l) (fun _ => th t) tt) * SO t); [cring_paths |].
      rewrite (Rinv_l_left _ (Rlt_neq _ hz)). cring_paths.
    Qed.

    Lemma SO_pos `{lem : ExcludedMiddle} `{ua : Univalence}
        (h1 : forall b, InList b l -> r b < r astar -> r b < V t1) (t : nat) : 0 < SO t.
    Proof.
      refine (Rlt_le_trans _ _ _ (exp_pos (th t astar)) _).
      refine (Rle_trans _ _ _ _ (list_sum_map_inlist_le _ l (fun a _ => Rmult_le_pos _ _
                (fst (opt_ind_bounds r astar a)) (Rlt_le_incl _ _ (exp_pos _))) astar ia)).
      unfold opt_ind. destruct (Rle_lt_dec (r astar) (r astar)) as [_ | k].
      - refine (Rle_rewrite_r _ (Rle_refl _)). cring_paths.
      - destruct (Rlt_irrefl _ k).
    Qed.

    Lemma SS_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
        (h1 : forall b, InList b l -> r b < r astar -> r b < V t1) (t : nat) : 0 ≤ SS t.
    Proof.
      apply list_sum_map_nonneg. intros a _. apply Rmult_le_pos; [| exact (Rlt_le_incl _ _ (exp_pos _))].
      pose proof (snd (opt_ind_bounds r astar a)). linarith.
    Qed.

    (** After [t₁] the optimal scores rise and the others fall. *)
    Lemma SO_mono `{lem : ExcludedMiddle} `{ua : Univalence}
        (h1 : forall b, InList b l -> r b < r astar -> r b < V t1)
        (k : nat) : SO (k + t1) ≤ SO (S (k + t1)).
    Proof.
      apply list_sum_map_le. intros a i.
      destruct (opt_cases r astar a) as [[e q] | [e q]]; rewrite e;
        [| refine (Rle_rewrite_l _ (Rle_rewrite_r _ (Rle_refl 0))); cring_paths].
      rewrite !Rmult_1_l. refine (exp_le _ _ _). rewrite iter_succ.
      pose proof (value_le_opt (k + t1)).
      pose proof (Rmult_le_pos _ _ (bandit_pi_nonneg l ne (th (k + t1)) a)
                    (ltac:(linarith) : 0 ≤ r a - V (k + t1))) as h.
      pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ hη0) h). linarith.
    Qed.

    Lemma SS_anti `{lem : ExcludedMiddle} `{ua : Univalence}
        (h1 : forall b, InList b l -> r b < r astar -> r b < V t1)
        (k : nat) : SS (S (k + t1)) ≤ SS (k + t1).
    Proof.
      apply list_sum_map_le. intros a i.
      destruct (opt_cases r astar a) as [[e q] | [e q]]; rewrite e;
        [refine (Rle_rewrite_l _ (Rle_rewrite_r _ (Rle_refl 0))); cring_paths |].
      assert (e1 : forall z, (1 - 0) * z = z) by (intros z; cring_paths). rewrite !e1.
      refine (exp_le _ _ _). rewrite iter_succ.
      pose proof (h1 a i q). pose proof (value_mono_le l ne r hr0 hr1 η hη0 hη2 θ1 t1 (k + t1)
                                            (leq_add_l t1 k)).
      pose proof (Rmult_le_pos _ _ (bandit_pi_nonneg l ne (th (k + t1)) a)
                    (ltac:(linarith) : 0 ≤ V (k + t1) - r a)) as h.
      pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ hη0) h) as h'.
      assert (e2 : η * (p (k + t1) a * (r a - V (k + t1)))
                   = 0 - η * (p (k + t1) a * (V (k + t1) - r a))) by cring_paths.
      rewrite e2. linarith.
    Qed.

    Lemma share_mono `{lem : ExcludedMiddle} `{ua : Univalence}
        (h1 : forall b, InList b l -> r b < r astar -> r b < V t1)
        (k : nat) : pO (k + t1) ≤ pO (S (k + t1)).
    Proof.
      pose proof (share_split h1 (k + t1)) as s0. pose proof (share_split h1 (S (k + t1))) as s1.
      pose proof (SO_mono h1 k) as m1. pose proof (SS_anti h1 k) as m2.
      pose proof (SO_pos h1 (k + t1)) as a0. pose proof (SS_nonneg h1 (k + t1)) as b0.
      pose proof (SO_pos h1 (S (k + t1))) as a1. pose proof (SS_nonneg h1 (S (k + t1))) as b1.
      set (A0 := SO (k + t1)) in *. set (B0 := SS (k + t1)) in *.
      set (A1 := SO (S (k + t1))) in *. set (B1 := SS (S (k + t1))) in *.
      set (P0 := pO (k + t1)) in *. set (P1 := pO (S (k + t1))) in *.
      clearbody A0 B0 A1 B1 P0 P1.
      apply (Rmult_le_reg_l ((A0 + B0) * (A1 + B1))).
      { apply Rmult_lt_0_compat; linarith. }
      assert (e0 : (A0 + B0) * (A1 + B1) * P0 = A0 * (A1 + B1)).
      { transitivity (P0 * (A0 + B0) * (A1 + B1)); [cring_paths |]. rewrite s0. reflexivity. }
      assert (e1 : (A0 + B0) * (A1 + B1) * P1 = A1 * (A0 + B0)).
      { transitivity (P1 * (A1 + B1) * (A0 + B0)); [cring_paths |]. rewrite s1. reflexivity. }
      rewrite e0, e1.
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ a0) m2) as k1.
      pose proof (Rmult_le_compat_r _ _ _ b0 m1) as k2.
      assert (e2 : A0 * (A1 + B1) = A0 * A1 + A0 * B1) by cring_paths.
      assert (e3 : A1 * (A0 + B0) = A0 * A1 + A1 * B0) by cring_paths.
      rewrite e2, e3. clear - lem ua k1 k2.
      set (x1 := A0 * B1) in *. set (x2 := A0 * B0) in *. set (x3 := A1 * B0) in *.
      set (x4 := A0 * A1). clearbody x1 x2 x3 x4. linarith.
    Qed.

    Lemma share_after `{lem : ExcludedMiddle} `{ua : Univalence}
        (h1 : forall b, InList b l -> r b < r astar -> r b < V t1) (k : nat) : pO t1 ≤ pO (k + t1).
    Proof.
      induction k as [| k IH]; [exact (Rle_refl _) |].
      exact (Rle_trans _ _ _ IH (share_mono h1 k)).
    Qed.

  End After.

  (** Mei et al.'s lemma 5, for the set of optimal arms. *)
  Theorem share_lower `{lem : ExcludedMiddle} `{ua : Univalence}
      : merely {c : R & ((0 < c) * (forall t, c ≤ pO t))%type}.
  Proof.
    pose proof (bandit_value_passes_all l ne r hr0 hr1 η hη0 hη2 astar ia hopt θ1) as m.
    strip_truncations. destruct m as [t1 h1].
    destruct (nat_pos_lower (fun t => pO t) share_pos t1) as [c [hc hb]].
    refine (tr (c; (hc, fun t => _))).
    destruct (leq_dichotomy t t1) as [q | q]; [exact (hb t q) |].
    assert (q' : (t1 <= t)%nat) by exact (leq_trans (leq_succ_r (leq_refl t1)) q).
    rewrite <- (nat_add_sub_l_cancel q').
    exact (Rle_trans _ _ _ (hb t1 (leq_refl t1)) (share_after t1 h1 (t - t1))).
  Qed.

End Lower.

(** * 3. Examples *)

Section Examples.

  Context {B : Type} (b : B) (r θ : B -> R).

  (** On one arm, itself optimal, the optimal share is 1. *)
  Example opt_share_one_arm `{lem : ExcludedMiddle} `{ua : Univalence} : opt_share [b] r b θ = 1.
  Proof.
    transitivity (bandit_mean [b] θ (opt_ind r b)).
    { unfold opt_share, bandit_mean. apply list_sum_map_ext. intros a _. cring_paths. }
    rewrite bandit_mean_one. unfold opt_ind.
    destruct (Rle_lt_dec (r b) (r b)) as [_ | k]; [reflexivity | destruct (Rlt_irrefl _ k)].
  Qed.

End Examples.
