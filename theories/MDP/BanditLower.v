(** The [O(1/t)] rate of exact softmax policy gradient on a bandit
    from any start, for any step [0 < η < 2]. With [π_t(A⋆)] the summed
    weight of the optimal arms, the Łojasiewicz inequality for the set
    reads [(π(A⋆) δ)² ≤ |l| G], by Cauchy-Schwarz; BanditShare's lower
    bound [c ≤ π_t(A⋆)] and BanditAscent's recurrence then give
    [δ_T (1 + η (1 - η/2) c² T / |l|) ≤ 1], the rate of Mei et al.'s
    theorem 2 from any start, with [|l|] the number of listed arms. No
    new definitions, so no examples.

    Original, following Mei, Xiao, Szepesvári and Schuurmans, "On the
    global convergence rates of softmax policy gradient methods", arXiv
    2005.06392v3, lemma 5 and theorem 2 (page 4) and the remark on
    non-unique optimal actions (page 5); theirs [5/(c² t)] at
    [η = 2/5] for a unique optimal arm, with [c] their infimum. Their
    inequality for several optimal arms, (67) (page 13), has [|A⋆|]
    where [share_lojasiewicz] has [|l|]: Cauchy-Schwarz runs here over
    the whole list, so the rate carries the factor [|l|] even for one
    optimal arm, where theirs has none. Nothing copied.

    Contents:
    1. The Łojasiewicz inequality for the optimal share
    2. The rate from any start

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core
  ExcludedMiddle.
From Quince.Hierarchy Require Import List Notations CRingTactic.
From Quince.Combinatorics Require Import ListSum ListSumMap.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Ring.
From Quince.Numbers Require Import Linarith.
From Quince.MDP Require Import BanditSoftmax BanditAscent BanditLists
  BanditMonotone BanditShare.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. The Łojasiewicz inequality for the optimal share *)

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
  Local Notation share_pos := (BanditShare.share_pos l ne r hr0 hr1 η hη0 hη2 astar ia hopt θ1).
  Local Notation share_lower := (BanditShare.share_lower l ne r hr0 hr1 η hη0 hη2 astar ia hopt θ1).

  Lemma share_le_one (t : nat) : pO t ≤ 1.
  Proof.
    unfold opt_share. rewrite <- (bandit_pi_sum l ne (th t)).
    apply list_sum_map_le. intros a _.
    pose proof (Rmult_le_compat_r _ _ _ (bandit_pi_nonneg l ne (th t) a)
                  (snd (opt_ind_bounds r astar a))) as k.
    rewrite Rmult_1_l in k. exact k.
  Qed.


  (** The Łojasiewicz inequality for the optimal share:
      [(π(A⋆) δ)² ≤ |l| G]; Mei et al.'s (67) has [|A⋆|] for [|l|]. *)
  Theorem share_lojasiewicz (t : nat)
    : (pO t * bandit_gap l r astar (th t)) * (pO t * bandit_gap l r astar (th t)) ≤ K * G t.
  Proof.
    pose proof (fst (bandit_gap_bounds l ne r hr0 hr1 astar ia hopt (th t))) as hd.
    set (d := bandit_gap l r astar (th t)) in *.
    assert (h1 : pO t * d ≤ list_sum (list_map (fun a => opt a * g t a) l)).
    { assert (e : pO t * d = list_sum (list_map (fun a => d * (opt a * p t a)) l)).
      { rewrite list_sum_map_mult_l. unfold opt_share. cring_paths. }
      rewrite e. apply list_sum_map_le. intros a _.
      unfold d, bandit_gap, bandit_grad. pose proof (bandit_pi_nonneg l ne (th t) a) as pa.
      destruct (opt_cases r astar a) as [[e1 q] | [e1 q]]; rewrite e1.
      - pose proof (Rmult_le_compat_l _ _ _ pa (ltac:(linarith) : r astar - V t ≤ r a - V t)) as k.
        refine (Rle_rewrite_l _ (Rle_rewrite_r _ k)); cring_paths.
      - refine (Rle_rewrite_l _ (Rle_rewrite_r _ (Rle_refl 0))); cring_paths. }
    pose proof (list_sum_sq_le l (fun a => opt a * g t a)) as cs.
    assert (h2 : list_sum (list_map (fun a => opt a * g t a * (opt a * g t a)) l) ≤ G t).
    { apply list_sum_map_le. intros a _.
      destruct (opt_cases r astar a) as [[e1 _] | [e1 _]]; rewrite e1.
      - refine (Rle_rewrite_l _ (Rle_refl _)). cring_paths.
      - refine (Rle_rewrite_l _ (Rle_0_sqr _)). cring_paths. }
    pose proof (Rmult_le_compat_l _ _ _ (INR_nonneg (length l)) h2) as k2.
    refine (Rle_trans _ _ _ _ (Rle_trans _ _ _ cs k2)).
    apply sqr_le_of_abs.
    - exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ (share_pos t)) hd).
    - exact (Rle_trans _ _ _ h1 (Rle_abs _)).
  Qed.

  (** * 2. The rate from any start *)

  (** Mei et al.'s theorem 2 from any start: with [c] the lower bound of
      [share_lower], [δ_T (1 + η (1 - η/2) c² T / |l|) ≤ 1]; the factor
      [|l|] is not in theirs. *)
  Theorem bandit_rate_any_start
    : merely {c : R & ((0 < c) * (forall T : nat,
        (bandit_gap l r astar (th T) * (1 + ascent_coef η * (c * c) / K * INR T) ≤ 1)%hierarchy))%type}.
  Proof.
    pose proof share_lower as m. strip_truncations. destruct m as [c [hc hb]].
    refine (tr (c; (hc, fun T => _))).
    pose proof (Rle_trans _ _ _ (hb O) (share_le_one O)) as hc1.
    pose proof (coef_pos η hη0 hη2) as ha.
    destruct (ascent_coef_bounds η (Rlt_le_incl _ _ hη0) (Rlt_le_incl _ _ hη2)) as [_ ha2].
    pose proof (list_length_ge_one l ne) as hK.
    assert (hK0 : 0 < K) by (pose proof Rlt_0_1; linarith).
    assert (hKi : / K ≤ 1).
    { apply (Rmult_le_reg_l K _ _ hK0). rewrite (Rmult_comm K (/ K)), (Rinv_l_left _ (Rlt_neq _ hK0)).
      rewrite Rmult_1_r. exact hK. }
    assert (hcc : 0 ≤ c * c /\ c * c ≤ 1).
    { split; [exact (Rle_0_sqr c) |].
      pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hc) hc1) as k. rewrite Rmult_1_l in k.
      linarith. }
    set (a := ascent_coef η * (c * c) / K).
    assert (ha0 : 0 ≤ a).
    { unfold a. apply Rmult_le_pos; [exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ ha) (fst hcc)) |].
      exact (Rlt_le_incl _ _ (Rinv_pos _ hK0)). }
    assert (ha1 : 2 * a ≤ 1).
    { unfold a.
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ ha) (snd hcc)) as k1.
      pose proof (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ (Rlt_le_incl _ _ ha) (fst hcc)) hKi)
        as k2.
      rewrite !Rmult_1_r in k1, k2.
      change (2 * (ascent_coef η * (c * c) * / K) ≤ 1).
      set (x := ascent_coef η * (c * c) * / K) in *. set (y := ascent_coef η * (c * c)) in *.
      clearbody x y. clear - lem ua k1 k2 ha2. linarith. }
    refine (quadratic_recurrence_rate a ha0 ha1 (fun s => bandit_gap l r astar (th s))
              (fun s => fst (bandit_gap_bounds l ne r hr0 hr1 astar ia hopt (th s)))
              (snd (bandit_gap_bounds l ne r hr0 hr1 astar ia hopt (th O))) T (fun s _ => _)).
    cbv beta.
    pose proof (value_step l ne r hr0 hr1 η θ1 s) as k1.
    pose proof (share_lojasiewicz s) as k2.
    pose proof (fst (bandit_gap_bounds l ne r hr0 hr1 astar ia hopt (th s))) as hd.
    set (d := bandit_gap l r astar (th s)) in *.
    assert (k3 : c * d * (c * d) ≤ pO s * d * (pO s * d)).
    { apply sqr_le_of_abs; [exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ hc) hd) |].
      refine (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ hd (hb s)) (Rle_abs _)). }
    pose proof (Rle_trans _ _ _ k3 k2) as k4.
    assert (k5 : a * (d * d) ≤ ascent_coef η * G s).
    { unfold a.
      assert (e : ascent_coef η * (c * c) / K * (d * d) = ascent_coef η * / K * (c * d * (c * d)))
        by cring_paths.
      rewrite e.
      assert (e' : ascent_coef η * G s = ascent_coef η * / K * (K * G s)).
      { transitivity (ascent_coef η * (/ K * K) * G s); [| cring_paths].
        rewrite (Rinv_l_left _ (Rlt_neq _ hK0)). cring_paths. }
      rewrite e'. apply Rmult_le_compat_l; [| exact k4].
      exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ ha) (Rlt_le_incl _ _ (Rinv_pos _ hK0))). }
    change (bandit_gap l r astar (th (S s))) with (r astar - V (S s)).
    unfold d, bandit_gap in k5 |- *.
    set (y := ascent_coef η * G s) in *. set (z := a * ((r astar - V s) * (r astar - V s))) in *.
    clearbody y z. clear - lem ua k1 k5. linarith.
  Qed.

End Lower.

End Classical.
