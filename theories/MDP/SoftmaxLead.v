(** The actions that stay ahead of an improving action. In the setting
    of SoftmaxOrder, take a state [x] with [μ(x) > 0], a listed action
    [ap] with [A_∞(x, ap) > 0] and a lead time [T]. The indicator [w]
    marks the actions whose score exceeds that of [ap] at every time
    from [T] on (Agarwal et al.'s set [B₀(ap)], here over all actions;
    those of positive or negative limit advantage need no exclusion).
    It is defined by excluded middle. Every other listed action has
    weight tending to 0: by SoftmaxVanish where its limit advantage is
    positive, and otherwise because its weight is eventually at most
    that of [ap] (SoftmaxOrder), which tends to 0. So the marked
    actions carry weight tending to 1 (lemma C.9), and one of them holds
    a score beyond any bound (SoftmaxUnbounded). Every marked score
    exceeds that of [ap], which is bounded below (SoftmaxScores), so the
    summed score of the marked actions exceeds every bound from some
    time on (lemma C.12). Example: [ap] is not marked.

    Original, following Agarwal, Kakade, Lee and Mahajan, "On the theory
    of policy gradient methods: optimality, approximation, and
    distribution shift", arXiv 1908.00261v5, lemmas C.9 (pages 64 and
    65) and C.12 (page 67); nothing copied.

    Contents:
    1. The indicator of the actions ahead of [ap]
    2. The rest have vanishing weight (lemma C.9)
    3. The summed score of the marked actions is unbounded (lemma C.12)
    4. Examples

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core
  ExcludedMiddle.
From Quince.Hierarchy Require Import List Notations CRingTactic.
From Quince.Combinatorics Require Import FiniteTypes ListSum ListSumMap
  FiniteSum.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitAlgebra LimitFiniteSum.
From Quince.MDP Require Import Pmf SoftmaxPolicy SoftmaxStep SoftmaxRate SoftmaxLimits
  SoftmaxVanish SoftmaxScores SoftmaxUnbounded SoftmaxOrder.
Local Open Scope hierarchy_scope.

Section Lead.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type} (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (hr0 : forall s a y, 0 ≤ reward s a y)
    (hr1 : forall s a y, reward s a y ≤ 1) (acts : forall s, list (A s))
    (ne : forall s, acts s <> nil) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ : X -> R)
    (hμ0 : forall s, 0 ≤ μ s) (η : R) (hη0 : 0 < η) (θ1 : forall s, A s -> R) (x : X) (hμ : 0 < μ x)
    (ap : A x) (ip : InList ap (acts x)) (T : nat).

  Local Notation th k := (softmax_iter_at t reward acts ne γ hγ0 hγ1 μ η θ1 k).
  Local Notation p k := (softmax_weight acts (th k)).
  Local Notation Al hμ1 hη1 := (adv_lim t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0 θ1 hμ1 hη1).

  (** * 1. The indicator of the actions ahead of [ap] *)

  Definition lead_ind `{lem : ExcludedMiddle} `{ua : Univalence} (a : A x) : R
    := match LEM (forall k, (T <= k)%nat -> th k x ap < th k x a) _ with
       | inl _ => 1
       | inr _ => 0
       end.

  Lemma lead_ind_cases `{lem : ExcludedMiddle} `{ua : Univalence} (a : A x)
    : ((lead_ind a = 1) * (forall k, (T <= k)%nat -> th k x ap < th k x a))
      + ((lead_ind a = 0) * ~ (forall k, (T <= k)%nat -> th k x ap < th k x a)).
  Proof.
    unfold lead_ind. destruct (LEM _ _) as [h | h]; [left | right]; exact (idpath, h).
  Qed.

  Lemma lead_ind_bounds `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ)
      (hp : 0 < adv_lim t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0 θ1 hμ1 hη1 x ap)
      (a : A x) : (0 ≤ lead_ind a) * (lead_ind a ≤ 1).
  Proof. destruct (lead_ind_cases a) as [[e _] | [e _]]; rewrite e; split; linarith. Qed.

  Lemma lead_ind_ap `{lem : ExcludedMiddle} `{ua : Univalence} : lead_ind ap = 0.
  Proof.
    destruct (lead_ind_cases ap) as [[_ h] | [e _]]; [| exact e].
    destruct (Rlt_irrefl _ (h T (leq_refl T))).
  Qed.

  (** * 2. The rest have vanishing weight (lemma C.9) *)

  Lemma rest_vanish `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ)
      (hp : 0 < adv_lim t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0 θ1 hμ1 hη1 x ap)
      (hT : IsLeadTime t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 hμ1 η hη0 hη1 θ1 x ap T)
      (a : A x) (i : InList a (acts x))
    : Un_cv (fun k => (1 - lead_ind a) * p k x a) 0.
  Proof.
    destruct (lead_ind_cases a) as [[e _] | [e hn]]; rewrite e.
    { refine (Un_cv_ext _ _ _ _ (Un_cv_const 0)). intros k. cring_paths. }
    destruct (Rle_lt_dec ((Al hμ1 hη1) x a) 0) as [ha | ha].
    - (** Below [ap]'s weight, which tends to 0. *)
      intros eps heps.
      pose proof (weight_below_lead t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 hμ1 η hη0 hη1 θ1 x
          ap T hT a
                    ha hn) as hK.
      pose proof (weight_vanish t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0 θ1 hμ1 hη1 x hμ ap ip
                    (Rlt_neq _ hp) eps heps) as hN.
      strip_truncations. destruct hK as [K hK], hN as [N hN]. apply tr.
      exists (nat_max K N). intros k hk.
      pose proof (hN k (leq_trans (leq_nat_max_r K N) hk)) as b.
      pose proof (hK k (leq_trans (leq_nat_max_l K N) hk)) as b2.
      rewrite Rdist_0_r in b |- *.
      rewrite (Rabs_pos_eq _ (softmax_nonneg acts ne (th k) x ap)) in b.
      assert (e1 : (1 - 0) * p k x a = p k x a) by cring_paths. rewrite e1.
      rewrite (Rabs_pos_eq _ (softmax_nonneg acts ne (th k) x a)).
      exact (Rle_lt_trans _ _ _ b2 b).
    - refine (Un_cv_ext _ _ _ _ (weight_vanish t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0
        θ1 hμ1 hη1
                                   x hμ a i (Rlt_neq _ ha))).
      intros k. cring_paths.
  Qed.

  Theorem lead_share_lim `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ)
      (hp : 0 < adv_lim t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0 θ1 hμ1 hη1 x ap)
      (hT : IsLeadTime t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 hμ1 η hη0 hη1 θ1 x ap T)
    : Un_cv (fun k => list_sum (list_map (fun b => lead_ind b * p k x b) (acts x))) 1.
  Proof.
    pose proof (CV_list_sum (acts x) _ (fun _ => 0) (rest_vanish hμ1 hη1 hp hT)) as hs.
    rewrite list_sum_map_const, <- INR_of_nat in hs.
    assert (e0 : INR (length (acts x)) * 0 = 0) by cring_paths. rewrite e0 in hs.
    pose proof (CV_minus _ _ _ _ (Un_cv_const 1) hs) as hm.
    assert (e1 : 1 - 0 = 1) by cring_paths. rewrite e1 in hm.
    refine (Un_cv_ext _ _ _ _ hm). intros k. cbn beta.
    transitivity (list_sum (list_map (p k x) (acts x))
                  - list_sum (list_map (fun b => (1 - lead_ind b) * p k x b) (acts x))).
    { rewrite (softmax_sum acts ne (th k) x). reflexivity. }
    rewrite <- list_sum_map_minus. apply list_sum_map_ext. intros a _. cring_paths.
  Qed.

  (** * 3. The summed score of the marked actions is unbounded (lemma C.12) *)

  Theorem lead_scores_unbounded `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ)
      (hp : 0 < adv_lim t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0 θ1 hμ1 hη1 x ap)
      (hT : IsLeadTime t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 hμ1 η hη0 hη1 θ1 x ap T) (M : R)
    : merely {K : nat & forall k, (K <= k)%nat
                         -> M < list_sum (list_map (fun b => lead_ind b * th k x b) (acts x))}.
  Proof.
    pose proof (score_up_from t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0 θ1 x hμ ap hμ1 hη1
        hp) as hL.
    strip_truncations. destruct hL as [T1 hL]. set (L := th T1 x ap) in hL.
    set (S := list_sum (list_map lead_ind (acts x))).
    pose proof (share_scores_unbounded t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0 θ1 x hμ
        ap ip hμ1 hη1
                  hp lead_ind (fun b => fst (lead_ind_bounds hμ1 hη1 hp b)) (fun b => snd (lead_ind_bounds hμ1 hη1 hp b))
                  (lead_share_lim hμ1 hη1 hp hT) (M + L - L * S)) as hK.
    strip_truncations. destruct hK as [K hK]. apply tr.
    exists (nat_max K (nat_max T1 T)). intros k hk.
    pose proof (leq_trans (leq_nat_max_l K _) hk) as k1.
    pose proof (leq_trans (leq_trans (leq_nat_max_l T1 T) (leq_nat_max_r K _)) hk) as k2.
    pose proof (leq_trans (leq_trans (leq_nat_max_r T1 T) (leq_nat_max_r K _)) hk) as k3.
    destruct (hK k k1) as [b [[i hb0] hb]].
    assert (hn : forall c, InList c (acts x) -> 0 ≤ lead_ind c * (th k x c - L)).
    { intros c _. destruct (lead_ind_cases c) as [[e h] | [e _]]; rewrite e.
      - pose proof (h k k3). pose proof (hL k k2). apply Rmult_le_pos; linarith.
      - assert (e0 : 0 * (th k x c - L) = 0) by cring_paths. rewrite e0. exact (Rle_refl 0). }
    pose proof (list_sum_map_inlist_le _ (acts x) hn b i) as hs. cbn beta in hs.
    assert (e : list_sum (list_map (fun c => lead_ind c * (th k x c - L)) (acts x))
                = list_sum (list_map (fun c => lead_ind c * th k x c) (acts x)) - L * S).
    { unfold S. rewrite <- list_sum_map_mult_l, <- list_sum_map_minus.
      apply list_sum_map_ext. intros c _. cring_paths. }
    rewrite e in hs.
    destruct (lead_ind_cases b) as [[e1 _] | [e1 _]]; rewrite e1 in hs, hb0.
    - assert (e2 : 1 * (th k x b - L) = th k x b - L) by cring_paths. rewrite e2 in hs.
      linarith.
    - destruct (Rlt_irrefl _ hb0).
  Qed.

End Lead.

(** * 4. Examples *)

Section Examples.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type} (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (hr0 : forall s a y, 0 ≤ reward s a y)
    (hr1 : forall s a y, reward s a y ≤ 1) (acts : forall s, list (A s))
    (ne : forall s, acts s <> nil) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ : X -> R)
    (hμ0 : forall s, 0 ≤ μ s) (η : R) (hη0 : 0 < η) (θ1 : forall s, A s -> R) (x : X) (ap : A x)
    (T : nat).

  (** [ap] does not stay ahead of itself. *)
  Example lead_ind_self `{lem : ExcludedMiddle} `{ua : Univalence}
    : lead_ind t reward acts ne γ hγ0 hγ1 μ η θ1 x ap T ap = 0.
  Proof. exact (lead_ind_ap t reward acts ne γ hγ0 hγ1 μ η θ1 x ap T). Qed.

End Examples.
