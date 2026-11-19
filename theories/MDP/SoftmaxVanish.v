(** The gradient vanishes along exact softmax policy gradient. Take the
    setting of SoftmaxLimits: rewards in [[0, 1]], start weights
    [μ ≥ 0] summing to 1, and the iterates [θ_k] from any [θ_1] at
    any step [0 < η ≤ (1 - γ)³ / 4]. Each step raises the
    objective [J(θ) = Σ_s μ(s) V_θ(s)] by at least [η G(θ_k) / 2], and
    [J ≤ 1/(1 - γ)], so [J(θ_k)] converges and [G(θ_k) → 0]; so does
    every coordinate [g_k(x, a) = d_k(x) π_k(a | x) A_k(x, a)] of the
    gradient. The visits [d_k(x)] are at least [μ(x)], so where
    [μ(x) > 0] the product [π_k(a | x) A_k(x, a)] tends to 0, and an
    action whose limit advantage [A_∞(x, a)] is not 0 has weight
    tending to 0. The actions with [A_∞(x, a) = 0], picked out by an
    indicator, so carry a summed weight tending to 1. Agarwal et al.
    assume [μ > 0] everywhere; here it is assumed at the state at hand.
    Examples: the indicator is 1 at a pair with limit advantage 0; the
    objective at the start is at most [1/(1 - γ)].

    Original, following Agarwal, Kakade, Lee and Mahajan, "On the theory
    of policy gradient methods: optimality, approximation, and
    distribution shift", arXiv 1908.00261v5, lemma C.5 (pages 62 and
    63); nothing copied.

    Contents:
    1. The objective converges and the gradient vanishes
    2. The weights of actions with nonzero limit advantage vanish
    3. The rest carry weight tending to 1
    4. Examples

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core
  ExcludedMiddle.
From Quince.Hierarchy Require Import List Notations CRingTactic.
From Quince.Combinatorics Require Import FiniteTypes ListSum ListSumMap
  FiniteSum FiniteSumRing.
From Quince.Reals Require Import Axioms Ring Derived Order Inequalities Abs AbsTriangle Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitAlgebra LimitOrder LimitFiniteSum
  MonotoneConvergence.
From Quince.MDP Require Import Pmf StochasticPolicy SoftmaxPolicy
  SoftmaxDirection SoftmaxGradient SoftmaxStep SoftmaxRate SoftmaxImprove
  SoftmaxLimits.
Local Open Scope hierarchy_scope.

Section Vanish.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type} (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (hr0 : forall s a y, 0 ≤ reward s a y)
    (hr1 : forall s a y, reward s a y ≤ 1) (acts : forall s, list (A s))
    (ne : forall s, acts s <> nil) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ : X -> R)
    (hμ0 : forall s, 0 ≤ μ s) (η : R) (hη0 : 0 < η) (θ1 : forall s, A s -> R).

  Local Notation th k := (softmax_iter_at t reward acts ne γ hγ0 hγ1 μ η θ1 k).
  Local Notation V k := (pol_value t reward acts (softmax acts ne (th k)) γ hγ0 hγ1).
  Local Notation Q k := (pol_q t reward acts (softmax acts ne (th k)) γ hγ0 hγ1).
  Local Notation p k := (softmax_weight acts (th k)).
  Local Notation J k := (softmax_objective t reward acts ne γ hγ0 hγ1 μ (th k)).
  Local Notation G k := (grad_sq t reward acts ne γ hγ0 hγ1 μ (th k)).
  Local Notation g k := (softmax_grad t reward acts ne γ hγ0 hγ1 μ (th k)).
  Local Notation d k := (softmax_visits t acts ne γ hγ0 hγ1 μ (th k)).
  Local Notation Al hμ1 hη1 := (adv_lim t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0 θ1 hμ1 hη1).

  (** * 1. The objective converges and the gradient vanishes *)

  Lemma objective_step `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ) (k : nat) : J k + η / 2 * G k ≤ J (S k).
  Proof.
    exact (softmax_step_improves_le t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 hμ1 η
             (Rlt_le_incl _ _ hη0) hη1 (th k)).
  Qed.

  Lemma objective_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (k : nat) : J k ≤ / (1 - γ).
  Proof.
    unfold softmax_objective.
    refine (Rle_trans _ (fsum (fun s => μ s * / (1 - γ))) _ _ _).
    - apply fsum_le. intros s. apply Rmult_le_compat_l; [exact (hμ0 s) |].
      exact (snd (pol_value_bounds t reward hr0 hr1 acts γ hγ0 hγ1 _ s)).
    - rewrite <- fsum_mult_r, hμ1. refine (Rle_rewrite_l _ (Rle_refl _)). cring_paths.
  Qed.

  Theorem grad_sq_vanish `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ) : Un_cv (fun k => G k) 0.
  Proof.
    pose proof (Rhalf_pos _ hη0) as he.
    assert (hG : forall k, 0 ≤ η / 2 * G k).
    { intros k. apply Rmult_le_pos; [exact (Rlt_le_incl _ _ he) |].
      exact (grad_sq_nonneg t reward acts ne γ hγ0 hγ1 μ (th k)). }
    assert (hle : forall k, η / 2 * G k ≤ J (S k) - J k).
    { intros k. pose proof (objective_step hμ1 hη1 k). linarith. }
    assert (hJ : forall k, J k ≤ J (S k)).
    { intros k. pose proof (hle k). pose proof (hG k). linarith. }
    assert (hb : @CompleteField.is_upper_bound_pred R R_le (EUn (fun k => J k)) (/ (1 - γ))).
    { intros y hy. strip_truncations. destruct hy as [k e]. rewrite e. exact (objective_le hμ1 k). }
    destruct (growing_cv (fun k => J k) hJ (tr (/ (1 - γ); hb))) as [l hl].
    pose proof (CV_minus _ _ _ _ (Un_cv_shift_S _ _ hl) hl) as hd.
    assert (e : l - l = 0) by cring_paths. rewrite e in hd.
    pose proof (CV_scal (/ (η / 2)) _ _
                  (Un_cv_squeeze (fun _ => 0) _ _ 0 (Un_cv_const 0) hd hG hle)) as h2.
    assert (e0 : / (η / 2) * 0 = 0) by cring_paths. rewrite e0 in h2.
    refine (Un_cv_ext _ _ _ _ h2). intros k. cbn beta.
    transitivity ((/ (η / 2) * (η / 2)) * G k); [cring_paths |].
    rewrite (Rinv_l_left _ (Rlt_neq _ he)). cring_paths.
  Qed.

  (** Each coordinate of the gradient on a listed action vanishes. *)
  Theorem grad_vanish `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ)
      (x : X) (a : A x) (i : InList a (acts x)) : Un_cv (fun k => g k x a) 0.
  Proof.
    exact (sq_le_cv_zero _ _ (fun k => grad_coord_sq t reward acts ne γ hγ0 hγ1 μ (th k) x a i)
             (grad_sq_vanish hμ1 hη1)).
  Qed.

  (** * 2. The weights of actions with nonzero limit advantage vanish *)

  (** A nonzero limit advantage: eventually the advantage is more than
      half of it in absolute value. *)
  Lemma adv_eventually_away `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ) (x : X) (a : A x) (h : (Al hμ1 hη1) x a <> 0)
    : merely {T : nat & forall k, (T <= k)%nat -> Rabs ((Al hμ1 hη1) x a) / 2 < Rabs (Q k x a - V k x)}.
  Proof.
    destruct (Rle_lt_dec ((Al hμ1 hη1) x a) 0) as [h1 | h1].
    - destruct (Rle_lt_dec 0 ((Al hμ1 hη1) x a)) as [h2 | h2]; [destruct (h (Rle_antisym _ _ h1 h2)) |].
      refine (Trunc_functor (-1) _ (adv_eventually_neg t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0
                                      η hη0 θ1 hμ1 hη1 x a h2)).
      intros [T hT]. exists T. intros k hk. pose proof (hT k hk) as b.
      assert (hn : Q k x a - V k x < 0) by linarith.
      rewrite (Rabs_left _ h2), (Rabs_left _ hn). linarith.
    - refine (Trunc_functor (-1) _ (adv_eventually_pos t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0
                                      η hη0 θ1 hμ1 hη1 x a h1)).
      intros [T hT]. exists T. intros k hk. pose proof (hT k hk) as b.
      rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ h1)).
      rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ (Rlt_trans _ _ _ (Rhalf_pos _ h1) b))). exact b.
  Qed.

  Theorem weight_vanish `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ)
      (x : X) (hμ : 0 < μ x) (a : A x) (i : InList a (acts x))
    (h : (Al hμ1 hη1) x a <> 0) : Un_cv (fun k => p k x a) 0.
  Proof.
    set (c := Rabs ((Al hμ1 hη1) x a) / 2).
    assert (hc : 0 < c) by exact (Rhalf_pos _ (Rabs_pos_lt _ h)).
    pose proof (Rmult_lt_0_compat _ _ hμ hc) as hmc.
    intros eps heps.
    pose proof (grad_vanish hμ1 hη1 x a i (eps * (μ x * c)) (Rmult_lt_0_compat _ _ heps hmc)) as hg.
    pose proof (adv_eventually_away hμ1 hη1 x a h) as hT. strip_truncations.
    destruct hg as [N hN], hT as [T hT]. apply tr. exists (nat_max N T). intros k hk.
    pose proof (hN k (leq_trans (leq_nat_max_l N T) hk)) as b.
    pose proof (hT k (leq_trans (leq_nat_max_r N T) hk)) as b2.
    rewrite Rdist_0_r in b |- *.
    pose proof (softmax_nonneg acts ne (th k) x a) as hp.
    pose proof (fst (visits_bounds t acts ne γ hγ0 hγ1 μ hμ0 (th k) hμ1 x)) as hd.
    assert (e : Rabs (g k x a) = d k x * (p k x a * Rabs (Q k x a - V k x))).
    { unfold softmax_grad. rewrite Rabs_mult, (Rabs_pos_eq _ hd), Rabs_mult, (Rabs_pos_eq _ hp).
      reflexivity. }
    rewrite e in b. rewrite (Rabs_pos_eq _ hp).
    assert (k1 : μ x * c * p k x a ≤ d k x * (p k x a * Rabs (Q k x a - V k x))).
    { refine (Rle_trans _ (d k x * (p k x a * c)) _ _ _).
      - refine (Rle_rewrite_l _ (Rmult_le_compat_r _ _ _ (Rmult_le_pos _ _ hp (Rlt_le_incl _ _ hc))
                                   (visits_ge_start t acts ne γ hγ0 hγ1 μ (th k) hμ0 x))).
                                       cring_paths.
      - exact (Rmult_le_compat_l _ _ _ hd (Rmult_le_compat_l _ _ _ hp (Rlt_le_incl _ _ b2))). }
    refine (Rmult_lt_reg_l _ _ _ hmc _).
    refine (Rle_lt_trans _ _ _ k1 (Rlt_rewrite_r _ b)). cring_paths.
  Qed.

  (** * 3. The rest carry weight tending to 1 *)

  (** The indicator of a limit advantage 0. *)
  Definition adv_zero_ind `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ) (x : X) (a : A x) : R
    := match Rle_lt_dec ((Al hμ1 hη1) x a) 0 with
       | inl _ => match Rle_lt_dec 0 ((Al hμ1 hη1) x a) with inl _ => 1 | inr _ => 0 end
       | inr _ => 0
       end.

  Lemma adv_zero_cases `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ) (x : X) (a : A x)
    : ((adv_zero_ind hμ1 hη1 x a = 1) * ((Al hμ1 hη1) x a = 0)) + ((adv_zero_ind hμ1 hη1 x a = 0) * ((Al hμ1 hη1) x a <> 0)).
  Proof.
    unfold adv_zero_ind. destruct (Rle_lt_dec ((Al hμ1 hη1) x a) 0) as [h1 | h1].
    - destruct (Rle_lt_dec 0 ((Al hμ1 hη1) x a)) as [h2 | h2].
      + left. exact (idpath, Rle_antisym _ _ h1 h2).
      + right. exact (idpath, Rlt_neq_neg _ h2).
    - right. exact (idpath, Rlt_neq _ h1).
  Qed.

  Theorem zero_share_lim `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ) (x : X) (hμ : 0 < μ x)
    : Un_cv (fun k => list_sum (list_map (fun a => (adv_zero_ind hμ1 hη1) x a * p k x a) (acts x))) 1.
  Proof.
    assert (h0 : forall a, InList a (acts x) -> Un_cv (fun k => (1 - (adv_zero_ind hμ1 hη1) x a) * p k x
        a) 0).
    { intros a i. destruct (adv_zero_cases hμ1 hη1 x a) as [[e _] | [e hn]]; rewrite e.
      - refine (Un_cv_ext _ _ _ _ (Un_cv_const 0)). intros k. cring_paths.
      - refine (Un_cv_ext _ _ _ _ (weight_vanish hμ1 hη1 x hμ a i hn)). intros k. cring_paths. }
    pose proof (CV_list_sum (acts x) _ (fun _ => 0) h0) as hs.
    assert (e0 : forall l : list (A x), list_sum (list_map (fun _ => 0) l) = 0).
    { intros l. transitivity (list_sum (list_map (fun b => 0 * (fun _ => 0) b) l)).
      - apply list_sum_map_ext. intros b _. cring_paths.
      - rewrite list_sum_map_mult_l. cring_paths. }
    rewrite e0 in hs. pose proof (CV_minus _ _ _ _ (Un_cv_const 1) hs) as hm.
    assert (e1 : 1 - 0 = 1) by cring_paths. rewrite e1 in hm.
    refine (Un_cv_ext _ _ _ _ hm). intros k. cbn beta.
    transitivity (list_sum (list_map (p k x) (acts x))
                  - list_sum (list_map (fun b => (1 - (adv_zero_ind hμ1 hη1) x b) * p k x b) (acts x))).
    { rewrite (softmax_sum acts ne (th k) x). reflexivity. }
    rewrite <- list_sum_map_minus. apply list_sum_map_ext. intros a _. cring_paths.
  Qed.

  (** * 4. Examples *)

  Example adv_zero_ind_at_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ)
      (x : X) (a : A x) (e : (Al hμ1 hη1) x a = 0) : adv_zero_ind hμ1 hη1 x a = 1.
  Proof.
    destruct (adv_zero_cases hμ1 hη1 x a) as [[k _] | [_ n]]; [exact k | destruct (n e)].
  Qed.

  Example objective_start_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) : J 0 ≤ / (1 - γ).
  Proof. exact (objective_le hμ1 0). Qed.

End Vanish.
