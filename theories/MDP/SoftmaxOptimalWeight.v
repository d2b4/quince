(** The optimal actions' summed weight is bounded below along exact
    softmax policy gradient on an MDP, so Mei et al.'s [O(1/t)] rate
    holds from any start without SoftmaxRuleWeight's hypothesis that the
    optimal action is unique. Take rewards in [[0, 1]], start weights
    [μ > 0] at every state summing to 1, any start [θ₁], and a rule [σ]
    on the listed actions that no listed action improves on. By
    SoftmaxOptimal an action of limit advantage 0 is optimal, so by
    SoftmaxVanish the summed weight [w_{θ_k}(x)] of the optimal actions
    (SoftmaxOptimalSet) tends to 1, and is at least [1/2] from some time
    on. Earlier it is at least [π_k(σ(x) | x) > 0], so [w] has a positive
    lower bound [c] over all times and states (lemma 9 for the summed
    weight). SoftmaxOptimalSet's squared Łojasiewicz inequality, with a
    rule that may change from step to step, and SoftmaxRate's
    pseudo-rate then give the rate with [c / K], for [K] listed actions
    in all, at every [T] (theorem 4). Example: the summed weight along
    the iterates is positive.

    Original, following Mei, Xiao, Szepesvári and Schuurmans, "On the
    global convergence rates of softmax policy gradient methods", arXiv
    2005.06392v3, the remark "Non-unique optimal actions" (page 5); the
    paper proves lemma 9 (pages 30 to 33) and theorem 4 (page 6) for a
    unique optimal action only, and their form for the summed weight
    here is new; nothing copied.

    Contents:
    1. A lower bound at all times and states (lemma 9)
    2. The rate from any start (theorem 4)
    3. Examples

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core
  ExcludedMiddle.
From Quince.Hierarchy Require Import List Operations Notations Monoid Ring
  OrderedRing Group CRingTactic CFieldTactic.
From Quince.Combinatorics Require Import FiniteTypes ListSumMap FiniteSum.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities MinMax
  Dist.
From Quince.Analysis Require Import Sequences.
From Quince.MDP Require Import Pmf Mdp BellmanOptimal SoftmaxPolicy
  SoftmaxStep SoftmaxRate SoftmaxGap SoftmaxLimits SoftmaxVanish SoftmaxScores
  SoftmaxOptimal SoftmaxRuleWeight SoftmaxOptimalSet BanditLists.
Local Open Scope hierarchy_scope.

Section OptimalWeight.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type} (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (hr0 : forall s a y, 0 ≤ reward s a y)
    (hr1 : forall s a y, reward s a y ≤ 1) (acts : forall s, list (A s))
    (ne : forall s, acts s <> nil) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ : X -> R)
    (hμ0 : forall s, 0 ≤ μ s) (hμ : forall s, 0 < μ s) (θ1 : forall s, A s -> R)
    (σ : DecRule (A := A)) (hσ : forall s, InList (σ s) (acts s)).

  Local Notation Vσ := (ltv t reward σ γ hγ0 hγ1).
  Local Notation gap := (softmax_gap t reward acts ne γ hγ0 hγ1 μ σ).
  Local Notation η := (step_size γ).
  Local Notation hη0 := (step_size_pos γ hγ0 hγ1).
  Local Notation hη1 := (Rle_refl (step_size γ)).
  Local Notation th k := (softmax_iter t reward acts ne γ hγ0 hγ1 μ θ1 k).
  Local Notation p k := (softmax_weight acts (th k)).
  Local Notation Al hμ1 := (adv_lim t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0 θ1 hμ1 hη1).
  Local Notation oind := (opt_act_ind t reward γ hγ0 hγ1 σ).
  Local Notation optw := (opt_weight t reward acts γ hγ0 hγ1 σ).
  Local Notation ind hμ1 := (adv_zero_ind t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0 θ1 hμ1 hη1).

  (** * 1. A lower bound at all times and states (lemma 9) *)

  (** An action of limit advantage 0 is optimal: the limit value is
      [V^σ] (SoftmaxOptimal). *)
  Lemma adv_zero_optimal `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1)
      (hopt : forall x a, InList a (acts x)
                        -> act_value t reward γ (ltv t reward σ γ hγ0 hγ1) x a
                           ≤ ltv t reward σ γ hγ0 hγ1 x)
      (x : X) (a : A x) (i : InList a (acts x)) (h : (Al hμ1) x a = 0)
    : act_value t reward γ Vσ x a = Vσ x.
  Proof.
    assert (e : value_lim t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0 θ1 hμ1 hη1 = Vσ).
    { apply path_forall. intros y.
      exact (value_lim_rule t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 hμ η hη0 θ1 hμ1 hη1 σ hσ
          hopt y). }
    rewrite <- e, <- (q_lim_act t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0 θ1 hμ1 hη1 x a).
    unfold adv_lim in h. exact (group_eq_of_op_inv (op := plus) _ _ h).
  Qed.

  Theorem opt_weight_eventually `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1)
      (hopt : forall x a, InList a (acts x)
                        -> act_value t reward γ (ltv t reward σ γ hγ0 hγ1) x a
                           ≤ ltv t reward σ γ hγ0 hγ1 x)
      (x : X)
    : merely {K : nat & forall k, (K <= k)%nat -> / 2 ≤ optw (th k) x}.
  Proof.
    pose proof (Rhalf_pos _ Rlt_0_1) as h2.
    refine (Trunc_functor (-1) _ (zero_share_lim t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0
        θ1 hμ1 hη1
                                    x (hμ x) _ h2)).
    intros [K hK]. exists K. intros k hk.
    pose proof (fst (Rdist_lt_bounds _ _ _ (hK k hk))) as b.
    assert (hl : forall a, InList a (acts x) -> (ind hμ1) x a * p k x a ≤ oind x a * p k x a).
    { intros a i. pose proof (softmax_nonneg acts ne (th k) x a) as w0.
      destruct (adv_zero_cases t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0 θ1 hμ1 hη1 x a)
        as [[e z] | [e _]]; rewrite e.
      - destruct (opt_act_ind_cases t reward acts γ hγ0 hγ1 σ hopt x a i) as [[e' _] | [_ q]].
        + rewrite e'. exact (Rle_refl _).
        + rewrite (adv_zero_optimal hμ1 hopt x a i z) in q. destruct (Rlt_not_le _ _ q (Rle_refl _)).
      - assert (e0 : 0 * p k x a = 0) by cring_paths. rewrite e0.
        exact (Rmult_le_pos _ _ (opt_act_ind_nonneg t reward γ hγ0 hγ1 σ x a) w0). }
    pose proof (list_sum_map_le _ _ (acts x) hl) as hs. unfold opt_weight.
    refine (Rle_trans _ _ _ _ hs). refine (Rle_trans _ _ _ _ (Rlt_le_incl _ _ b)).
    refine (Rle_rewrite_r _ (Rle_refl _)). cfield_paths. repeat split; positivity.
  Qed.

  Lemma opt_weight_state `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1)
      (hopt : forall x a, InList a (acts x)
                        -> act_value t reward γ (ltv t reward σ γ hγ0 hγ1) x a
                           ≤ ltv t reward σ γ hγ0 hγ1 x)
      (x : X)
    : merely {c : R & ((0 < c) * (forall k, c ≤ optw (th k) x))%type}.
  Proof.
    refine (Trunc_functor (-1) _ (opt_weight_eventually hμ1 hopt x)). intros [K hK].
    destruct (nat_pos_lower (fun k => p k x (σ x))
                (fun k => weight_pos t reward acts ne γ hγ0 hγ1 μ η θ1 k x (σ x)) K) as [e [he hk]].
    exists (Rmin e (/ 2)). split.
    - exact (Rmin_pos _ _ he (Rinv_pos _ Rlt_0_2)).
    - intros k. destruct (leq_dichotomy k K) as [l | l].
      + refine (Rle_trans _ _ _ (Rmin_l _ _) (Rle_trans _ _ _ (hk k l) _)).
        exact (rule_le_opt_weight t reward acts ne γ hγ0 hγ1 σ hσ hopt (th k) x).
      + exact (Rle_trans _ _ _ (Rmin_r _ _) (hK k (leq_succ_l l))).
  Qed.

  (** Lemma 9 for the summed weight. *)
  Theorem opt_weight_lower `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1)
      (hopt : forall x a, InList a (acts x)
                        -> act_value t reward γ (ltv t reward σ γ hγ0 hγ1) x a
                           ≤ ltv t reward σ γ hγ0 hγ1 x)
    : merely {c : R & ((0 < c) * (c ≤ 1) * (forall k x, c ≤ optw (th k) x))%type}.
  Proof.
    refine (Trunc_functor (-1) _ (finite_choice _ (fun _ => tt) (opt_weight_state hμ1 hopt))). intros g.
    destruct (finite_pos_lower (fun x => (g x).1) (fun x => fst (g x).2)) as [c [[hc hc1] hb]].
    exists c. refine ((hc, hc1), _). intros k x. exact (Rle_trans _ _ _ (hb x) (snd (g x).2 k)).
  Qed.

  (** * 2. The rate from any start (theorem 4) *)

  Theorem softmax_rate_any_weight `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1)
      (hopt : forall x a, InList a (acts x)
                        -> act_value t reward γ (ltv t reward σ γ hγ0 hγ1) x a
                           ≤ ltv t reward σ γ hγ0 hγ1 x)
      (m : R) (hm : 0 < m) (hm1 : m ≤ 1) (hμm : forall x, m ≤ μ x)
    : merely {c : R & prod (0 < c)
                       (forall T, gap (th T) * (1 + rate_coef γ m c * INR T) ≤ / (1 - γ))}.
  Proof.
    refine (Trunc_functor (-1) _ (opt_weight_lower hμ1 hopt)). intros [c [[hc hc1] hb]].
    pose proof (gap_sq_le_weight t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ σ hσ hμ1 hopt)
      as hl.
    pose proof (total_ge_one acts ne μ hμ hμ1) as hK.
    set (Kt := fsum _) in hK, hl. pose proof (Rlt_le_trans _ _ _ Rlt_0_1 hK) as hK0.
    assert (hcK : 0 < c / Kt) by exact (Rmult_lt_0_compat _ _ hc (Rinv_pos _ hK0)).
    assert (hcK1 : c / Kt ≤ 1).
    { pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ hK0))
                    (Rle_trans _ _ _ hc1 hK)) as q.
      refine (Rle_rewrite_r _ q). cfield_paths. repeat split; positivity. }
    exists (c / Kt). split; [exact hcK |]. intros T.
    exact (softmax_pseudo_rate_loj t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ σ hμ1 hopt θ1
             m (c / Kt) hm hcK hm1 hcK1 T (fun k _ => hl (th k) m c hm hc hμm (fun x => hb k x))).
  Qed.

  (** * 3. Examples *)

  (** The summed weight along the iterates is positive. *)
  Example opt_weight_iter_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      (hopt : forall x a, InList a (acts x)
                        -> act_value t reward γ (ltv t reward σ γ hγ0 hγ1) x a
                           ≤ ltv t reward σ γ hγ0 hγ1 x)
      (k : nat) (x : X) : 0 < optw (th k) x.
  Proof.
    exact (Rlt_le_trans _ _ _ (weight_pos t reward acts ne γ hγ0 hγ1 μ η θ1 k x (σ x))
             (rule_le_opt_weight t reward acts ne γ hγ0 hγ1 σ hσ hopt (th k) x)).
  Qed.

End OptimalWeight.
