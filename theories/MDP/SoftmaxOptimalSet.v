(** The optimal actions of an MDP and the squared Łojasiewicz
    inequality for their summed weight under softmax. Take rewards in
    [[0, 1]], start weights [μ > 0] summing to 1, and a rule [σ] on the
    listed actions that no listed action improves on. The optimal listed
    actions at [x] are those with [Q^σ(x, a) = V^σ(x)], and [w_θ(x)] is
    their summed weight. Every rule choosing optimal actions has value
    [V^σ], as [V^σ] is a fixed point of its Bellman operator, so it has
    [σ]'s gap. The rule choosing the heaviest optimal action, whose
    weight is at least [w_θ(x) / n_x] for [n_x] listed actions, then
    gives SoftmaxLojasiewicz's squared inequality with [w_θ(x) / K] for
    [K = Σ_x n_x]: Mei et al.'s lemma 8, third inequality, with [c / K]
    for their [c / √(S A)], and with no performance difference for
    stochastic policies. Examples: [σ]'s own action has indicator 1;
    [σ]'s gap is its own.

    Original, following Mei, Xiao, Szepesvári and Schuurmans, "On the
    global convergence rates of softmax policy gradient methods", arXiv
    2005.06392v3, the remark "Non-unique optimal actions" (page 5) and
    lemma 8's third inequality (equation (260), page 27); nothing
    copied.

    Contents:
    1. The optimal actions and their summed weight
    2. Rules choosing optimal actions
    3. The squared Łojasiewicz inequality for the summed weight
    4. Examples

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import List Notations OrderedRing CRingTactic CFieldTactic.
From Quince.Combinatorics Require Import FiniteTypes ListSum ListSumMap
  FiniteSum FiniteSumRing.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.MDP Require Import Pmf Mdp BellmanPolicy BellmanOptimal
  SoftmaxPolicy SoftmaxGradient SoftmaxRate SoftmaxGap SoftmaxLojasiewicz
  BanditLists.
Local Open Scope hierarchy_scope.

Section OptimalSet.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type} (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (hr0 : forall s a y, 0 ≤ reward s a y)
    (hr1 : forall s a y, reward s a y ≤ 1) (acts : forall s, list (A s))
    (ne : forall s, acts s <> nil) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ : X -> R)
    (hμ : forall s, 0 < μ s) (σ : DecRule (A := A)) (hσ : forall s, InList (σ s) (acts s)).

  Local Notation Vσ := (ltv t reward σ γ hγ0 hγ1).
  Local Notation gap := (softmax_gap t reward acts ne γ hγ0 hγ1 μ σ).
  Local Notation G θ := (grad_sq t reward acts ne γ hγ0 hγ1 μ θ).
  Local Notation n := (fsum (fun _ : X => 1)).
  Local Notation Kt := (fsum (fun x => INR (length (acts x)))).

  (** * 1. The optimal actions and their summed weight *)

  (** The indicator of an action attaining [V^σ(x)]. *)
  Definition opt_act_ind `{lem : ExcludedMiddle} `{ua : Univalence} (x : X) (a : A x) : R
    := match Rle_lt_dec (Vσ x) (act_value t reward γ Vσ x a) with inl _ => 1 | inr _ => 0 end.

  Lemma opt_act_ind_cases `{lem : ExcludedMiddle} `{ua : Univalence}
      (hopt : forall x a, InList a (acts x)
                        -> act_value t reward γ (ltv t reward σ γ hγ0 hγ1) x a
                           ≤ ltv t reward σ γ hγ0 hγ1 x)
      (x : X) (a : A x) (i : InList a (acts x))
    : ((opt_act_ind x a = 1) * (act_value t reward γ Vσ x a = Vσ x))
      + ((opt_act_ind x a = 0) * (act_value t reward γ Vσ x a < Vσ x)).
  Proof.
    unfold opt_act_ind. destruct (Rle_lt_dec (Vσ x) (act_value t reward γ Vσ x a)) as [h | h].
    - left. exact (idpath, Rle_antisym _ _ (hopt x a i) h).
    - right. exact (idpath, h).
  Qed.

  (** The summed weight of the listed optimal actions. *)
  Definition opt_weight `{lem : ExcludedMiddle} `{ua : Univalence}
      (θ : forall s, A s -> R) (x : X) : R
    := list_sum (list_map (fun a => opt_act_ind x a * softmax_weight acts θ x a) (acts x)).

  (** [σ]'s own action is optimal. *)
  Lemma rule_optimal `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : X) : act_value t reward γ Vσ x (σ x) = Vσ x.
  Proof. exact (ltv_bellman t reward γ hγ0 hγ1 σ x). Qed.

  Lemma opt_act_ind_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : X) (a : A x) : 0 ≤ opt_act_ind x a.
  Proof.
    unfold opt_act_ind. destruct (Rle_lt_dec (Vσ x) (act_value t reward γ Vσ x a)).
    - exact (Rlt_le_incl _ _ Rlt_0_1).
    - exact (Rle_refl _).
  Qed.

  (** The summed weight is at least [σ]'s weight. *)
  Lemma rule_le_opt_weight `{lem : ExcludedMiddle} `{ua : Univalence}
      (hopt : forall x a, InList a (acts x)
                        -> act_value t reward γ (ltv t reward σ γ hγ0 hγ1) x a
                           ≤ ltv t reward σ γ hγ0 hγ1 x)
      (θ : forall s, A s -> R) (x : X)
    : softmax_weight acts θ x (σ x) ≤ opt_weight θ x.
  Proof.
    unfold opt_weight.
    refine (Rle_trans _ _ _ _ (list_sum_map_inlist_le
                                 (fun a => opt_act_ind x a * softmax_weight acts θ x a) (acts x)
                                 _ (σ x) (hσ x))).
    - cbv beta. destruct (opt_act_ind_cases hopt x (σ x) (hσ x)) as [[e _] | [_ q]].
      + rewrite e. refine (Rle_rewrite_r _ (Rle_refl _)). cring_paths.
      + rewrite (rule_optimal x) in q. destruct (Rlt_not_le _ _ q (Rle_refl _)).
    - intros a _. exact (Rmult_le_pos _ _ (opt_act_ind_nonneg x a) (softmax_nonneg acts ne θ x a)).
  Qed.

  (** * 2. Rules choosing optimal actions *)

  (** A rule choosing optimal actions has value [V^σ], as [V^σ] is a
      fixed point of its Bellman operator. *)
  Lemma ltv_optimal_rule `{lem : ExcludedMiddle} `{ua : Univalence} (σ' : DecRule (A := A))
    (h : forall x, act_value t reward γ Vσ x (σ' x) = Vσ x)
    : ltv t reward σ' γ hγ0 hγ1 = Vσ.
  Proof.
    symmetry. refine (bellman_fixed_unique t reward γ hγ0 hγ1 σ' Vσ (path_forall _ _ h)).
  Qed.

  Lemma softmax_gap_rule `{lem : ExcludedMiddle} `{ua : Univalence} (σ' : DecRule (A := A))
    (h : forall x, act_value t reward γ Vσ x (σ' x) = Vσ x) (θ : forall s, A s -> R)
    : softmax_gap t reward acts ne γ hγ0 hγ1 μ σ' θ = gap θ.
  Proof. unfold softmax_gap. rewrite (ltv_optimal_rule σ' h). reflexivity. Qed.

  (** The heaviest optimal listed action carries at least the summed
      weight over the number of listed actions. *)
  Lemma heaviest_optimal `{lem : ExcludedMiddle} `{ua : Univalence}
      (hopt : forall x a, InList a (acts x)
                        -> act_value t reward γ (ltv t reward σ γ hγ0 hγ1) x a
                           ≤ ltv t reward σ γ hγ0 hγ1 x)
      (θ : forall s, A s -> R) (x : X)
    : {a : A x & prod (prod (InList a (acts x)) (act_value t reward γ Vσ x a = Vσ x))
                   (opt_weight θ x ≤ INR (length (acts x)) * softmax_weight acts θ x a)}.
  Proof.
    set (P := fun a : A x => Vσ x ≤ act_value t reward γ Vσ x a).
    assert (dP : forall a, P a + (P a -> Empty)).
    { intros a. unfold P. destruct (Rle_lt_dec (Vσ x) (act_value t reward γ Vσ x a)) as [k | k].
      - exact (inl k).
      - right. intros k'. exact (Rlt_not_le _ _ k k'). }
    destruct (list_least (acts x) P dP (fun a => - softmax_weight acts θ x a))
      as [no | [b [[ib pb] mb]]].
    - destruct (no (σ x) (hσ x) (Rle_rewrite_r (rule_optimal x)^ (Rle_refl _))).
    - exists b. refine ((ib, Rle_antisym _ _ (hopt x b ib) pb), _).
      assert (hl : forall a, InList a (acts x)
                             -> opt_act_ind x a * softmax_weight acts θ x a
                                ≤ softmax_weight acts θ x b).
      { intros a i. destruct (opt_act_ind_cases hopt x a i) as [[e q] | [e _]]; rewrite e.
        - pose proof (mb a i (Rle_rewrite_r q^ (Rle_refl _))) as k. cbv beta in k.
          assert (e1 : 1 * softmax_weight acts θ x a = softmax_weight acts θ x a) by cring_paths.
          rewrite e1. linarith.
        - assert (e0 : 0 * softmax_weight acts θ x a = 0) by cring_paths. rewrite e0.
          exact (softmax_nonneg acts ne θ x b). }
      pose proof (list_sum_map_le_const _ _ (acts x) hl) as hs. rewrite <- INR_of_nat in hs.
      exact hs.
  Qed.

  (** * 3. The squared Łojasiewicz inequality for the summed weight *)

  Lemma length_le_total `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : X) : INR (length (acts x)) ≤ Kt.
  Proof.
    refine (fsum_term_le (fun x => INR (length (acts x))) (fun y => _) x).
    pose proof (list_length_ge_one (acts y) (ne y)). pose proof Rlt_0_1. linarith.
  Qed.

  (** At least one listed action in all, as [μ] sums to 1. *)
  Lemma total_ge_one `{lem : ExcludedMiddle} `{ua : Univalence} (hμ1 : fsum μ = 1) : 1 ≤ Kt.
  Proof.
    refine (Rle_trans _ _ _ (states_ge_one μ hμ hμ1) (fsum_le _ _ (fun x => _))).
    exact (list_length_ge_one (acts x) (ne x)).
  Qed.

  (** Mei et al.'s lemma 8, third inequality, for the summed weight,
      with [c / K] for their [c / √(S A)]. *)
  Theorem gap_sq_le_weight `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1)
      (hopt : forall x a, InList a (acts x)
                        -> act_value t reward γ (ltv t reward σ γ hγ0 hγ1) x a
                           ≤ ltv t reward σ γ hγ0 hγ1 x)
      (θ : forall s, A s -> R) (m c : R) (hm : 0 < m) (hc : 0 < c)
    (hμm : forall x, m ≤ μ x) (hpc : forall x, c ≤ opt_weight θ x)
    : (gap θ * ((1 - γ) * (m * (c / Kt)))) * (gap θ * ((1 - γ) * (m * (c / Kt))))
      ≤ n * G θ.
  Proof.
    pose proof (total_ge_one hμ1) as hK. assert (hK0 : 0 < Kt) by (pose proof Rlt_0_1; linarith).
    set (σ' := fun x => (heaviest_optimal hopt θ x).1).
    assert (ho : forall x, act_value t reward γ Vσ x (σ' x) = Vσ x)
      by (intros x; exact (snd (fst (heaviest_optimal hopt θ x).2))).
    pose proof (ltv_optimal_rule σ' ho) as eV.
    assert (hσ' : forall s, InList (σ' s) (acts s))
      by (intros s; exact (fst (fst (heaviest_optimal hopt θ s).2))).
    assert (hopt' : forall x a, InList a (acts x)
                                -> act_value t reward γ (ltv t reward σ' γ hγ0 hγ1) x a
                                   ≤ ltv t reward σ' γ hγ0 hγ1 x)
      by (rewrite eV; exact hopt).
    assert (hcK : 0 < c / Kt) by exact (Rmult_lt_0_compat _ _ hc (Rinv_pos _ hK0)).
    assert (hpc' : forall x, c / Kt ≤ softmax_weight acts θ x (σ' x)).
    { intros x. pose proof (snd (heaviest_optimal hopt θ x).2) as k.
      pose proof (length_le_total x) as l.
      pose proof (softmax_nonneg acts ne θ x (σ' x)) as w0.
      pose proof (Rmult_le_compat_r _ _ _ w0 l) as k2.
      assert (k3 : c ≤ Kt * softmax_weight acts θ x (σ' x)).
      { pose proof (hpc x). linarith. }
      refine (Rle_rewrite_r _ (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ hK0)) k3)).
      cfield_paths. repeat split; positivity. }
    pose proof (gap_sq_le t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ σ' hσ' θ m (c / Kt)
                  hm hcK hμm hμ1 hopt' hpc') as q.
    rewrite (softmax_gap_rule σ' ho θ) in q. exact q.
  Qed.

  (** * 4. Examples *)

  (** [σ]'s own action has indicator 1. *)
  Example opt_act_ind_rule `{lem : ExcludedMiddle} `{ua : Univalence}
      (hopt : forall x a, InList a (acts x)
                        -> act_value t reward γ (ltv t reward σ γ hγ0 hγ1) x a
                           ≤ ltv t reward σ γ hγ0 hγ1 x)
      (x : X) : opt_act_ind x (σ x) = 1.
  Proof.
    destruct (opt_act_ind_cases hopt x (σ x) (hσ x)) as [[e _] | [_ q]]; [exact e |].
    rewrite (rule_optimal x) in q. destruct (Rlt_not_le _ _ q (Rle_refl _)).
  Qed.

  (** [σ] itself chooses optimal actions, so its gap is unchanged. *)
  Example softmax_gap_self `{lem : ExcludedMiddle} `{ua : Univalence} (θ : forall s, A s -> R)
    : softmax_gap t reward acts ne γ hγ0 hγ1 μ σ θ = gap θ.
  Proof. exact (softmax_gap_rule σ rule_optimal θ). Qed.


End OptimalSet.
