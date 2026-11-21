(** Theorem 2 of Azar, Munos and Kappen at its parameters, through a
    union over the rules. In the setting of [MDP/SampleComplexity], with
    [N = n + 1] draws at every pair, [M] state-action pairs, [K] pairs of
    a rule and a state-action pair, [β = 1/(1 - γ)] and [B = ρβ]: take
    [MDP/OptimalSampleBudget]'s radii at the level [L = ln(12M/δ)] and
    [MDP/RuleDevUnion]'s events at [√(2L'/N)] for the rules' level
    [L' = ln(4K/δ)]. The union of the two families has probability at
    most [δ], and off it, once [N ≥ β³L] and [N ≥ 8γ²β²L'], every rule
    [σ] greedy for the [m]th plug-in Q-value iterate has
    [‖V^σ - V*‖ ≤ 40ρβ^{3/2}√(L/N) + 12γᵐρβ²]: [MDP/RuleLossBound]'s
    lemma 14 with its factor [1/(1 - γβ√(2L'/N)) ≤ 2]. So with
    probability at least [1 - δ] the values and the Q-values of every
    such rule are within [2ε] of the optimum once also
    [100ρ²β³L ≤ (ε/4)²N] and [m ≥ ln(12ρβ²/ε)/ln(1/γ)]. The bounds on the
    parameters and the rules' level are [MDP/RuleBudgetParams], split
    from this file on 2026-10-29 (fix of S15-12).

    Original, following Azar, Munos and Kappen, "Minimax PAC bounds on
    the sample complexity of reinforcement learning with a generative
    model", Machine Learning 91(3), 2013, read in the authors'
    manuscript hal-00831875v1: theorem 2 (p. 7, rendered), a budget of
    order [β³N log(N/δ)/ε²] for [‖Q* - Q^{π_k}‖ ≤ ε] with probability
    [1 - δ] after [k] of order [log(β/ε)/log(1/γ)] iterations, for
    [ε < c'√(β/(γ|X|))], and the end of the proof of lemma 14 with the
    proof of theorem 2 (p. 18, rendered). Differences: the rules' union
    of [MDP/RuleDevUnion] in place of lemmas 12 and 13, so the second
    condition on [N] has [L'], of order [|X| log |A| + log(M/δ)], where
    the paper's condition (25) has [|X| log(N/δ)]; both conditions on
    [N] stay hypotheses, where the paper folds the second into the
    budget by its bound on [ε]; the bound is [2ε], in values and
    Q-values, with the constants the proof gives.

    Contents:
    1. The union of the two families
    2. Theorem 2

    Layer: MDP.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations Subsets CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities
  Archimedean Abs Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Ln Sqrt.
From Quince.Combinatorics Require Import FiniteTypes ClassCount.
From Quince.Topology Require Import SupMetric.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence.
From Quince.MDP Require Import Pmf PmfExpectation Mdp QValues BellmanOptimal OptimalPolicy SampleComplexity
  OptimalSampleComplexity SampleBudgetBound SampleBudgetLevel OptimalSampleBudget
  SampleBudgetIterates SampleBudgetQIterates GreedyQLoss RuleDevUnion RuleLossBound
  PluginRuleLoss RuleBudgetParams.
Local Open Scope hierarchy_scope.

(** * 1. The union of the two families *)

#[local] Existing Instance OptimalSampleComplexity.finite_pairs.
#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section RuleSampleBudget.

  Context {Ω : Type} `{IsSigmaAlgebra Ω}
    (P : (Ω -> HProp) -> R).

  Context {X : Type} `{Finite X} {A : X -> Type} `{forall s, Finite (A s)}
    (inh : forall s, merely (A s)) (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1).

  Context (n : nat) (Y : forall s, A s -> nat -> Ω -> X).

  Context (ρ : R) (hρ0 : 0 < ρ).

  #[local] Instance finite_rules_budget `{ua : Univalence} : Finite (DecRule (A := A)) := finite_forall A.

  Local Notation Vt := (opt_value inh t reward γ hγ0 hγ1).
  Local Notation Q := (opt_q inh t reward γ hγ0 hγ1).
  Local Notation Lt σ := (ltv t reward σ γ hγ0 hγ1).
  Local Notation N := (INR (S n)).
  Local Notation β := (/ (1 - γ)).
  Local Notation B := (ρ * / (1 - γ)).
  Local Notation level δ := (budget_level (A := A) (δ / 2)).
  Local Notation rlevel δ := (rule_level (A := A) δ).

  (** The two families: (b3a)'s at the level [ln(12M/δ)] and the rules'
      at [√(2L'/N)]. *)
  Definition rule_budget_event `{lem : ExcludedMiddle} `{ua : Univalence} (δ : R) : Ω -> HProp
    := rule_loss_event inh t reward γ hγ0 hγ1 n Y ρ (var_slack γ n ρ (level δ)) (level δ)
         (sq_radius γ n ρ (level δ)) (dev_radius γ n ρ (level δ)) (sqrt (2 * rlevel δ / N)).

  Lemma rules_pos `{lem : ExcludedMiddle} `{ua : Univalence} (s0 : X) : 0 < INR (fcard (DecRule (A := A) * {x : X & A x})).
  Proof.
    pose proof (inh s0) as a0.
    pose proof (greedy_merely inh t reward γ Vt) as g.
    strip_truncations. destruct g as [σ _].
    exact (INR_lt 0 _ (fcard_pos (σ, (s0; a0)))).
  Qed.

  Lemma measurable_rule_budget_event `{lem : ExcludedMiddle} `{ua : Univalence}
    (hYm : forall s a (g : X -> R) k, IsMeasurableMap (fun ω => g (Y s a k ω)))
    (hYe : forall s a (g : X -> R) k,
             expectation P (fun ω => g (Y s a k ω)) = pmf_expect (t s a) g)
    (δ : R) : is_measurable (rule_budget_event δ).
  Proof.
    exact (measurable_join _ _
             (measurable_opt_union_event P inh t reward γ hγ0 hγ1 n Y ρ hYm hYe _ _ _ _)
             (measurable_rules_bad_event P inh t reward γ hγ0 hγ1 n Y hYm hYe _)).
  Qed.

  Theorem prob_rule_budget_event `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
    (hYm : forall s a (g : X -> R) k, IsMeasurableMap (fun ω => g (Y s a k ω)))
    (hYi : forall s a (g : X -> R), IndependentRVSeq P (fun k ω => g (Y s a k ω)))
    (hYe : forall s a (g : X -> R) k,
             expectation P (fun ω => g (Y s a k ω)) = pmf_expect (t s a) g)
    (hρ : forall s a y, Rabs (reward s a y) ≤ ρ)
    (δ : R) (hδ0 : 0 < δ) (hδ1 : δ < 1) (s0 : X)
    : P (rule_budget_event δ) ≤ δ.
  Proof.
    assert (h2 : 0 < δ / 2) by exact (Rdiv_pos _ _ hδ0 Rlt_0_2).
    pose proof (half_lt_one δ hδ1) as h2'.
    pose proof (rule_level_pos (rules_pos s0) δ hδ0 hδ1) as hL'.
    refine (Rle_trans _ _ _
              (prob_join_le P _ _
                 (measurable_opt_union_event P inh t reward γ hγ0 hγ1 n Y ρ hYm hYe _ _ _ _)
                 (measurable_rules_bad_event P inh t reward γ hγ0 hγ1 n Y hYm hYe _)) _).
    pose proof (prob_budget_event P inh t reward γ hγ0 hγ1 n Y ρ hρ0 hYm hYi hYe hρ
                  (δ / 2) h2 h2' s0) as h1.
    pose proof (prob_rules_bad_event_level P inh t reward γ hγ0 hγ1 n Y hYm hYi hYe
                  (rlevel δ) (Rlt_le_incl _ _ hL')) as hr.
    rewrite (fsum_rule_level (rules_pos s0) δ hδ0) in hr.
    assert (e : δ / 2 + δ / 2 = δ) by (cfield_paths; apply Rlt_neq; exact Rlt_0_2).
    linarith.
  Qed.

  (** * 2. Theorem 2 *)

  Section OffEvent.

    Context (δ : R) (hδ0 : 0 < δ) (hδ1 : δ < 1) (s0 : X) (ω : Ω).

    (** Lemma 14 at the parameters. *)
    Theorem greedy_iterate_level `{lem : ExcludedMiddle} `{ua : Univalence} (hρ : forall s a y, Rabs (reward s a y) ≤ ρ)
      (hN : β * β * β * level δ ≤ N) (hNr : 8 * (γ * γ) * (β * β) * rlevel δ ≤ N)
      (hω : ~ rule_budget_event δ ω) (m : nat) (σ : DecRule)
      (gσ : IsGreedyQ (q_iterate inh (plugin n Y ω) reward γ m) σ)
      : sup_dist (Lt σ) Vt
        ≤ 4 * (10 * ρ * (β * sqrt β) * sqrt (level δ / N)) + 12 * (pow γ m * ρ * (β * β)).
    Proof.
      assert (h2 : 0 < δ / 2) by exact (Rdiv_pos _ _ hδ0 Rlt_0_2).
      pose proof (half_lt_one δ hδ1) as h2'.
      pose proof (budget_level_pos (pairs_pos inh s0) (δ / 2) h2 h2') as hL.
      pose proof (rule_level_pos (rules_pos s0) δ hδ0 hδ1) as hL'.
      set (L := level δ) in *. set (L' := rlevel δ) in *.
      destruct (radii_nonneg γ n ρ hγ1 hρ0 _ (Rlt_le_incl _ _ hL)) as [[hr1 hr2] hr3].
      assert (h1γ : 0 < 1 - γ) by linarith.
      pose proof (Rinv_pos _ h1γ) as hb.
      assert (hκ : γ * sqrt (2 * L' / N) * β ≤ / 2)
        by exact (rule_factor_le γ n hγ0 hγ1 L' (Rlt_le_incl _ _ hL') hNr).
      assert (hκ1 : γ * sqrt (2 * L' / N) * β < 1).
      { assert (e : / 2 + / 2 = 1) by (cfield_paths; apply Rlt_neq; exact Rlt_0_2).
        pose proof (Rinv_pos _ Rlt_0_2). linarith. }
      (** Passing [hω] to the lemma directly does not finish; [exact] converts it. *)
      assert (hω' : ~ rule_loss_event inh t reward γ hγ0 hγ1 n Y ρ (var_slack γ n ρ L) L
                      (sq_radius γ n ρ L) (dev_radius γ n ρ L) (sqrt (2 * L' / N)) ω)
        by exact hω.
      pose proof (q_iterate_rule_loss inh t reward γ hγ0 hγ1 n Y ρ hρ0 (var_slack γ n ρ L) L
                    (sq_radius γ n ρ L) (dev_radius γ n ρ L) (sqrt (2 * L' / N))
                    hr3 (Rlt_le_incl _ _ hL) hr2 (sqrt_pos _) ω hρ hκ1 hω' m σ gσ) as h.
      set (g := 2 * (pow γ m * B) * / (1 - γ)) in h.
      assert (hg0 : 0 ≤ g).
      { unfold g. apply Rmult_le_pos; [| exact (Rlt_le_incl _ _ hb)].
        apply Rmult_le_pos; [linarith |].
        exact (Rmult_le_pos _ _ (pow_le γ m hγ0)
                 (Rmult_le_pos _ _ (Rlt_le_incl _ _ hρ0) (Rlt_le_incl _ _ hb))). }
      rewrite var_dev_bound_shift in h.
      set (c0 := var_dev_bound γ n ρ L (sq_radius γ n ρ L + 2 * B * dev_radius γ n ρ L
                                        + var_slack γ n ρ L) (dev_radius γ n ρ L * / (1 - γ)))
        in h.
      assert (hc0 : c0 ≤ 10 * ρ * (β * sqrt β) * sqrt (L / N))
        by exact (budget_bound_le γ ρ L N hγ0 hγ1 hρ0 (Rlt_le_incl _ _ hL) (INR_S_pos n) hN).
      assert (hc00 : 0 ≤ c0)
        by exact (var_dev_bound_nonneg γ hγ0 hγ1 n ρ hρ0 L _ _ (Rlt_le_incl _ _ hL)
                    (Rmult_le_pos _ _ hr2 (Rlt_le_incl _ _ hb))).
      pose proof (shift_le γ n hγ0 hγ1 L g (Rlt_le_incl _ _ hL) hg0 hN) as hs.
      assert (hs0 : 0 ≤ sqrt (2 * L / N) * γ * g * β)
        by exact (Rmult_le_pos _ _ (Rmult_le_pos _ _ (Rmult_le_pos _ _ (sqrt_pos _) hγ0) hg0)
                    (Rlt_le_incl _ _ hb)).
      pose proof (half_factor_le (c0 + sqrt (2 * L / N) * γ * g * β + g + c0)
                    (γ * sqrt (2 * L' / N) * / (1 - γ)) ltac:(linarith) hκ) as hf.
      assert (eg : g = 2 * (pow γ m * ρ * (β * β))) by (unfold g; cring_paths).
      clear hω hω'.
      linarith.
    Qed.

  End OffEvent.

  (** Theorem 2: with probability at least [1 - δ], the values and the
      Q-values of every rule greedy for the [m]th plug-in iterate within
      [2ε] of the optimum. *)
  Theorem greedy_iterate_budget `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
    (hYm : forall s a (g : X -> R) k, IsMeasurableMap (fun ω => g (Y s a k ω)))
    (hYi : forall s a (g : X -> R), IndependentRVSeq P (fun k ω => g (Y s a k ω)))
    (hYe : forall s a (g : X -> R) k,
             expectation P (fun ω => g (Y s a k ω)) = pmf_expect (t s a) g)
    (hρ : forall s a y, Rabs (reward s a y) ≤ ρ)
    (δ ε : R) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε) (s0 : X)
    (hN : β * β * β * level δ ≤ N) (hNr : 8 * (γ * γ) * (β * β) * rlevel δ ≤ N)
    (hNε : 100 * (ρ * ρ) * (β * β * β) * level δ ≤ ε / 4 * (ε / 4) * N)
    : { E : Ω -> HProp & (is_measurable E * (1 - δ ≤ P E)
          * forall ω, E ω -> forall (m : nat) (σ : DecRule),
              IsGreedyQ (q_iterate inh (plugin n Y ω) reward γ m) σ ->
              12 * (pow γ m * ρ * (β * β)) ≤ ε ->
              (sup_dist (Lt σ) Vt ≤ 2 * ε)
              * (forall s a, Rabs (qvalue t reward γ hγ0 hγ1 σ s a - Q (s; a)) ≤ 2 * ε))%type }.
  Proof.
    refine (complement (rule_budget_event δ); (_, _, _)).
    - exact (measurable_compl _ (measurable_rule_budget_event hYm hYe δ)).
    - rewrite (prob_compl P _ (measurable_rule_budget_event hYm hYe δ)).
      pose proof (prob_rule_budget_event hYm hYi hYe hρ δ hδ0 hδ1 s0). linarith.
    - intros ω hω m σ gσ hm.
      assert (h2 : 0 < δ / 2) by exact (Rdiv_pos _ _ hδ0 Rlt_0_2).
      assert (hL : 0 ≤ level δ)
        by exact (Rlt_le_incl _ _ (budget_level_pos (pairs_pos inh s0) (δ / 2) h2
                                     (half_lt_one δ hδ1))).
      pose proof (greedy_iterate_level δ hδ0 hδ1 s0 ω hρ hN hNr hω m σ gσ) as h.
      pose proof (loss_radius_le γ n ρ hγ0 hγ1 hρ0 (level δ) ε hL hε hNε) as hr.
      assert (hd : sup_dist (Lt σ) Vt ≤ 2 * ε) by linarith.
      refine (hd, _). intros s a.
      rewrite opt_q_act_value. unfold qvalue.
      refine (Rle_trans _ _ _ (act_value_dist t reward γ hγ0 _ _ s a) _).
      pose proof (Rmult_le_compat_l _ _ _ hγ0 hd) as h1.
      pose proof (sup_dist_nonneg (Lt σ) Vt) as h0.
      pose proof (Rmult_le_compat_r _ _ _ (ltac:(linarith) : 0 ≤ 2 * ε) (Rlt_le_incl _ _ hγ1))
        as h3.
      rewrite (ltac:(cring_paths) : 1 * (2 * ε) = 2 * ε) in h3.
      linarith.
  Qed.

  (** With the number of iterations: [m ≥ ln(12ρβ²/ε)/ln(1/γ)]. *)
  Corollary greedy_iterate_budget_count `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
    (hYm : forall s a (g : X -> R) k, IsMeasurableMap (fun ω => g (Y s a k ω)))
    (hYi : forall s a (g : X -> R), IndependentRVSeq P (fun k ω => g (Y s a k ω)))
    (hYe : forall s a (g : X -> R) k,
             expectation P (fun ω => g (Y s a k ω)) = pmf_expect (t s a) g)
    (hρ : forall s a y, Rabs (reward s a y) ≤ ρ)
    (δ ε : R) (hγ : 0 < γ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε : 0 < ε) (s0 : X)
    (hN : β * β * β * level δ ≤ N) (hNr : 8 * (γ * γ) * (β * β) * rlevel δ ≤ N)
    (hNε : 100 * (ρ * ρ) * (β * β * β) * level δ ≤ ε / 4 * (ε / 4) * N)
    : { E : Ω -> HProp & (is_measurable E * (1 - δ ≤ P E)
          * forall ω, E ω -> forall (m : nat) (σ : DecRule),
              IsGreedyQ (q_iterate inh (plugin n Y ω) reward γ m) σ ->
              ln (12 * ρ * (β * β) / ε) * / ln (/ γ) ≤ INR m ->
              (sup_dist (Lt σ) Vt ≤ 2 * ε)
              * (forall s a, Rabs (qvalue t reward γ hγ0 hγ1 σ s a - Q (s; a)) ≤ 2 * ε))%type }.
  Proof.
    destruct (greedy_iterate_budget hYm hYi hYe hρ δ ε hδ0 hδ1 hε s0 hN hNr hNε) as [E [[mE pE] hE]].
    refine (E; (mE, pE, _)). intros ω e m σ gσ hm.
    apply (hE ω e m σ gσ).
    assert (h1γ : 0 < 1 - γ) by linarith.
    pose proof (Rinv_pos _ h1γ) as hb.
    assert (hc : 0 < 12 * ρ * (β * β)).
    { apply Rmult_lt_0_compat; [| exact (Rmult_lt_0_compat _ _ hb hb)].
      apply Rmult_lt_0_compat; [change (0 < 12); linarith | exact hρ0]. }
    assert (hq : 0 < ε * / (12 * ρ * (β * β))) by exact (Rmult_lt_0_compat _ _ hε (Rinv_pos _ hc)).
    assert (ei : / (ε * / (12 * ρ * (β * β))) = 12 * ρ * (β * β) / ε).
    { cfield_paths. repeat split; apply Rlt_neq;
        first [assumption | linarith]. }
    rewrite <- ei in hm.
    pose proof (pow_le_of_count γ _ hγ hγ1 hq m hm) as hp.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hc) hp) as h.
    assert (e12 : 12 * ρ * (β * β) * (ε * / (12 * ρ * (β * β))) = ε).
    { cfield_paths. repeat split; apply Rlt_neq;
        first [assumption | linarith]. }
    rewrite e12 in h.
    rewrite (ltac:(cring_paths) : 12 * (pow γ m * ρ * (β * β)) = 12 * ρ * (β * β) * pow γ m).
    exact h.
  Qed.

End RuleSampleBudget.
