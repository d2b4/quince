(** Lemmas 11 and 14 of Azar, Munos and Kappen for the plug-in model.
    In the setting of [MDP/SampleComplexity], with [u] the plug-in
    model of the draws at [ω]: off the union of
    [MDP/OptimalSampleComplexity]'s events and [MDP/RuleDevUnion]'s,
    [MDP/RuleLossBound]'s lemma 14 holds for every rule at once, in
    particular for the rule greedy for the [k]th plug-in Q-value
    iterate, where corollary 1 gives [g = 2γᵏB/(1 - γ)]; the union has
    probability at most the sum of the two bounds. Example: a bad rule
    makes the union bad.
    Original, following Azar, Munos and Kappen, "Minimax PAC bounds on
    the sample complexity of reinforcement learning with a generative
    model", Machine Learning 91(3), 2013, read in the authors'
    manuscript hal-00831875v1: lemma 14 (pp. 17–18, rendered), lemmas
    10, 11 and 13 combined, with MDP/RuleLossBound's differences: in
    values, the kernel deviations over the rules of MDP/RuleDevUnion in
    place of lemma 13's, and the constants not yet set by theorem 2's
    parameters, which are MDP/RuleBudgetParams'. Split from
    MDP/RuleLossBound on 2026-10-29
    (fix of S15-12), statements unchanged.

    Contents:
    1. The union of the two families
    2. Off the union, for the plug-in model
    3. Examples

    Layer: MDP.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations Subsets.
From Quince.Reals Require Import Axioms Derived Inequalities Abs Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp.
From Quince.Combinatorics Require Import FiniteTypes FiniteSum.
From Quince.Topology Require Import SupMetric.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence.
From Quince.MDP Require Import Pmf PmfExpectation Mdp BellmanResidual
  BellmanOptimal SampleComplexity SampleComplexityBernsteinUnion
  OptimalSimulation OptimalTarget OptimalSampleComplexity RuleDevUnion
  SampleBudgetQIterates GreedyQLoss RuleLossBound.
Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section PluginRuleLoss.

  Context {Ω : Type} `{IsSigmaAlgebra Ω}
    (P : (Ω -> HProp) -> R).

  Context {X : Type} `{Finite X} {A : X -> Type} `{forall s, Finite (A s)}
    (inh : forall s, merely (A s)) (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1).

  Context (n : nat) (Y : forall s, A s -> nat -> Ω -> X).

  Context (ρ : R) (hρ0 : 0 < ρ).

  Local Notation Vt := (opt_value inh t reward γ hγ0 hγ1).
  Local Notation Lt σ := (ltv t reward σ γ hγ0 hγ1).
  Local Notation u ω := (plugin n Y ω).
  Local Notation N := (INR (S n)).
  Local Notation B := (ρ * / (1 - γ)).
  Local Notation vdb := (var_dev_bound γ n ρ).

  #[local] Instance finite_pairs' : Finite {x : X & A x} := finite_sigma A.
  #[local] Instance finite_rules' `{ua : Univalence} : Finite (DecRule (A := A)) := finite_forall A.

  (** * 1. The union of the two families *)

  (** The union of (b2b)'s events and (b4b)'s. *)
  Definition rule_loss_event `{lem : ExcludedMiddle} `{ua : Univalence} (η L τ1 τ k : R) : Ω -> HProp
    := opt_union_event inh t reward γ hγ0 hγ1 n Y ρ η L τ1 τ
       ⊔ rules_bad_event inh t reward γ hγ0 hγ1 n Y k.

  Theorem prob_rule_loss_event `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
    (hYm : forall s a (g : X -> R) k, IsMeasurableMap (fun ω => g (Y s a k ω)))
    (hYi : forall s a (g : X -> R), IndependentRVSeq P (fun k ω => g (Y s a k ω)))
    (hYe : forall s a (g : X -> R) k,
             expectation P (fun ω => g (Y s a k ω)) = pmf_expect (t s a) g)
    (hρ : forall s a y, Rabs (reward s a y) ≤ ρ)
    (η L τ1 τ k : R) (hη : 0 < η) (hL : 0 ≤ L) (hτ1 : 0 ≤ τ1)
    (hτ : 0 ≤ τ) (hk : 0 ≤ k)
    : P (rule_loss_event η L τ1 τ k)
      ≤ (fsum (fun _ : {x : X & A x} => 2 * exp (- L))
         + (fsum (fun _ : {x : X & A x} => 2 * exp (sq_exponent γ n ρ τ1))
            + fsum (fun _ : {x : X & A x} => 2 * exp (hoeffding_exponent γ n ρ τ))))
        + fsum (fun _ : DecRule * {x : X & A x} => 2 * exp (- (N * (k * k)) / 2)).
  Proof.
    refine (Rle_trans _ _ _
              (prob_join_le P _ _
                 (measurable_opt_union_event P inh t reward γ hγ0 hγ1 n Y ρ hYm hYe η L τ1 τ)
                 (measurable_rules_bad_event P inh t reward γ hγ0 hγ1 n Y hYm hYe k)) _).
    exact (Rplus_le_compat _ _ _ _
             (prob_opt_union_event P inh t reward γ hγ0 hγ1 n Y ρ hρ0 hYm hYi hYe hρ
                η L τ1 τ hη hL hτ1 hτ)
             (prob_rules_bad_event P inh t reward γ hγ0 hγ1 n Y hYm hYi hYe k hk)).
  Qed.

  (** * 2. Off the union, for the plug-in model *)

  Section OffUnion.

    Context (η L τ1 τ k : R) (hη : 0 ≤ η) (hL : 0 ≤ L) (hτ : 0 ≤ τ) (hk0 : 0 ≤ k) (ω : Ω).

    Local Notation e1 := (τ1 + 2 * B * τ + η).

    (** Lemma 11 for every rule at once. *)
    Theorem plugin_rule_main `{lem : ExcludedMiddle} `{ua : Univalence} (hρ : forall s a y, Rabs (reward s a y) ≤ ρ)
      (hω : ~ rule_loss_event η L τ1 τ k ω) (σ : DecRule) (g : R)
      (hg : sup_dist (ltv (u ω) reward σ γ hγ0 hγ1) (opt_value inh (u ω) reward γ hγ0 hγ1) ≤ g)
      (s : X)
      : Rabs (disc_expect (u ω) γ hγ0 hγ1 σ s
                (fun x => pair_dev t (u ω) reward γ Vt x (σ x)))
        ≤ vdb L e1 (g + τ * / (1 - γ)).
    Proof.
      assert (hω1 : ~ opt_union_event inh t reward γ hγ0 hγ1 n Y ρ η L τ1 τ ω)
        by exact (fun e => hω (tr (inl e))).
      exact (rule_main_bound inh t (u ω) reward γ hγ0 hγ1 n ρ hρ0 hρ σ
               (fun x a => opt_var inh t reward γ hγ0 hγ1 x a + η)
               (opt_union_var_nonneg inh t reward γ hγ0 hγ1 ρ hρ0 η hη) L _ τ g hL
               (opt_union_dev inh t reward γ hγ0 hγ1 n Y ρ η L τ1 τ ω hω1)
               (opt_union_var inh t reward γ hγ0 hγ1 n Y ρ hρ0 η L τ1 τ hη ω hρ hω1)
               (opt_union_close inh t reward γ hγ0 hγ1 n Y ρ η L τ1 τ ω hω1) hg s).
    Qed.

    (** Lemma 14 for every rule at once. *)
    Theorem plugin_rule_loss `{lem : ExcludedMiddle} `{ua : Univalence} (hρ : forall s a y, Rabs (reward s a y) ≤ ρ)
      (hk : γ * k * / (1 - γ) < 1) (hω : ~ rule_loss_event η L τ1 τ k ω) (σ : DecRule) (g : R)
      (hg : sup_dist (ltv (u ω) reward σ γ hγ0 hγ1) (opt_value inh (u ω) reward γ hγ0 hγ1) ≤ g)
      : sup_dist (Lt σ) Vt
        ≤ (vdb L e1 (g + τ * / (1 - γ)) + g + vdb L e1 (τ * / (1 - γ)))
          * / (1 - γ * k * / (1 - γ)).
    Proof.
      assert (hω1 : ~ opt_union_event inh t reward γ hγ0 hγ1 n Y ρ η L τ1 τ ω)
        by exact (fun e => hω (tr (inl e))).
      assert (hω2 : ~ rules_bad_event inh t reward γ hγ0 hγ1 n Y k ω)
        by exact (fun e => hω (tr (inr e))).
      pose proof (INR_S_pos n) as hN.
      assert (q : 0 < / (1 - γ)) by (apply Rinv_pos; linarith).
      assert (hτ' : 0 ≤ τ * / (1 - γ)) by exact (Rmult_le_pos _ _ hτ (Rlt_le_incl _ _ q)).
      assert (hg0 : 0 ≤ g) by (pose proof (sup_dist_nonneg (ltv (u ω) reward σ γ hγ0 hγ1)
                                             (opt_value inh (u ω) reward γ hγ0 hγ1)); linarith).
      assert (hge : 0 ≤ g + τ * / (1 - γ)) by linarith.
      exact (rule_loss_bound inh t (u ω) reward γ hγ0 hγ1 σ _ g _ k
               (var_dev_bound_nonneg γ hγ0 hγ1 n ρ hρ0 L e1 _ hL hge)
               (var_dev_bound_nonneg γ hγ0 hγ1 n ρ hρ0 L e1 _ hL hτ') hk0 hk
               (rules_ltv_sim inh t reward γ hγ0 hγ1 n Y k hk0 ω hω2 σ)
               (plugin_rule_main hρ hω σ g hg) hg
               (plugin_opt_value_bernstein inh t reward γ hγ0 hγ1 n Y ρ hρ0 hρ η L τ1 τ hη hL
                  ω hω1)).
    Qed.

    (** For the rule greedy for the [k]th plug-in Q-value iterate. *)
    Corollary q_iterate_rule_loss `{lem : ExcludedMiddle} `{ua : Univalence} (hρ : forall s a y, Rabs (reward s a y) ≤ ρ)
      (hk : γ * k * / (1 - γ) < 1) (hω : ~ rule_loss_event η L τ1 τ k ω) (m : nat) (σ : DecRule)
      (gσ : IsGreedyQ (q_iterate inh (u ω) reward γ m) σ)
      : sup_dist (Lt σ) Vt
        ≤ (vdb L e1 (2 * (pow γ m * B) * / (1 - γ) + τ * / (1 - γ))
           + 2 * (pow γ m * B) * / (1 - γ) + vdb L e1 (τ * / (1 - γ)))
          * / (1 - γ * k * / (1 - γ)).
    Proof.
      exact (plugin_rule_loss hρ hk hω σ _
               (q_iterate_greedy_value inh (u ω) reward γ hγ0 hγ1 ρ (Rlt_le_incl _ _ hρ0) hρ
                  m σ gσ)).
    Qed.

  End OffUnion.

  (** * 3. Examples *)

  (** A bad rule makes the union bad. *)
  Example rule_loss_event_rules `{lem : ExcludedMiddle} `{ua : Univalence} (η L τ1 τ k : R) (ω : Ω)
    (e : rules_bad_event inh t reward γ hγ0 hγ1 n Y k ω)
    : rule_loss_event η L τ1 τ k ω.
  Proof. exact (tr (inr e)). Qed.

End PluginRuleLoss.
