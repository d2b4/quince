(** Lemma 13 of Azar, Munos and Kappen by a union over the rules. In
    the setting of [MDP/SampleComplexity], with [N = n + 1] draws at
    every pair, the rule greedy for the plug-in iterates depends on the
    draws, so the kernel deviation of [V^σ_t - V*_t] in
    [MDP/RuleSimulation]'s lemma 10 is not a plug-in mean of a fixed
    function. The rules are finitely many, though: for each rule [σ]
    and pair [(x, a)], Hoeffding's inequality for [V^σ_t - V*_t], which
    lies in [[-D, D]] for [D = ‖V^σ_t - V*_t‖], puts its plug-in mean
    within [τD] of its true mean except with probability
    [2 exp(-Nτ²/2)]. Off the union of these events over all rules and
    pairs, of probability at most their number times that, the kernel
    deviation of every rule is at most [τ ‖V^σ_t - V*_t‖], so lemma 10
    bounds the plug-in value of every rule, the random ones among
    them, by [γτ‖V^σ_t - V*_t‖/(1 - γ)] about the discounted pair
    deviations at [V*_t]. At [τ = √(2L/N)] each event has probability
    at most [2e^{-L}]. Example: an optimal rule has scale [1].

    Original, following Azar, Munos and Kappen, "Minimax PAC bounds on
    the sample complexity of reinforcement learning with a generative
    model", Machine Learning 91(3), 2013, read in the authors'
    manuscript hal-00831875v1: lemma 13 (p. 16, rendered), there
    [γ‖(P - P̂)(V* - V^{π_k})‖ ≤ √(2γ²|X| log(2N/δ)/n) ‖Q* - Q^{π_k}‖]
    through Weissman et al.'s [L¹] bound for the empirical distribution
    (lemma 12). Differences: a union bound over the rules and Hoeffding
    for each fixed [V^σ_t - V*_t] in place of lemma 12, so the logarithm
    counts rules and pairs, [|A|^{|X|}] times the pairs, where the
    paper's has [2^{|X|}] subsets; the factor is [‖V^σ_t - V*_t‖], in
    values.

    Contents:
    1. The scale of a rule
    2. The events and their union
    3. Lemma 13 off the union
    4. Examples

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Subsets CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Ring Derived Order Inequalities Abs AbsTriangle Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Sqrt.
From Quince.Combinatorics Require Import FiniteTypes FiniteSum FiniteSumRing.
From Quince.Topology Require Import SupMetric.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence
  SubGaussian FiniteUnion.
From Quince.MDP Require Import Pmf PmfExpectation Mdp BellmanResidual BellmanOptimal
  QValues SampleComplexity PluginMean OptimalSimulation RuleSimulation.
Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
Section RuleDevUnion.

  Context {Ω : Type} `{IsSigmaAlgebra Ω} (P : (Ω -> HProp) -> R).

  Context {X : Type} `{Finite X} {A : X -> Type} `{forall s, Finite (A s)}
    (inh : forall s, merely (A s)) (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1).

  Context (n : nat) (Y : forall s, A s -> nat -> Ω -> X).

  Local Notation Vt := (opt_value inh t reward γ hγ0 hγ1).
  Local Notation Lt σ := (ltv t reward σ γ hγ0 hγ1).
  Local Notation D σ := (sup_dist (Lt σ) Vt).
  Local Notation N := (INR (S n)).
  Local Notation pmd := (pair_mean_dev t n Y).

  #[local] Instance finite_pairs : Finite {x : X & A x} := finite_sigma A.
  #[local] Instance finite_rules `{ua : Univalence} : Finite (DecRule (A := A)) := finite_forall A.

  (** * 1. The scale of a rule *)

  (** [‖V^σ_t - V*_t‖], or [1] where that is [0], so that Hoeffding's
      range is never empty. *)
  Definition rule_scale `{lem : ExcludedMiddle} `{ua : Univalence} (σ : DecRule) : R
    := match R_decidable_paths (D σ) 0 with inl _ => 1 | inr _ => D σ end.

  Lemma rule_scale_pos `{lem : ExcludedMiddle} `{ua : Univalence} (σ : DecRule) : 0 < rule_scale σ.
  Proof.
    unfold rule_scale. destruct (R_decidable_paths (D σ) 0) as [e | ne].
    - exact Rlt_0_1.
    - destruct (Rle_lt_dec (D σ) 0) as [l | l]; [| exact l].
      exact (Empty_rec (ne (Rle_antisym _ _ l (sup_dist_nonneg _ _)))).
  Qed.

  Lemma rule_gap_bound `{lem : ExcludedMiddle} `{ua : Univalence} (σ : DecRule) (y : X)
    : (- rule_scale σ ≤ Lt σ y - Vt y) * (Lt σ y - Vt y ≤ rule_scale σ).
  Proof.
    assert (hD : D σ ≤ rule_scale σ).
    { unfold rule_scale. destruct (R_decidable_paths (D σ) 0) as [e | ne].
      - rewrite e. exact (Rlt_le_incl _ _ Rlt_0_1).
      - exact (Rle_refl _). }
    pose proof (coord_le_sup_dist (Lt σ) Vt y) as h. unfold Rdist in h.
    pose proof (Rle_abs (Lt σ y - Vt y)). pose proof (Rabs_opp_le (Lt σ y - Vt y)).
    split; linarith.
  Qed.

  (** * 2. The events and their union *)

  (** The plug-in mean of [V^σ_t - V*_t] at [p] off by [τ] times the scale. *)
  Definition rule_dev_event `{lem : ExcludedMiddle} `{ua : Univalence}
      (τ : R) (σ : DecRule) (p : {x : X & A x}) : Ω -> HProp
    := abs_ge_event (pmd (fun y => Lt σ y - Vt y) p.1 p.2) (τ * rule_scale σ).

  Definition rules_bad_event `{lem : ExcludedMiddle} `{ua : Univalence} (τ : R) : Ω -> HProp
    := sup (fun i : DecRule * {x : X & A x} => rule_dev_event τ (fst i) (snd i)).

  Local Notation mrd hYm hYe τ i := (measurable_abs_ge_pair_mean_dev P t n Y hYm hYe
                               (fun y => Lt (fst i) y - Vt y) (snd i).1 (snd i).2
                               (τ * rule_scale (fst i))).

  Lemma measurable_rules_bad_event `{lem : ExcludedMiddle} `{ua : Univalence}
      (hYm : forall s a (g : X -> R) k, IsMeasurableMap (fun ω => g (Y s a k ω)))
      (hYe : forall s a (g : X -> R) k,
           expectation P (fun ω => g (Y s a k ω)) = pmf_expect (t s a) g)
      (τ : R) : is_measurable (rules_bad_event τ).
  Proof. exact (measurable_sup_finite _ (fun i => mrd hYm hYe τ i)). Qed.

  Theorem prob_rules_bad_event `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (hYm : forall s a (g : X -> R) k, IsMeasurableMap (fun ω => g (Y s a k ω)))
      (hYi : forall s a (g : X -> R), IndependentRVSeq P (fun k ω => g (Y s a k ω)))
      (hYe : forall s a (g : X -> R) k,
           expectation P (fun ω => g (Y s a k ω)) = pmf_expect (t s a) g)
      (τ : R) (hτ : 0 ≤ τ)
    : P (rules_bad_event τ)
      ≤ fsum (fun _ : DecRule * {x : X & A x} => 2 * exp (- (N * (τ * τ)) / 2)).
  Proof.
    refine (Rle_trans _ _ _ (prob_sup_finite_le P _ (fun i => mrd hYm hYe τ i)) _).
    apply fsum_le. intros [σ [x a]]. cbn [fst snd pr1 pr2].
    pose proof (rule_scale_pos σ) as hc.
    refine (Rle_trans _ _ _
              (prob_abs_ge_pair_mean_dev P t n Y hYm hYi hYe _ (- rule_scale σ) (rule_scale σ)
                 ltac:(linarith) (rule_gap_bound σ) x a (τ * rule_scale σ)
                 (Rmult_le_pos _ _ hτ (Rlt_le_incl _ _ hc))) _).
    assert (e : - (2 * (N * (τ * rule_scale σ * (τ * rule_scale σ))))
                  / ((rule_scale σ - - rule_scale σ) * (rule_scale σ - - rule_scale σ))
                = - (N * (τ * τ)) / 2).
    { cfield_paths. repeat split; apply Rlt_neq; first [assumption | linarith]. }
    rewrite e. exact (Rle_refl _).
  Qed.

  (** At [τ = √(2L/N)] each event has probability at most [2e^{-L}]. *)
  Corollary prob_rules_bad_event_level `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (hYm : forall s a (g : X -> R) k, IsMeasurableMap (fun ω => g (Y s a k ω)))
      (hYi : forall s a (g : X -> R), IndependentRVSeq P (fun k ω => g (Y s a k ω)))
      (hYe : forall s a (g : X -> R) k,
           expectation P (fun ω => g (Y s a k ω)) = pmf_expect (t s a) g)
      (L : R) (hL : 0 ≤ L)
    : P (rules_bad_event (sqrt (2 * L / N)))
      ≤ fsum (fun _ : DecRule * {x : X & A x} => 2 * exp (- L)).
  Proof.
    pose proof (INR_S_pos n) as hN.
    assert (h2L : 0 ≤ 2 * L / N).
    { apply Rmult_le_pos; [linarith | exact (Rlt_le_incl _ _ (Rinv_pos _ hN))]. }
    refine (Rle_trans _ _ _ (prob_rules_bad_event hYm hYi hYe _ (sqrt_pos _)) _).
    rewrite (sqrt_sqrt _ h2L).
    rewrite (ltac:(cfield_paths; repeat split; apply Rlt_neq; first [assumption | linarith]) : - (N * (2 * L / N)) / 2 = - L).
    exact (Rle_refl _).
  Qed.

  (** * 3. Lemma 13 off the union *)

  (** Every rule's kernel deviation is at most [τ ‖V^σ_t - V*_t‖]. *)
  Theorem rules_kernel_dev `{lem : ExcludedMiddle} `{ua : Univalence}
      (τ : R) (hτ : 0 ≤ τ) (ω : Ω) (hω : ~ rules_bad_event τ ω)
    (σ : DecRule) (x : X) (a : A x)
    : Rabs (kernel_dev t (plugin n Y ω) (fun y => Lt σ y - Vt y) x a) ≤ τ * D σ.
  Proof.
    change (kernel_dev t (plugin n Y ω) (fun y => Lt σ y - Vt y) x a)
      with (pmd (fun y => Lt σ y - Vt y) x a ω).
    destruct (Rle_lt_dec (τ * rule_scale σ) (Rabs (pmd (fun y => Lt σ y - Vt y) x a ω)))
      as [l | l].
    - exact (Empty_rec (hω (tr ((σ, (x; a)); l)))).
    - unfold rule_scale in l. destruct (R_decidable_paths (D σ) 0) as [e | ne].
      + assert (hW : forall y, Lt σ y - Vt y = 0).
        { intros y. pose proof (coord_le_sup_dist (Lt σ) Vt y) as h. unfold Rdist in h.
          apply Rabs_eq_0. apply Rle_antisym; [| exact (Rabs_pos _)].
          rewrite e in h. exact h. }
        unfold pair_mean_dev. rewrite !(pmf_expect_ext _ _ (fun _ => 0) hW), !pmf_expect_const.
        rewrite e, (ltac:(cring_paths) : (0 : R) - 0 = 0), Rabs_R0, (ltac:(cring_paths) : τ * 0 = 0).
        exact (Rle_refl _).
      + exact (Rlt_le_incl _ _ l).
  Qed.

  (** Lemma 10 with lemma 13, in values, for every rule at once. *)
  Theorem rules_ltv_sim `{lem : ExcludedMiddle} `{ua : Univalence}
      (τ : R) (hτ : 0 ≤ τ) (ω : Ω) (hω : ~ rules_bad_event τ ω)
    (σ : DecRule) (s : X)
    : Rabs (ltv (plugin n Y ω) reward σ γ hγ0 hγ1 s - Lt σ s
            - disc_expect (plugin n Y ω) γ hγ0 hγ1 σ s
                (fun x => pair_dev t (plugin n Y ω) reward γ Vt x (σ x)))
      ≤ γ * (τ * D σ * / (1 - γ)).
  Proof.
    exact (ltv_sim_bound inh t (plugin n Y ω) reward γ hγ0 hγ1 σ (τ * D σ)
             (rules_kernel_dev τ hτ ω hω σ) s).
  Qed.

  (** And in Q-values. *)
  Theorem rules_qvalue_sim `{lem : ExcludedMiddle} `{ua : Univalence}
      (τ : R) (hτ : 0 ≤ τ) (ω : Ω) (hω : ~ rules_bad_event τ ω)
    (σ : DecRule) (s : X) (a : A s)
    : Rabs (qvalue (plugin n Y ω) reward γ hγ0 hγ1 σ s a - qvalue t reward γ hγ0 hγ1 σ s a
            - qsim_main inh t (plugin n Y ω) reward γ hγ0 hγ1 σ s a)
      ≤ γ * (τ * D σ * / (1 - γ)).
  Proof.
    exact (qvalue_sim_bound inh t (plugin n Y ω) reward γ hγ0 hγ1 σ (τ * D σ)
             (rules_kernel_dev τ hτ ω hω σ) s a).
  Qed.

  (** * 4. Examples *)

  (** An optimal rule has scale [1]. *)
  Example rule_scale_optimal `{lem : ExcludedMiddle} `{ua : Univalence}
      (σ : DecRule) (e : D σ = 0) : rule_scale σ = 1.
  Proof.
    unfold rule_scale. destruct (R_decidable_paths (D σ) 0) as [_ | ne];
      [reflexivity | exact (Empty_rec (ne e))].
  Qed.

  Example rules_bad_event_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (τ : R) (ω : Ω) (σ : DecRule) (x : X) (a : A x)
    (h : τ * rule_scale σ ≤ Rabs (pmd (fun y => Lt σ y - Vt y) x a ω))
    : rules_bad_event τ ω.
  Proof. exact (tr ((σ, (x; a)); h)). Qed.

End RuleDevUnion.
