(** Lemmas 11 and 14 of Azar, Munos and Kappen, in values. For two
    models [t] and [u] with rewards bounded by [ρ], write [B = ρ/(1 - γ)],
    [N = n + 1] and [pair_dev] as in [MDP/OptimalSimulation]. Lemma 11:
    for any rule [σ], if the pair deviations at [V*_t] meet
    [MDP/OptimalVarianceBound]'s conditions with [e₁] and are at most
    [τ], and [‖V^σ_u - V*_u‖ ≤ g], then the discounted sum under [u]
    along [σ] of those deviations, the main term of
    [MDP/RuleSimulation]'s lemma 10, is at most [var_dev_bound L e₁ e₂]
    with [e₂ = g + τ/(1 - γ)], where
    [var_dev_bound L e₁ e₂ = √(2L/N) (√((1 + γ)/(1 - γ)) B
       + (√e₁ + γ e₂)/(1 - γ)) + 4BL/(3N(1 - γ))].
    Lemma 14: if moreover lemma 10 holds with kernel deviations at most
    [k‖V^σ_t - V*_t‖] and [‖V*_u - V*_t‖ ≤ e], then
    [d = ‖V^σ_t - V*_t‖] satisfies [d ≤ c + g + e + γkd/(1 - γ)], so
    [d ≤ (c + g + e)/(1 - γk/(1 - γ))] once [γk < 1 - γ]. With [u] the
    plug-in model, off the union of [MDP/OptimalSampleComplexity]'s
    events and [MDP/RuleDevUnion]'s, this holds for every rule at once,
    in particular for the rule greedy for the [k]th plug-in Q-value
    iterate, where corollary 1 gives [g = 2γᵏB/(1 - γ)]; the union has
    probability at most the sum of the two bounds. Examples:
    [var_dev_bound 0 e₁ e₂ = 0], and a bad rule makes the union bad.

    Original, following Azar, Munos and Kappen, "Minimax PAC bounds on
    the sample complexity of reinforcement learning with a generative
    model", Machine Learning 91(3), 2013, read in the authors'
    manuscript hal-00831875v1: lemma 11 (p. 16, rendered), there
    [γ(I - γP̂^{π_k})^{-1}(P - P̂)V*] bounded through lemma 5, the
    variance of [Q̂^{π_k}] within [γ‖Q̂^{π_k} - Q̂*‖] of that of [Q̂*],
    corollary 1 and lemma 7; and lemma 14 (p. 17, rendered), lemmas 10,
    11 and 13 combined and solved for [‖Q* - Q^{π_k}‖]. Differences: in
    values, not Q-values; the variance is moved from [V*_t] to [V^σ_u]
    in one step, by [e₂], as in [MDP/OptimalVarianceBound], where the
    paper passes through [Q̂*]; the kernel deviations are
    [MDP/RuleDevUnion]'s, over the rules, not lemma 13's; and the
    constants are left as the bound gives them, not yet set by
    theorem 2's choice of parameters.

    Contents:
    1. Lemma 11 for any rule
    2. Lemma 14 for any rule
    3. Off the union, for the plug-in model
    4. Examples

    Layer: MDP.
    Dependencies: RuleDevUnion, RuleSimulation, OptimalSampleComplexity,
    OptimalTarget, OptimalVarianceBound, OptimalSimulation, GreedyQLoss,
    SampleBudgetQIterates, SampleComplexityBernsteinUnion,
    SampleComplexityBernstein, SampleComplexity, BellmanOptimal,
    BellmanResidual, Mdp, Pmf, PmfExpectation, PmfVariance; Probability
    ProbabilityMeasure, Independence, LebesgueExpectation; Measure
    SigmaAlgebra, MeasurableMap, Borel, MeasurableReal; Topology
    SupMetric; Analysis Exp, Sqrt; Combinatorics FiniteTypes,
    FiniteSigma, FiniteClosure, FiniteSum; Numbers Linarith; Reals
    Axioms, Derived, Ring, Order, Inequalities, Abs, AbsTriangle, Dist,
    Pow; Hierarchy Operations, Notations, Orders, HPropLattice, Subsets;
    HoTT Basics, Types, Truncations, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice Subsets.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle Dist Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Sqrt.
From Quince.Combinatorics Require Import FiniteTypes FiniteSigma FiniteClosure FiniteSum.
From Quince.Topology Require Import SupMetric.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence.
From Quince.MDP Require Import Pmf PmfExpectation PmfVariance Mdp BellmanResidual BellmanOptimal
  SampleComplexity SampleComplexityBernstein SampleComplexityBernsteinUnion OptimalSimulation OptimalVarianceBound
  OptimalTarget OptimalSampleComplexity RuleSimulation RuleDevUnion SampleBudgetQIterates
  GreedyQLoss.
Local Open Scope hierarchy_scope.

Section RuleLoss.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type} `{forall s, Finite (A s)}
    (inh : forall s, merely (A s)) (t u : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (n : nat) (ρ : R) (hρ0 : 0 < ρ) (hρ : forall s a y, Rabs (reward s a y) ≤ ρ).

  Local Notation Vt := (opt_value inh t reward γ hγ0 hγ1).
  Local Notation Vu := (opt_value inh u reward γ hγ0 hγ1).
  Local Notation Lt σ := (ltv t reward σ γ hγ0 hγ1).
  Local Notation Lu σ := (ltv u reward σ γ hγ0 hγ1).
  Local Notation Du σ := (disc_expect u γ hγ0 hγ1 σ).
  Local Notation pd := (pair_dev t u reward γ).
  Local Notation N := (INR (S n)).
  Local Notation B := (ρ * / (1 - γ)).
  Local Notation rad := (bernstein_radius γ n ρ).

  (** The bound of [MDP/OptimalVarianceBound], with the variance off by
      [e₁] and the target off by [e₂]. *)
  Definition var_dev_bound (L e1 e2 : R) : R
    := sqrt (2 * L / N) * (sqrt ((1 + γ) * / (1 - γ)) * B + (sqrt e1 + γ * e2) * / (1 - γ))
       + 4 * B * L / (3 * N) * / (1 - γ).

  (** * 1. Lemma 11 for any rule *)

  Theorem rule_main_bound (σ : DecRule) (w : forall x, A x -> R) (hw : forall x a, 0 ≤ w x a)
    (L e1 τ g : R) (hL : 0 ≤ L)
    (hdev : forall x a, Rabs (pd Vt x a) ≤ rad (w x a) L)
    (he1 : forall x a, Rabs (w x a - pmf_variance (u x a) (fun y => reward x a y + γ * Vt y))
                       ≤ e1)
    (hτ : forall x a, Rabs (pd Vt x a) ≤ τ)
    (hg : sup_dist (Lu σ) Vu ≤ g) (s : X)
    : Rabs (Du σ s (fun x => pd Vt x (σ x))) ≤ var_dev_bound L e1 (g + τ * / (1 - γ)).
  Proof.
    assert (he2 : forall y, Rabs (Lu σ y - Vt y) ≤ g + τ * / (1 - γ)).
    { intro y. pose proof (coord_le_sup_dist (Lu σ) Vu y) as h1. unfold Rdist in h1.
      pose proof (opt_value_close inh t u reward γ hγ0 hγ1 τ hτ y) as h2.
      rewrite (ltac:(ring_paths) : Lu σ y - Vt y = (Lu σ y - Vu y) + (Vu y - Vt y)).
      refine (Rle_trans _ _ _ (Rabs_triang _ _) _). linarith. }
    pose proof (rule_dev_variance_bound t u reward γ hγ0 hγ1 n ρ hρ0 hρ σ Vt
                  (fun x => w x (σ x)) (fun x => hw x _) L e1 _ hL
                  (fun x => hdev x _) (fun x => he1 x _) he2 s) as hb.
    assert (hup : Du σ s (fun x => pd Vt x (σ x)) ≤ Du σ s (fun x => Rabs (pd Vt x (σ x))))
      by (apply disc_expect_le; intro x; exact (Rle_abs _)).
    assert (hlo : Du σ s (fun x => (-1) * Rabs (pd Vt x (σ x)))
                  ≤ Du σ s (fun x => pd Vt x (σ x))).
    { apply disc_expect_le. intro x. pose proof (Rabs_opp_le (pd Vt x (σ x))). linarith. }
    rewrite disc_expect_scal in hlo.
    unfold var_dev_bound. apply Rabs_le; linarith.
  Qed.

  (** * 2. Lemma 14 for any rule *)

  (** [d ≤ a + κd] with [κ < 1] gives [d ≤ a/(1 - κ)]. *)
  Lemma le_solve_linear (d a κ : R) (hκ : κ < 1) (h : d ≤ a + κ * d) : d ≤ a * / (1 - κ).
  Proof.
    clear hρ hρ0.
    assert (q : 0 < 1 - κ) by linarith.
    assert (h1 : (1 - κ) * d ≤ a).
    { rewrite (ltac:(ring_paths) : (1 - κ) * d = d - κ * d). linarith. }
    pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ q)) h1) as h2.
    assert (e : (1 - κ) * d * / (1 - κ) = d).
    { field_paths. apply Rlt_Req_neq'. exact q. }
    rewrite e in h2. exact h2.
  Qed.

  Lemma var_dev_bound_nonneg (L e1 e2 : R) (hL : 0 ≤ L) (he2 : 0 ≤ e2)
    : 0 ≤ var_dev_bound L e1 e2.
  Proof.
    pose proof (INR_S_pos n) as hN.
    assert (q : 0 < / (1 - γ)) by (apply Rinv_pos; linarith).
    assert (hB : 0 ≤ B) by exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ hρ0) (Rlt_le_incl _ _ q)).
    unfold var_dev_bound. apply Rplus_le_0_compat.
    - apply Rmult_le_pos; [exact (sqrt_pos _) |]. apply Rplus_le_0_compat.
      + exact (Rmult_le_pos _ _ (sqrt_pos _) hB).
      + apply Rmult_le_pos; [| exact (Rlt_le_incl _ _ q)].
        pose proof (sqrt_pos e1). pose proof (Rmult_le_pos _ _ hγ0 he2). linarith.
    - apply Rmult_le_pos; [| exact (Rlt_le_incl _ _ q)].
      apply Rmult_le_pos; [exact (Rmult_le_pos _ _ (Rmult_le_pos _ _ (ltac:(linarith) : (0 : R) ≤ 4) hB) hL) |].
      apply Rlt_le_incl. apply Rinv_pos. exact (Rmult_lt_0_compat _ _ (ltac:(linarith) : (0 : R) < 3) hN).
  Qed.

  Theorem rule_loss_bound (σ : DecRule) (c g e k : R) (hc0 : 0 ≤ c) (he0 : 0 ≤ e) (hk0 : 0 ≤ k)
    (hk : γ * k * / (1 - γ) < 1)
    (hsim : forall s, Rabs (Lu σ s - Lt σ s - Du σ s (fun x => pd Vt x (σ x)))
                      ≤ γ * (k * sup_dist (Lt σ) Vt * / (1 - γ)))
    (hmain : forall s, Rabs (Du σ s (fun x => pd Vt x (σ x))) ≤ c)
    (hg : sup_dist (Lu σ) Vu ≤ g) (he : forall s, Rabs (Vu s - Vt s) ≤ e)
    : sup_dist (Lt σ) Vt ≤ (c + g + e) * / (1 - γ * k * / (1 - γ)).
  Proof.
    clear hρ hρ0.
    apply le_solve_linear; [exact hk |].
    set (d := sup_dist (Lt σ) Vt) in *.
    assert (hd0 : 0 ≤ d) by exact (sup_dist_nonneg _ _).
    assert (q : 0 < 1 - γ) by linarith.
    assert (eκ : γ * (k * d * / (1 - γ)) = γ * k * / (1 - γ) * d) by ring_paths.
    rewrite eκ in hsim.
    assert (hκ0 : 0 ≤ γ * k * / (1 - γ)).
    { apply Rmult_le_pos; [exact (Rmult_le_pos _ _ hγ0 hk0) |].
      exact (Rlt_le_incl _ _ (Rinv_pos _ q)). }
    pose proof (Rmult_le_pos _ _ hκ0 hd0) as hκd.
    unfold d. apply sup_dist_le.
    - pose proof (sup_dist_nonneg (Lu σ) Vu). fold d. linarith.
    - intros s. unfold Rdist. fold d.
      set (M := Du σ s (fun x => pd Vt x (σ x))).
      pose proof (hsim s) as h1. pose proof (hmain s) as h2. pose proof (he s) as h3.
      pose proof (coord_le_sup_dist (Lu σ) Vu s) as h4. unfold Rdist in h4.
      change (Du σ s (fun x => pd Vt x (σ x))) with M in h1, h2.
      rewrite (ltac:(ring_paths)
                : Lt σ s - Vt s
                  = (- (Lu σ s - Lt σ s - M) + - M) + ((Lu σ s - Vu s) + (Vu s - Vt s))).
      refine (Rle_trans _ _ _ (Rabs_triang _ _) _).
      pose proof (Rabs_triang (- (Lu σ s - Lt σ s - M)) (- M)) as t1.
      pose proof (Rabs_triang (Lu σ s - Vu s) (Vu s - Vt s)) as t2.
      rewrite !Rabs_Ropp in t1. linarith.
  Qed.

End RuleLoss.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section PluginRuleLoss.

  Context `{Univalence} `{ExcludedMiddle} {Ω : Type} `{IsSigmaAlgebra Ω}
    (P : (Ω -> HProp) -> R) `{!IsProbabilityMeasure P}.

  Context {X : Type} `{Finite X} {A : X -> Type} `{forall s, Finite (A s)}
    (inh : forall s, merely (A s)) (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1).

  Context (n : nat) (Y : forall s, A s -> nat -> Ω -> X)
    (hYm : forall s a (g : X -> R) k, IsMeasurableMap (fun ω => g (Y s a k ω)))
    (hYi : forall s a (g : X -> R), IndependentRVSeq P (fun k ω => g (Y s a k ω)))
    (hYe : forall s a (g : X -> R) k,
           expectation P (fun ω => g (Y s a k ω)) = pmf_expect (t s a) g).

  Context (ρ : R) (hρ0 : 0 < ρ) (hρ : forall s a y, Rabs (reward s a y) ≤ ρ).

  Local Notation Vt := (opt_value inh t reward γ hγ0 hγ1).
  Local Notation Lt σ := (ltv t reward σ γ hγ0 hγ1).
  Local Notation u ω := (plugin n Y ω).
  Local Notation N := (INR (S n)).
  Local Notation B := (ρ * / (1 - γ)).
  Local Notation vdb := (var_dev_bound γ n ρ).

  #[local] Instance finite_pairs' : Finite {x : X & A x} := finite_sigma A.
  #[local] Instance finite_rules' : Finite (DecRule (A := A)) := finite_forall A.

  (** The union of (b2b)'s events and (b4b)'s. *)
  Definition rule_loss_event (η L τ1 τ k : R) : Ω -> HProp
    := opt_union_event inh t reward γ hγ0 hγ1 n Y ρ η L τ1 τ
       ⊔ rules_bad_event inh t reward γ hγ0 hγ1 n Y k.

  Theorem prob_rule_loss_event (η L τ1 τ k : R) (hη : 0 < η) (hL : 0 ≤ L) (hτ1 : 0 ≤ τ1)
    (hτ : 0 ≤ τ) (hk : 0 ≤ k)
    : P (rule_loss_event η L τ1 τ k)
      ≤ (fsum (fun _ : {x : X & A x} => 2 * exp (- L))
         + (fsum (fun _ : {x : X & A x} => 2 * exp (sq_exponent γ n ρ τ1))
            + fsum (fun _ : {x : X & A x} => 2 * exp (hoeffding_exponent γ n ρ τ))))
        + fsum (fun _ : DecRule * {x : X & A x} => 2 * exp (- (N * (k * k)) / 2)).
  Proof.
    refine (Rle_trans _ _ _
              (prob_join_le P _ _
                 (measurable_opt_union_event P inh t reward γ hγ0 hγ1 n Y hYm hYe ρ η L τ1 τ)
                 (measurable_rules_bad_event P inh t reward γ hγ0 hγ1 n Y hYm hYe k)) _).
    exact (Rplus_le_compat _ _ _ _
             (prob_opt_union_event P inh t reward γ hγ0 hγ1 n Y hYm hYi hYe ρ hρ0 hρ
                η L τ1 τ hη hL hτ1 hτ)
             (prob_rules_bad_event P inh t reward γ hγ0 hγ1 n Y hYm hYi hYe k hk)).
  Qed.

  (** * 3. Off the union, for the plug-in model *)

  Section OffUnion.

    Context (η L τ1 τ k : R) (hη : 0 ≤ η) (hL : 0 ≤ L) (hτ : 0 ≤ τ) (hk0 : 0 ≤ k)
      (hk : γ * k * / (1 - γ) < 1) (ω : Ω) (hω : ~ rule_loss_event η L τ1 τ k ω).

    Local Notation e1 := (τ1 + 2 * B * τ + η).

    Let hω1 : ~ opt_union_event inh t reward γ hγ0 hγ1 n Y ρ η L τ1 τ ω
      := fun e => hω (tr (inl e)).
    Let hω2 : ~ rules_bad_event inh t reward γ hγ0 hγ1 n Y k ω
      := fun e => hω (tr (inr e)).

    (** Lemma 11 for every rule at once. *)
    Theorem plugin_rule_main (σ : DecRule) (g : R)
      (hg : sup_dist (ltv (u ω) reward σ γ hγ0 hγ1) (opt_value inh (u ω) reward γ hγ0 hγ1) ≤ g)
      (s : X)
      : Rabs (disc_expect (u ω) γ hγ0 hγ1 σ s
                (fun x => pair_dev t (u ω) reward γ Vt x (σ x)))
        ≤ vdb L e1 (g + τ * / (1 - γ)).
    Proof.
      exact (rule_main_bound inh t (u ω) reward γ hγ0 hγ1 n ρ hρ0 hρ σ
               (fun x a => opt_var inh t reward γ hγ0 hγ1 x a + η)
               (opt_union_var_nonneg inh t reward γ hγ0 hγ1 ρ hρ0 η hη) L _ τ g hL
               (opt_union_dev inh t reward γ hγ0 hγ1 n Y ρ η L τ1 τ ω hω1)
               (opt_union_var inh t reward γ hγ0 hγ1 n Y ρ hρ0 hρ η L τ1 τ hη ω hω1)
               (opt_union_close inh t reward γ hγ0 hγ1 n Y ρ η L τ1 τ ω hω1) hg s).
    Qed.

    (** Lemma 14 for every rule at once. *)
    Theorem plugin_rule_loss (σ : DecRule) (g : R)
      (hg : sup_dist (ltv (u ω) reward σ γ hγ0 hγ1) (opt_value inh (u ω) reward γ hγ0 hγ1) ≤ g)
      : sup_dist (Lt σ) Vt
        ≤ (vdb L e1 (g + τ * / (1 - γ)) + g + vdb L e1 (τ * / (1 - γ)))
          * / (1 - γ * k * / (1 - γ)).
    Proof.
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
               (plugin_rule_main σ g hg) hg
               (plugin_opt_value_bernstein inh t reward γ hγ0 hγ1 n Y ρ hρ0 hρ η L τ1 τ hη hL
                  ω hω1)).
    Qed.

    (** For the rule greedy for the [k]th plug-in Q-value iterate. *)
    Corollary q_iterate_rule_loss (m : nat) (σ : DecRule)
      (gσ : IsGreedyQ (q_iterate inh (u ω) reward γ m) σ)
      : sup_dist (Lt σ) Vt
        ≤ (vdb L e1 (2 * (pow γ m * B) * / (1 - γ) + τ * / (1 - γ))
           + 2 * (pow γ m * B) * / (1 - γ) + vdb L e1 (τ * / (1 - γ)))
          * / (1 - γ * k * / (1 - γ)).
    Proof.
      exact (plugin_rule_loss σ _
               (q_iterate_greedy_value inh (u ω) reward γ hγ0 hγ1 ρ (Rlt_le_incl _ _ hρ0) hρ
                  m σ gσ)).
    Qed.

  End OffUnion.

  (** * 4. Examples *)

  (** A bad rule makes the union bad. *)
  Example rule_loss_event_rules (η L τ1 τ k : R) (ω : Ω)
    (e : rules_bad_event inh t reward γ hγ0 hγ1 n Y k ω)
    : rule_loss_event η L τ1 τ k ω.
  Proof. exact (tr (inr e)). Qed.

End PluginRuleLoss.

(** With no slack in the level the bound vanishes. *)
Example var_dev_bound_zero (γ : R) (n : nat) (ρ e1 e2 : R) : var_dev_bound γ n ρ 0 e1 e2 = 0.
Proof.
  unfold var_dev_bound.
  rewrite (ltac:(ring_paths) : 2 * 0 / INR (S n) = 0), sqrt_0.
  ring_paths.
Qed.
