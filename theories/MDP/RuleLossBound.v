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
    [d ≤ (c + g + e)/(1 - γk/(1 - γ))] once [γk < 1 - γ].
    [MDP/PluginRuleLoss], split from this file on 2026-10-29 (fix of
    S15-12), takes [u] to be the plug-in model. Example:
    [var_dev_bound 0 e₁ e₂ = 0].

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
    3. Examples

    Layer: MDP.
    Dependencies: RuleDevUnion, RuleSimulation, OptimalSampleComplexity,
    OptimalTarget, OptimalVarianceBound, OptimalSimulation, GreedyQLoss,
    SampleBudgetQIterates, SampleComplexityBernsteinUnion,
    SampleComplexityBernstein, SampleComplexity, BellmanOptimal,
    BellmanResidual, Mdp, Pmf, PmfExpectation, PmfVariance; Topology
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

(** * 3. Examples *)

(** With no slack in the level the bound vanishes. *)
Example var_dev_bound_zero (γ : R) (n : nat) (ρ e1 e2 : R) : var_dev_bound γ n ρ 0 e1 e2 = 0.
Proof.
  unfold var_dev_bound.
  rewrite (ltac:(ring_paths) : 2 * 0 / INR (S n) = 0), sqrt_0.
  ring_paths.
Qed.
