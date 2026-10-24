(** The Bernstein-type bound for the optimal value, without probability.
    For two models [t] and [u] with rewards bounded by [ρ], write
    [B = ρ/(1 - γ)], [N = n + 1] and [pair_dev] as in
    [MDP/OptimalSimulation]. First, for any rule [σ] and fixed [W]: if
    each [|pair_dev W x (σ x)|] is within the Bernstein radius
    [√(2 w L / N) + 4BL/(3N)] at some [w x ≥ 0], [w x] is within [e₁] of
    [u]'s variance of [r + γ W] at [(x, σ x)], and [u]'s value of [σ] is
    within [e₂] of [W], then the discounted sum under [u] along [σ] of
    those deviations is at most
    [√(2L/N) (√((1 + γ)/(1 - γ)) B + (√e₁ + γ e₂)/(1 - γ)) + 4BL/(3N(1 - γ))],
    by bound (17) of the total-variance lemma for [u] itself. Then, with
    [W = V*_t] and these conditions at every pair, and every pair
    deviation at most [τ], the optimal values satisfy
    [|V*_u - V*_t| ≤] the same bound with [e₂ = τ/(1 - γ)], the two sides
    of [MDP/OptimalSimulation] taken along rules greedy for [V*_t] and for
    [V*_u]. With [u] the plug-in model, these conditions are the events
    of a union bound over the state-action pairs.

    Original, following Azar, Munos and Kappen, "Minimax PAC bounds on
    the sample complexity of reinforcement learning with a generative
    model", Machine Learning 91(3), 2013, read in the authors'
    manuscript hal-00831875v1: lemma 2 (p. 9) with lemma 5 (p. 12), for
    values rather than Q-values. Differences: the paper's lemma 4 is
    replaced by the comparisons of docs/hints/15-mdp.md's "Sample
    complexity (b)", steps 3–4, as in [MDP/SampleComplexityBernstein],
    and the events are hypotheses here.

    Contents:
    1. The discounted deviations along one rule
    2. The optimal values

    Layer: MDP.
    Dependencies: OptimalSimulation, SampleComplexityBernstein,
    TotalVariance, OptimalPolicy, BellmanOptimal, BellmanResidual, Mdp,
    Pmf, PmfExpectation, PmfVariance; Analysis Sqrt; Combinatorics
    FiniteTypes; Numbers Linarith; Reals Axioms, Derived, Ring, Order,
    Inequalities, Abs, AbsTriangle; Hierarchy Operations, Notations,
    Orders; HoTT Basics, Types, Truncations.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sqrt.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.MDP Require Import Pmf PmfExpectation PmfVariance Mdp BellmanResidual
  BellmanOptimal OptimalPolicy TotalVariance SampleComplexityBernstein OptimalSimulation.
Local Open Scope hierarchy_scope.

Section OptimalVarianceBound.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type} `{forall s, Finite (A s)}
    (inh : forall s, merely (A s)) (t u : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (n : nat) (ρ : R) (hρ0 : 0 < ρ) (hρ : forall s a y, Rabs (reward s a y) ≤ ρ).

  Local Notation Vt := (opt_value inh t reward γ hγ0 hγ1).
  Local Notation Vu := (opt_value inh u reward γ hγ0 hγ1).
  Local Notation Du σ := (disc_expect u γ hγ0 hγ1 σ).
  Local Notation pd := (pair_dev t u reward γ).
  Local Notation N := (INR (S n)).
  Local Notation B := (ρ * / (1 - γ)).
  Local Notation rad := (bernstein_radius γ n ρ).

  (** * 1. The discounted deviations along one rule *)

  Theorem rule_dev_variance_bound (σ : DecRule) (W w : X -> R) (hw : forall x, 0 ≤ w x)
    (L e1 e2 : R) (hL : 0 ≤ L)
    (hdev : forall x, Rabs (pd W x (σ x)) ≤ rad (w x) L)
    (he1 : forall x, Rabs (w x - pmf_variance (u x (σ x)) (fun y => reward x (σ x) y + γ * W y))
                     ≤ e1)
    (he2 : forall y, Rabs (ltv u reward σ γ hγ0 hγ1 y - W y) ≤ e2) (s : X)
    : Du σ s (fun x => Rabs (pd W x (σ x)))
      ≤ sqrt (2 * L / N) * (sqrt ((1 + γ) * / (1 - γ)) * B + (sqrt e1 + γ * e2) * / (1 - γ))
        + 4 * B * L / (3 * N) * / (1 - γ).
  Proof.
    pose proof (INR_S_pos n) as hN.
    assert (q1 : 0 < 1 - γ) by linarith.
    assert (he1_0 : 0 ≤ e1).
    { pose proof (he1 s). pose proof (Rabs_pos (w s - pmf_variance (u s (σ s))
                                                 (fun y => reward s (σ s) y + γ * W y))).
      linarith. }
    assert (he2_0 : 0 ≤ e2).
    { pose proof (he2 s). pose proof (Rabs_pos (ltv u reward σ γ hγ0 hγ1 s - W s)). linarith. }
    set (k := sqrt (2 * L / N)).
    assert (hk : 0 ≤ k) by exact (sqrt_pos _).
    set (b1 := sqrt e1 + γ * e2).
    set (c2 := 4 * B * L / (3 * N)).
    set (svh := step_var u reward γ hγ0 hγ1 σ).
    (** Each deviation is within the radius at [u]'s own one-step
        variance, widened by [e₁] and [γ e₂]. *)
    assert (hx : forall x, Rabs (pd W x (σ x)) ≤ k * sqrt (svh x) + (k * b1 + c2)).
    { intro x. refine (Rle_trans _ _ _ (hdev x) _). unfold bernstein_radius.
      pose proof (hw x) as hv.
      assert (hLN : 0 ≤ 2 * L / N).
      { apply Rmult_le_pos; [linarith | exact (Rlt_le_incl _ _ (Rinv_pos _ hN))]. }
      rewrite (ltac:(ring_paths) : 2 * w x * L / N = 2 * L / N * w x).
      rewrite (sqrt_mult_nonneg _ _ hLN hv). fold k.
      set (vP := pmf_variance (u x (σ x)) (fun y => reward x (σ x) y + γ * W y)).
      assert (h1 : sqrt (w x) ≤ sqrt vP + sqrt e1)
        by exact (sqrt_le_add_abs _ _ _ hv (pmf_variance_nonneg _ _) (he1 x)).
      assert (h2 : sqrt vP ≤ sqrt (svh x) + γ * e2).
      { refine (pmf_sd_triangle _ _ _ (γ * e2) (Rmult_le_pos _ _ hγ0 he2_0) _).
        intro y.
        rewrite (ltac:(ring_paths) : reward x (σ x) y + γ * W y
                                     - (reward x (σ x) y + γ * ltv u reward σ γ hγ0 hγ1 y)
                                     = γ * (- (ltv u reward σ γ hγ0 hγ1 y - W y))).
        rewrite Rabs_mult, Rabs_Ropp, (Rabs_pos_eq _ hγ0).
        exact (Rmult_le_compat_l _ _ _ hγ0 (he2 y)). }
      assert (h3 : k * sqrt (w x) ≤ k * (sqrt (svh x) + b1))
        by (apply Rmult_le_compat_l; [exact hk | unfold b1; linarith]).
      change (k * sqrt (w x) + c2 ≤ k * sqrt (svh x) + (k * b1 + c2)).
      rewrite (ltac:(ring_paths) : k * (sqrt (svh x) + b1) = k * sqrt (svh x) + k * b1) in h3.
      linarith. }
    (** Bound (17) for [u]. *)
    set (g := fun x => k * sqrt (svh x) + (k * b1 + c2)).
    assert (hup : Du σ s (fun x => Rabs (pd W x (σ x))) ≤ Du σ s g)
      by (apply disc_expect_le; exact hx).
    assert (hg : Du σ s g = k * Du σ s (fun x => sqrt (svh x)) + (k * b1 + c2) * / (1 - γ)).
    { unfold g. rewrite disc_expect_plus, disc_expect_scal, disc_expect_const. reflexivity. }
    pose proof (disc_sqrt_step_var u reward γ hγ0 hγ1 σ ρ hρ s) as h17.
    change (Du σ s (fun x => sqrt (svh x)) ≤ sqrt ((1 + γ) * / (1 - γ)) * B) in h17.
    pose proof (Rmult_le_compat_l _ _ _ hk h17) as hk17.
    assert (eR : k * (sqrt ((1 + γ) * / (1 - γ)) * B + b1 * / (1 - γ)) + c2 * / (1 - γ)
                 = k * (sqrt ((1 + γ) * / (1 - γ)) * B) + (k * b1 + c2) * / (1 - γ))
      by ring_paths.
    change (Du σ s (fun x => Rabs (pd W x (σ x)))
            ≤ k * (sqrt ((1 + γ) * / (1 - γ)) * B + b1 * / (1 - γ)) + c2 * / (1 - γ)).
    rewrite eR. linarith.
  Qed.

  (** * 2. The optimal values *)

  Theorem opt_value_variance_bound (w : forall x, A x -> R) (hw : forall x a, 0 ≤ w x a)
    (L e1 τ : R) (hL : 0 ≤ L)
    (hdev : forall x a, Rabs (pd Vt x a) ≤ rad (w x a) L)
    (he1 : forall x a, Rabs (w x a - pmf_variance (u x a) (fun y => reward x a y + γ * Vt y))
                       ≤ e1)
    (hτ : forall x a, Rabs (pd Vt x a) ≤ τ) (s : X)
    : Rabs (Vu s - Vt s)
      ≤ sqrt (2 * L / N) * (sqrt ((1 + γ) * / (1 - γ)) * B
                            + (sqrt e1 + γ * (τ * / (1 - γ))) * / (1 - γ))
        + 4 * B * L / (3 * N) * / (1 - γ).
  Proof.
    pose proof (greedy_merely inh t reward γ Vt) as gt.
    pose proof (greedy_merely inh u reward γ Vu) as gu.
    strip_truncations. destruct gt as [σt g], gu as [σu g'].
    (** Below, along the rule greedy for [V*_t]. *)
    assert (he2t : forall y, Rabs (ltv u reward σt γ hγ0 hγ1 y - Vt y) ≤ τ * / (1 - γ)).
    { intro y. rewrite (ltv_greedy_sim inh t u reward γ hγ0 hγ1 σt g y).
      exact (disc_expect_abs_bound u γ hγ0 hγ1 σt y _ τ (fun x => hτ x (σt x))). }
    pose proof (rule_dev_variance_bound σt Vt (fun x => w x (σt x)) (fun x => hw x _) L e1 _ hL
                  (fun x => hdev x _) (fun x => he1 x _) he2t s) as bt.
    pose proof (opt_value_sim_lower inh t u reward γ hγ0 hγ1 σt g s) as lo.
    assert (hlo : Du σt s (fun x => (-1) * Rabs (pd Vt x (σt x)))
                  ≤ Du σt s (fun x => pd Vt x (σt x))).
    { apply disc_expect_le. intro x. pose proof (Rabs_opp_le (pd Vt x (σt x))). linarith. }
    rewrite disc_expect_scal in hlo.
    (** Above, along the rule greedy for [V*_u]. *)
    assert (he2u : forall y, Rabs (ltv u reward σu γ hγ0 hγ1 y - Vt y) ≤ τ * / (1 - γ)).
    { intro y. rewrite (ap10 (greedy_ltv inh u reward γ hγ0 hγ1 σu g') y).
      exact (opt_value_close inh t u reward γ hγ0 hγ1 τ hτ y). }
    pose proof (rule_dev_variance_bound σu Vt (fun x => w x (σu x)) (fun x => hw x _) L e1 _ hL
                  (fun x => hdev x _) (fun x => he1 x _) he2u s) as bu.
    pose proof (opt_value_sim_upper inh t u reward γ hγ0 hγ1 σu g' s) as up.
    assert (hup : Du σu s (fun x => pd Vt x (σu x)) ≤ Du σu s (fun x => Rabs (pd Vt x (σu x))))
      by (apply disc_expect_le; intro x; exact (Rle_abs _)).
    apply Rabs_le; linarith.
  Qed.

End OptimalVarianceBound.
