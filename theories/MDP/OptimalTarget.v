(** The optimal value's backup target at a state-action pair,
    [r(x, a, ·) + γ V*_t], with its one-step variance under the true
    model [t]. The target is bounded by [B = ρ/(1 - γ)], since [V*_t] is
    the value of a rule greedy for it. For any second model [u], the pair
    deviation of [MDP/OptimalSimulation] at [V*_t] is [u]'s mean of the
    target less [t]'s, by linearity of expectation: the form in which
    [MDP/OptimalSampleComplexity] takes [u] to be the plug-in model.

    Original, following Azar, Munos and Kappen, "Minimax PAC bounds on
    the sample complexity of reinforcement learning with a generative
    model", Machine Learning 91(3), 2013, read in the authors'
    manuscript hal-00831875v1: lemma 3 (p. 10, rendered), whose
    deviations are of [P - P̂] applied to the fixed [V*].

    Contents:
    1. The target and its bound
    2. Examples

    Layer: MDP.
    Dependencies: OptimalSimulation, OptimalPolicy, BellmanOptimal,
    PerformanceDifference, Mdp, Pmf, PmfExpectation, PmfVariance; Numbers
    Linarith; Reals Axioms, Derived, Ring, Order, Inequalities, Abs,
    AbsTriangle; Combinatorics FiniteTypes; Hierarchy Operations,
    Notations, Orders; HoTT Basics, Types, Truncations.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.MDP Require Import Pmf PmfExpectation PmfVariance Mdp PerformanceDifference
  BellmanOptimal OptimalPolicy OptimalSimulation.
Local Open Scope hierarchy_scope.

Section OptimalTarget.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type} `{forall s, Finite (A s)}
    (inh : forall s, merely (A s)) (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1).

  Local Notation Vt := (opt_value inh t reward γ hγ0 hγ1).

  (** * 1. The target and its bound *)

  Definition opt_target (x : X) (a : A x) (y : X) : R := reward x a y + γ * Vt y.

  Definition opt_var (x : X) (a : A x) : R := pmf_variance (t x a) (opt_target x a).

  (** The pair deviation at [V*_t] is the difference of the two models'
      means of the target. *)
  Lemma pair_dev_target (u : forall s, A s -> Pmf X) (x : X) (a : A x)
    : pair_dev t u reward γ Vt x a
      = pmf_expect (u x a) (opt_target x a) - pmf_expect (t x a) (opt_target x a).
  Proof.
    unfold pair_dev, act_value, opt_target.
    rewrite !pmf_expect_plus, !pmf_expect_scal. ring_paths.
  Qed.

  Context (ρ : R) (hρ : forall s a y, Rabs (reward s a y) ≤ ρ).

  Lemma opt_target_bound (x : X) (a : A x) (y : X)
    : Rabs (opt_target x a y) ≤ ρ * / (1 - γ).
  Proof.
    pose proof (greedy_merely inh t reward γ Vt) as gt.
    strip_truncations. destruct gt as [σt g].
    unfold opt_target. rewrite <- (greedy_ltv inh t reward γ hγ0 hγ1 σt g).
    assert (hp : 0 < 1 - γ) by linarith. pose proof (Rinv_l _ (Rlt_neq _ hp)) as e.
    refine (Rle_trans _ _ _ (Rabs_triang _ _) _).
    rewrite Rabs_mult, (Rabs_pos_eq _ hγ0).
    pose proof (hρ x a y) as l0.
    pose proof (Rmult_le_compat_l _ _ _ hγ0 (ltv_abs_bound t reward γ hγ0 hγ1 σt ρ hρ y)) as l1.
    assert (q : ρ * / (1 - γ) = ρ + γ * (ρ * / (1 - γ))).
    { set (u := / (1 - γ)) in *. refine (_ @ ap (fun z => ρ * z + γ * (ρ * u)) e @ _); ring_paths. }
    rewrite q. exact (Rplus_le_compat _ _ _ _ l0 l1).
  Qed.

  (** * 2. Examples *)

  Example opt_target_at (x : X) (a : A x) (y : X)
    : opt_target x a y = reward x a y + γ * Vt y.
  Proof. reflexivity. Qed.

  Example opt_var_nonneg (x : X) (a : A x) : 0 ≤ opt_var x a.
  Proof. exact (pmf_variance_nonneg _ _). Qed.

  (** With the true model as the second, the pair deviation is zero. *)
  Example pair_dev_target_self (x : X) (a : A x) : pair_dev t t reward γ Vt x a = 0.
  Proof. rewrite pair_dev_target. ring_paths. Qed.

End OptimalTarget.
