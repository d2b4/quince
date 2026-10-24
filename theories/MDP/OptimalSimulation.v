(** The simulation lemma for the optimal value. For two models [t] and
    [u] with the same rewards, write [V*_t] and [V*_u] for their optimal
    values and [pair_dev W s a] for the difference of [u]'s and [t]'s
    action values at [(s, a)] for a fixed [W]. For a rule [σt] greedy for
    [V*_t], the value of [σt] under [u] differs from [V*_t] by the
    discounted sum, under [u] along [σt], of [pair_dev V*_t] at [σt]'s
    actions. So [V*_u - V*_t] lies between that sum and the same sum
    along a rule [σu] greedy for [V*_u]. Both sums are taken at the fixed
    [V*_t], which is what lets a concentration bound for each pair apply
    when [u] is a plug-in model. In particular [|V*_u - V*_t| ≤ τ/(1 - γ)]
    when every pair deviation is at most [τ]. The optimal Q-functions,
    the action values against the optimal values, differ by at most
    [γ ‖V*_u - V*_t‖] plus the pair deviation at [V*_t].

    Original, following Azar, Munos and Kappen, "Minimax PAC bounds on
    the sample complexity of reinforcement learning with a generative
    model", Machine Learning 91(3), 2013, read in the authors'
    manuscript hal-00831875v1: lemma 2 (p. 9), here for values rather
    than Q-values, through the Bellman residual of [V*_t] in place of the
    paper's resolvents [(I - γ P̂^σ)^{-1}]; the Q-functions follow from
    the values by one more step.

    Contents:
    1. Pair deviations
    2. The value of a rule greedy for the first model
    3. The optimal values compared
    4. The optimal Q-functions compared
    5. Examples

    Layer: MDP.
    Dependencies: QValues, OptimalPolicy, BellmanOptimal,
    BellmanResidual, BellmanPolicy, Mdp, Pmf, PmfExpectation; Topology
    SupMetric; Analysis FiniteArgmax;
    Combinatorics FiniteTypes; Numbers Linarith; Reals Axioms, Derived,
    Ring, Order, Inequalities, Abs, AbsTriangle, Dist; Hierarchy Operations,
    Notations, Orders; HoTT Basics, Types, Truncations.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import FiniteArgmax.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Topology Require Import SupMetric.
From Quince.MDP Require Import Pmf PmfExpectation Mdp BellmanPolicy BellmanResidual
  BellmanOptimal OptimalPolicy QValues.
Local Open Scope hierarchy_scope.

Section OptimalSimulation.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type} `{forall s, Finite (A s)}
    (inh : forall s, merely (A s)) (t u : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1).

  Local Notation Vt := (opt_value inh t reward γ hγ0 hγ1).
  Local Notation Vu := (opt_value inh u reward γ hγ0 hγ1).
  Local Notation Du σ := (disc_expect u γ hγ0 hγ1 σ).

  (** * 1. Pair deviations *)

  Definition pair_dev (W : X -> R) (s : X) (a : A s) : R
    := act_value u reward γ W s a - act_value t reward γ W s a.

  (** The difference of the two models' operators of a rule. *)
  Lemma bellman_op_pair_dev (σ : DecRule) (W : X -> R) (s : X)
    : bellman_op u reward γ σ W s - bellman_op t reward γ σ W s = pair_dev W s (σ s).
  Proof. reflexivity. Qed.

  (** * 2. The value of a rule greedy for the first model *)

  Theorem ltv_greedy_sim (σt : DecRule) (g : IsGreedy t reward γ Vt σt) (s : X)
    : ltv u reward σt γ hγ0 hγ1 s - Vt s = Du σt s (fun x => pair_dev Vt x (σt x)).
  Proof.
    refine (bellman_residual u reward γ hγ0 hγ1 σt s Vt @ _).
    apply disc_expect_ext. intros x.
    rewrite <- (bellman_op_pair_dev σt Vt x).
    assert (e : bellman_op t reward γ σt Vt x = Vt x).
    { rewrite bellman_op_act_value.
      refine ((amax_at _ (inh x) (σt x) (g x))^ @ _).
      exact (ap10 (opt_value_fixed inh t reward γ hγ0 hγ1) x). }
    rewrite e. reflexivity.
  Qed.

  (** * 3. The optimal values compared *)

  Theorem opt_value_sim_lower (σt : DecRule) (g : IsGreedy t reward γ Vt σt) (s : X)
    : Du σt s (fun x => pair_dev Vt x (σt x)) ≤ Vu s - Vt s.
  Proof.
    rewrite <- (ltv_greedy_sim σt g s).
    pose proof (ltv_le_opt_value inh u reward γ hγ0 hγ1 σt s). linarith.
  Qed.

  Theorem opt_value_sim_upper (σu : DecRule) (g : IsGreedy u reward γ Vu σu) (s : X)
    : Vu s - Vt s ≤ Du σu s (fun x => pair_dev Vt x (σu x)).
  Proof.
    rewrite <- (ap10 (greedy_ltv inh u reward γ hγ0 hγ1 σu g) s).
    rewrite (bellman_residual u reward γ hγ0 hγ1 σu s Vt).
    apply disc_expect_le. intros x.
    rewrite <- (bellman_op_pair_dev σu Vt x).
    pose proof (bellman_op_le_max inh t reward γ σu Vt x) as h.
    rewrite (ap10 (opt_value_fixed inh t reward γ hγ0 hγ1) x) in h. linarith.
  Qed.

  (** Lemma 2 in value form: both bounds, for greedy rules that merely exist. *)
  Theorem opt_value_close (τ : R) (h : forall x a, Rabs (pair_dev Vt x a) ≤ τ) (s : X)
    : Rabs (Vu s - Vt s) ≤ τ * / (1 - γ).
  Proof.
    pose proof (greedy_merely inh t reward γ Vt) as gt.
    pose proof (greedy_merely inh u reward γ Vu) as gu.
    strip_truncations. destruct gt as [σt g], gu as [σu g'].
    pose proof (opt_value_sim_lower σt g s) as lo. pose proof (opt_value_sim_upper σu g' s) as up.
    pose proof (disc_expect_abs_bound u γ hγ0 hγ1 σt s _ τ (fun x => h x (σt x))) as b1.
    pose proof (disc_expect_abs_bound u γ hγ0 hγ1 σu s _ τ (fun x => h x (σu x))) as b2.
    pose proof (Rabs_opp_le (Du σt s (fun x => pair_dev Vt x (σt x)))).
    pose proof (Rle_abs (Du σu s (fun x => pair_dev Vt x (σu x)))).
    apply Rabs_le; linarith.
  Qed.

  (** * 4. The optimal Q-functions compared *)

  (** [Q*_u - Q*_t] is [γ P_u (V*_u - V*_t)] plus the pair deviation at
      [V*_t]. *)
  Theorem opt_q_close (e τ : R) (he : forall x, Rabs (Vu x - Vt x) ≤ e)
    (hτ : forall x a, Rabs (pair_dev Vt x a) ≤ τ) (s : X) (a : A s)
    : Rabs (opt_q inh u reward γ hγ0 hγ1 (s; a) - opt_q inh t reward γ hγ0 hγ1 (s; a))
      ≤ γ * e + τ.
  Proof.
    rewrite !opt_q_act_value.
    rewrite (ltac:(ring_paths)
              : act_value u reward γ Vu s a - act_value t reward γ Vt s a
                = (act_value u reward γ Vu s a - act_value u reward γ Vt s a)
                  + (act_value u reward γ Vt s a - act_value t reward γ Vt s a)).
    refine (Rle_trans _ _ _ (Rabs_triang _ _) _).
    pose proof (hτ s a) as h2. unfold pair_dev in h2.
    assert (he0 : 0 ≤ e) by exact (Rle_trans _ _ _ (Rabs_pos _) (he s)).
    pose proof (Rle_trans _ _ _ (act_value_dist u reward γ hγ0 Vu Vt s a)
                  (Rmult_le_compat_l _ _ _ hγ0 (sup_dist_le Vu Vt e he0 he))) as h1.
    unfold Rdist in h1. linarith.
  Qed.

End OptimalSimulation.

(** * 5. Examples *)

(** A model does not deviate from itself. *)
Example pair_dev_self {X : Type} {A : X -> Type} (t : forall s, A s -> Pmf X)
  (reward : forall s, A s -> X -> R) (γ : R) (W : X -> R) (s : X) (a : A s)
  : pair_dev t t reward γ W s a = 0.
Proof. unfold pair_dev. ring_paths. Qed.
