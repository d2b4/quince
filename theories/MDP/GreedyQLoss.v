(** The loss of a rule greedy for an approximate Q-function, and
    corollary 1 of Azar, Munos and Kappen. A rule [σ] is greedy for a
    function [W] on state-action pairs when [σ s] maximizes [W (s, ·)] at
    every state. Then [σ]'s action at [s] loses at most [2‖W - Q*‖]
    against the best one, so [0 ≤ V* - V^σ ≤ 2‖W - Q*‖ + γ‖V^σ - V*‖]
    and [‖V^σ - V*‖ ≤ 2‖W - Q*‖/(1 - γ)]; the Q-values of [σ] are within
    [γ] times that of [Q*]. For [W] the [k]th iterate of Q-value
    iteration from [0], within [γᵏB] of [Q*] for rewards in [[-ρ, ρ]],
    the greedy rule's value is within [2γᵏB/(1 - γ)] of [V*] and its
    Q-values within [2γ^{k+1}B/(1 - γ)] of [Q*]. Example: in a model
    with one action at each state every rule is greedy for every [W].

    Original, following Azar, Munos and Kappen, "Minimax PAC bounds on
    the sample complexity of reinforcement learning with a generative
    model", Machine Learning 91(3), 2013, read in the authors'
    manuscript hal-00831875v1: corollary 1 (p. 9, rendered), there
    [‖Q̂^{π_k} - Q̂*‖ ≤ 2γᵏβ²] and [‖V̂^{π_k} - V̂*‖ ≤ 2γᵏβ²] for rewards
    in [[0, 1]], which it derives from lemma 1 and Singh and Yee, "An
    upper bound on the loss from approximate optimal-value functions",
    Machine Learning 16(3), 1994, pp. 227–233, cited there: their
    corollary 2 (p. 231, rendered), the loss [V* - V^σ] of a rule [σ]
    greedy for a [Q̃] within [ε] of [Q*] at most [2ε/(1 - γ)], is
    [greedy_q_value] below; the bound on the Q-values is not theirs.
    Differences: the bound here is [2γᵏBβ], which is the
    paper's at [ρ = 1], and [2γ^{k+1}Bβ] for the Q-values; the paper's
    case of policy iteration, where [Q^{π_k}] is the next iterate, is
    [MDP/SampleBudgetPolicyIteration]'s [policy_iteration_q]; the
    first iterate is [0] in place of any [Q₀] in [[0, β]].

    Contents:
    1. Rules greedy for a Q-function
    2. Corollary 1 for Q-value iteration
    3. Examples

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs AbsTriangle Dist
  Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import FiniteArgmax.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Topology Require Import SupMetric.
From Quince.MDP Require Import Pmf Mdp BellmanOptimal OptimalPolicy QValues
  SampleBudgetQIterates.
Local Open Scope hierarchy_scope.

Section GreedyQLoss.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type} `{forall s, Finite (A s)}
    (inh : forall s, merely (A s)) (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1).

  Local Notation ltv σ := (ltv t reward σ γ hγ0 hγ1).
  Local Notation V := (opt_value inh t reward γ hγ0 hγ1).
  Local Notation Q := (opt_q inh t reward γ hγ0 hγ1).

  (** * 1. Rules greedy for a Q-function *)

  (** At every state [σ] takes an action maximal for [W]. *)
  Definition IsGreedyQ (W : {s : X & A s} -> R) (σ : DecRule) : Type
    := forall s, IsArgmax (fun a => W (s; a)) (σ s).

  (** [σ]'s action loses at most [2‖W - Q*‖] against the best. *)
  Lemma greedy_q_gap `{lem : ExcludedMiddle} `{ua : Univalence}
      (W : {s : X & A s} -> R) (σ : DecRule) (g : IsGreedyQ W σ) (s : X)
    : V s - Q (s; σ s) ≤ 2 * sup_dist W Q.
  Proof.
    rewrite <- (ap10 (qmax_opt_q inh t reward γ hγ0 hγ1) s).
    pose proof (coord_le_sup_dist W Q (s; σ s)) as h1. unfold Rdist in h1.
    pose proof (Rabs_opp_le (W (s; σ s) - Q (s; σ s))).
    assert (h : qmax inh Q s ≤ W (s; σ s) + sup_dist W Q).
    { apply amax_le. intros a.
      pose proof (coord_le_sup_dist W Q (s; a)) as h2. unfold Rdist in h2.
      pose proof (Rabs_opp_le (W (s; a) - Q (s; a))).
      pose proof (g s a). cbn in *. linarith. }
    pose proof (Rle_abs (W (s; σ s) - Q (s; σ s))). linarith.
  Qed.

  (** Singh and Yee's bound: [‖V^σ - V*‖ ≤ 2‖W - Q*‖/(1 - γ)]. *)
  Theorem greedy_q_value `{lem : ExcludedMiddle} `{ua : Univalence}
      (W : {s : X & A s} -> R) (σ : DecRule) (g : IsGreedyQ W σ)
    : sup_dist (ltv σ) V ≤ 2 * sup_dist W Q * / (1 - γ).
  Proof.
    pose proof (sup_dist_nonneg W Q) as he. pose proof (sup_dist_nonneg (ltv σ) V) as hd.
    assert (h : sup_dist (ltv σ) V ≤ 2 * sup_dist W Q + γ * sup_dist (ltv σ) V).
    { apply sup_dist_le; [pose proof (Rmult_le_pos _ _ hγ0 hd); linarith |]. intros s.
      pose proof (greedy_q_gap W σ g s) as h1.
      rewrite opt_q_act_value in h1.
      pose proof (act_value_dist t reward γ hγ0 (ltv σ) V s (σ s)) as h2.
      pose proof (ltv_qvalue t reward γ hγ0 hγ1 σ s) as e. unfold qvalue in e.
      rewrite <- e in h2.
      pose proof (ltv_le_opt_value inh t reward γ hγ0 hγ1 σ s) as h3.
      unfold Rdist in *. pose proof (Rle_abs (ltv σ s - act_value t reward γ V s (σ s))).
      pose proof (Rabs_opp_le (ltv σ s - act_value t reward γ V s (σ s))).
      rewrite (Rabs_left1 _ (ltac:(linarith) : ltv σ s - V s ≤ 0)). linarith. }
    assert (h1γ : 0 < 1 - γ) by (change (0 < 1 - γ); linarith).
    apply (Rmult_le_reg_r _ _ _ h1γ).
    rewrite (ltac:(cfield_paths; repeat split; positivity)
              : 2 * sup_dist W Q * / (1 - γ) * (1 - γ) = 2 * sup_dist W Q).
    rewrite (ltac:(cring_paths)
              : sup_dist (ltv σ) V * (1 - γ) = sup_dist (ltv σ) V - γ * sup_dist (ltv σ) V).
    linarith.
  Qed.

  (** And in Q-values, one more [γ]. *)
  Theorem greedy_q_qvalue `{lem : ExcludedMiddle} `{ua : Univalence}
      (W : {s : X & A s} -> R) (σ : DecRule) (g : IsGreedyQ W σ)
    (s : X) (a : A s)
    : Rabs (qvalue t reward γ hγ0 hγ1 σ s a - Q (s; a)) ≤ γ * (2 * sup_dist W Q * / (1 - γ)).
  Proof.
    rewrite opt_q_act_value. unfold qvalue.
    refine (Rle_trans _ _ _ (act_value_dist t reward γ hγ0 _ _ s a) _).
    exact (Rmult_le_compat_l _ _ _ hγ0 (greedy_q_value W σ g)).
  Qed.

  (** * 2. Corollary 1 for Q-value iteration *)

  Context (ρ : R) (hρ0 : 0 ≤ ρ).

  Local Notation B := (ρ * / (1 - γ)).

  Lemma q_iterate_loss_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (hρ : forall s a y, Rabs (reward s a y) ≤ ρ) (k : nat)
    : 2 * sup_dist (q_iterate inh t reward γ k) Q * / (1 - γ) ≤ 2 * (pow γ k * B) * / (1 - γ).
  Proof.
    apply Rmult_le_compat_r.
    - apply Rlt_le_incl, Rinv_pos. change (0 < 1 - γ); linarith.
    - pose proof (q_iterate_dist inh t reward γ hγ0 hγ1 ρ hρ0 hρ k). linarith.
  Qed.

  (** Corollary 1 in values: [‖V^{π_k} - V*‖ ≤ 2γᵏB/(1 - γ)]. *)
  Theorem q_iterate_greedy_value `{lem : ExcludedMiddle} `{ua : Univalence}
      (hρ : forall s a y, Rabs (reward s a y) ≤ ρ) (k : nat) (σ : DecRule)
    (g : IsGreedyQ (q_iterate inh t reward γ k) σ)
    : sup_dist (ltv σ) V ≤ 2 * (pow γ k * B) * / (1 - γ).
  Proof. exact (Rle_trans _ _ _ (greedy_q_value _ σ g) (q_iterate_loss_le hρ k)). Qed.

  (** Corollary 1 in Q-values: [|Q^{π_k} - Q*| ≤ 2γ^{k+1}B/(1 - γ)]. *)
  Theorem q_iterate_greedy_q `{lem : ExcludedMiddle} `{ua : Univalence}
      (hρ : forall s a y, Rabs (reward s a y) ≤ ρ) (k : nat) (σ : DecRule)
    (g : IsGreedyQ (q_iterate inh t reward γ k) σ) (s : X) (a : A s)
    : Rabs (qvalue t reward γ hγ0 hγ1 σ s a - Q (s; a)) ≤ γ * (2 * (pow γ k * B) * / (1 - γ)).
  Proof.
    refine (Rle_trans _ _ _ (greedy_q_qvalue _ σ g s a) _).
    exact (Rmult_le_compat_l _ _ _ hγ0 (q_iterate_loss_le hρ k)).
  Qed.

End GreedyQLoss.

(** * 3. Examples *)

(** With one action at each state, every rule is greedy for every [W]. *)
Example isgreedyq_unit {X : Type} (W : {s : X & Unit} -> R) (σ : DecRule (A := fun _ => Unit))
  : IsGreedyQ W σ.
Proof. intros s []. destruct (σ s). exact (Rle_refl _). Qed.

(** At [k = 0] the bound of [q_iterate_greedy_value] is [2B/(1 - γ)]. *)
Example q_iterate_greedy_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    (γ B : R) : 2 * (pow γ 0 * B) * / (1 - γ) = 2 * B * / (1 - γ).
Proof. change (pow γ 0) with 1. cring_paths. Qed.
