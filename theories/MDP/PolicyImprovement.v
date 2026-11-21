(** Policy improvement. Two decision rules of a Markov decision process
    with finitely many states and discount [0 ≤ γ < 1] are compared by
    one Bellman step against the first's long-term value: if [τ]'s
    Bellman operator gives at least as much as [σ]'s on [σ]'s value at
    every state, then [τ]'s value is at least [σ]'s everywhere, and
    likewise with the inequalities reversed (contraction coinduction).
    With finitely many and merely at least one action at each state, a
    rule greedy for [σ]'s value passes this test, so it is at least as
    good as [σ], and such a rule merely exists. A rule greedy for its
    own value is optimal: its value is a fixed point of the optimal
    Bellman operator, which is where policy iteration stops. Example: in
    a process with one action at each state every rule is optimal.

    Re-proved from FormalML CertRL/mdp ([policy_improvement_1],
    [policy_improvement_2], [improved], [improved_is_better_aux],
    [improved_is_better], [improved_tot], [improved_tot_better],
    [improved_has_better_value]; lines 1641-1737; Koundinya Vajjha,
    Avraham Shinnar, Barry Trager, Vasily Pestun, Nathan Fulton; IBM's
    FormalML project).
    Changes: the improved rule is any rule satisfying OptimalPolicy's
    [IsGreedy], merely existing, rather than the argmax over a chosen
    list of actions; the optimality of a rule greedy for its own value
    is added (original, the stopping criterion of policy iteration).

    Contents:
    1. Comparing two rules by one step
    2. Greedy improvement
    3. The stopping criterion
    4. Examples

    Layer: MDP.

    Provenance: FormalML-MDP; module CertRL/mdp (`policy_improvement_1`,
    `policy_improvement_2`, `improved`, `improved_is_better_aux`,
    `improved_is_better`, `improved_tot`, `improved_tot_better`,
    `improved_has_better_value`, lines 1641-1737 read); commit
    8ee433dc802fca35f6bceb6dacb69d3c1315e886; 1737 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Reals Require Import Axioms.
From Quince.Analysis Require Import FiniteArgmax.
From Quince.Topology Require Import Contraction SupMetric.
From Quince.MDP Require Import Pmf Mdp BellmanPolicy BellmanOptimal OptimalPolicy.
Local Open Scope hierarchy_scope.

Section Compare.

  Context {X : Type} `{Finite X} {A : X -> Type} (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1).

  Local Notation ltv σ := (ltv t reward σ γ hγ0 hγ1).
  Local Notation T σ := (bellman_op t reward γ σ).

  Local Instance iscontraction_T `{lem : ExcludedMiddle} `{ua : Univalence}
      (σ : DecRule) : IsContraction sup_dist γ (T σ)
    := iscontraction_bellman_op t reward γ hγ0 hγ1 σ.

  (** * 1. Comparing two rules by one step *)

  Theorem policy_improvement_ge `{lem : ExcludedMiddle} `{ua : Univalence} (σ τ : DecRule)
    (h : forall s, T σ (ltv σ) s ≤ T τ (ltv σ) s) (s : X)
    : ltv σ s ≤ ltv τ s.
  Proof.
    refine (contraction_coinduction_le (T τ) γ (bellman_op_mono t reward γ hγ0 τ) (ltv τ)
              (ltv_bellman_fixed t reward γ hγ0 hγ1 τ) (ltv σ) _ s).
    intros x. exact (transport (fun w => w ≤ _) (ltv_bellman t reward γ hγ0 hγ1 σ x) (h x)).
  Qed.

  Theorem policy_improvement_le `{lem : ExcludedMiddle} `{ua : Univalence} (σ τ : DecRule)
    (h : forall s, T τ (ltv σ) s ≤ T σ (ltv σ) s) (s : X)
    : ltv τ s ≤ ltv σ s.
  Proof.
    refine (contraction_coinduction_ge (T τ) γ (bellman_op_mono t reward γ hγ0 τ) (ltv τ)
              (ltv_bellman_fixed t reward γ hγ0 hγ1 τ) (ltv σ) _ s).
    intros x. exact (transport (fun w => _ ≤ w) (ltv_bellman t reward γ hγ0 hγ1 σ x) (h x)).
  Qed.

  (** * 2. Greedy improvement *)

  Theorem greedy_improves `{lem : ExcludedMiddle} `{ua : Univalence}
      (σ τ : DecRule) (g : IsGreedy t reward γ (ltv σ) τ) (s : X)
    : ltv σ s ≤ ltv τ s.
  Proof. exact (policy_improvement_ge σ τ (fun x => g x (σ x)) s). Qed.

  Context `{forall s, Finite (A s)} (inh : forall s, merely (A s)).

  Theorem improvement_merely `{lem : ExcludedMiddle} `{ua : Univalence} (σ : DecRule)
    : merely {τ : DecRule & IsGreedy t reward γ (ltv σ) τ * (forall s, ltv σ s ≤ ltv τ s)}%type.
  Proof.
    refine (Trunc_functor (-1) _ (greedy_merely inh t reward γ (ltv σ))). intros [τ g].
    exact (τ; (g, greedy_improves σ τ g)).
  Qed.

  (** * 3. The stopping criterion *)

  Theorem greedy_self_optimal `{lem : ExcludedMiddle} `{ua : Univalence}
      (σ : DecRule) (g : IsGreedy t reward γ (ltv σ) σ)
    : ltv σ = opt_value inh t reward γ hγ0 hγ1.
  Proof.
    apply (opt_value_unique inh t reward γ hγ0 hγ1).
    apply path_forall. intros s.
    exact (amax_at _ (inh s) (σ s) (g s) @ ltv_bellman t reward γ hγ0 hγ1 σ s).
  Qed.

End Compare.

(** * 4. Examples *)

Example one_action_optimal `{lem : ExcludedMiddle} `{ua : Univalence}
    (r γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
  : ltv (A := fun _ : Unit => Unit) (fun _ _ => pmf_ret tt) (fun _ _ _ => r) (fun _ => tt)
      γ hγ0 hγ1
    = opt_value (A := fun _ : Unit => Unit) (fun _ => tr tt) (fun _ _ => pmf_ret tt)
        (fun _ _ _ => r) γ hγ0 hγ1.
Proof. exact (greedy_self_optimal _ _ _ _ _ _ _ (isgreedy_one_action r γ _)). Qed.
