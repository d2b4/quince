(** Theorem 1 for policy iteration. Policy iteration is a sequence of
    decision rules [σ_k], each greedy for the value of the one before.
    A rule [τ] greedy for [V^σ] has [V^τ ≥ T V^σ] for the Bellman
    optimality operator [T], by policy improvement and the monotonicity
    of [τ]'s Bellman operator, so [0 ≤ V* - V^τ ≤ T V* - T V^σ] and
    [‖V* - V^τ‖ ≤ γ ‖V* - V^σ‖]. Hence [‖V* - V^{σ_k}‖ ≤ 2γᵏB] for
    rewards in [[-ρ, ρ]], and the Q-values of [σ_k] are within
    [2γ^{k+1}B] of [Q*]. On the event of [MDP/SampleBudgetQIterates]'s
    [opt_q_budget], policy iteration on the plug-in model then has
    Q-values within [3ε] of the true [Q*], once [2γᵏB ≤ ε].

    Original, following Azar, Munos and Kappen, "Minimax PAC bounds on
    the sample complexity of reinforcement learning with a generative
    model", Machine Learning 91(3), 2013, read in the authors'
    manuscript hal-00831875v1: theorem 1 (pp. 6–7) and lemma 1 (p. 8,
    rendered), whose second half bounds [Q̂* - Q_k] for [Q_k] the
    Q-values of [π_{k-1}]. Differences: the proof is in values, through
    [T], where the paper compares [P̂^{π̂*} Q̂*] with [P̂^{π_{k-1}} Q_{k-1}];
    the first rule is any rule, not one greedy for a [Q₀] in [[0, β]],
    so the bound is [2γᵏB] in place of [γᵏβ]; the sequence of rules is
    a hypothesis, since a greedy rule merely exists.

    Contents:
    1. One step of policy iteration
    2. Policy iteration
    3. Policy iteration on the plug-in model
    4. Examples

    Layer: MDP.
    Dependencies: SampleBudgetQIterates, SampleBudgetIterates,
    SampleBudgetLevel, PolicyImprovement, PerformanceDifference,
    QValues, OptimalPolicy, BellmanOptimal, BellmanPolicy,
    SampleComplexity, Mdp, Pmf, PmfExpectation; Topology SupMetric;
    Probability ProbabilityMeasure, Independence, LebesgueExpectation;
    Measure SigmaAlgebra, MeasurableMap, Borel; Analysis FiniteArgmax,
    Ln; Combinatorics FiniteTypes; Numbers Linarith; Reals Axioms,
    Derived, Ring, Order, Inequalities, Abs, AbsTriangle, Dist, Pow;
    Hierarchy Operations, Notations, Orders, Subsets; HoTT Basics,
    Types, Truncations, ExcludedMiddle, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Subsets.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle Dist
  Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import FiniteArgmax Ln.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Topology Require Import SupMetric.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence.
From Quince.MDP Require Import Pmf PmfExpectation Mdp BellmanPolicy BellmanOptimal
  OptimalPolicy QValues PolicyImprovement PerformanceDifference SampleComplexity
  SampleBudgetLevel SampleBudgetIterates SampleBudgetQIterates.
Local Open Scope hierarchy_scope.

Section PolicyIteration.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type} `{forall s, Finite (A s)}
    (inh : forall s, merely (A s)) (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1).

  Local Notation ltv σ := (ltv t reward σ γ hγ0 hγ1).
  Local Notation V := (opt_value inh t reward γ hγ0 hγ1).
  Local Notation T := (bellman_max_op inh t reward γ).

  (** * 1. One step of policy iteration *)

  (** A rule greedy for [V^σ] takes the maximum in [T V^σ]. *)
  Lemma greedy_bellman_max (σ τ : DecRule) (g : IsGreedy t reward γ (ltv σ) τ) (s : X)
    : bellman_op t reward γ τ (ltv σ) s = T (ltv σ) s.
  Proof.
    rewrite bellman_op_act_value. unfold bellman_max_op.
    exact (amax_at _ (inh s) (τ s) (g s))^.
  Qed.

  Lemma greedy_ltv_ge (σ τ : DecRule) (g : IsGreedy t reward γ (ltv σ) τ) (s : X)
    : T (ltv σ) s ≤ ltv τ s.
  Proof.
    rewrite <- (greedy_bellman_max σ τ g s).
    refine (transport (fun w => _ ≤ w) (ltv_bellman t reward γ hγ0 hγ1 τ s) _).
    exact (bellman_op_mono t reward γ hγ0 τ _ _ (greedy_improves t reward γ hγ0 hγ1 σ τ g) s).
  Qed.

  (** [0 ≤ V* - V^τ ≤ γ ‖V^σ - V*‖]. *)
  Theorem policy_iteration_step (σ τ : DecRule) (g : IsGreedy t reward γ (ltv σ) τ)
    : sup_dist (ltv τ) V ≤ γ * sup_dist (ltv σ) V.
  Proof.
    apply sup_dist_le; [exact (Rmult_le_pos _ _ hγ0 (sup_dist_nonneg _ _)) |]. intros s.
    pose proof (amax_dist _ _ (inh s) _
                  (fun a => act_value_dist t reward γ hγ0 (ltv σ) V s a)) as hT.
    change (Rdist (T (ltv σ) s) (T V s) ≤ γ * sup_dist (ltv σ) V) in hT.
    rewrite (ap10 (opt_value_fixed inh t reward γ hγ0 hγ1) s) in hT.
    pose proof (greedy_ltv_ge σ τ g s) as h1.
    pose proof (ltv_le_opt_value inh t reward γ hγ0 hγ1 τ s) as h2.
    unfold Rdist in *. pose proof (Rabs_opp_le (T (ltv σ) s - V s)).
    apply Rabs_le; linarith.
  Qed.

  (** * 2. Policy iteration *)

  (** Each rule is greedy for the value of the one before. *)
  Definition IsPolicyIteration (σ : nat -> DecRule) : Type
    := forall k, IsGreedy t reward γ (ltv (σ k)) (σ (S k)).

  Theorem policy_iteration_dist (σ : nat -> DecRule) (h : IsPolicyIteration σ) (k : nat)
    : sup_dist (ltv (σ k)) V ≤ pow γ k * sup_dist (ltv (σ 0%nat)) V.
  Proof.
    induction k as [| k IH].
    - change (pow γ 0) with 1. rewrite Rmult_1_l. exact (Rle_refl _).
    - refine (Rle_trans _ _ _ (policy_iteration_step _ _ (h k)) _).
      change (pow γ (S k)) with (γ * pow γ k). rewrite <- Rmult_assoc.
      exact (Rmult_le_compat_l _ _ _ hγ0 IH).
  Qed.

  Context (ρ : R) (hρ0 : 0 ≤ ρ) (hρ : forall s a y, Rabs (reward s a y) ≤ ρ).

  Local Notation B := (ρ * / (1 - γ)).

  Lemma ltv_opt_dist_bound (σ : DecRule) : sup_dist (ltv σ) V ≤ 2 * B.
  Proof.
    assert (hB : 0 ≤ B).
    { apply Rmult_le_pos; [exact hρ0 |]. apply Rlt_le_incl, Rinv_pos.
      change (0 < 1 - γ); linarith. }
    apply sup_dist_le; [linarith |]. intros s. unfold Rdist.
    pose proof (ltv_abs_bound t reward γ hγ0 hγ1 σ ρ hρ s) as h1.
    pose proof (opt_value_abs_bound inh t reward γ hγ0 hγ1 ρ hρ s) as h2.
    pose proof (Rle_abs (ltv σ s)). pose proof (Rabs_opp_le (ltv σ s)).
    pose proof (Rle_abs (V s)). pose proof (Rabs_opp_le (V s)).
    apply Rabs_le; linarith.
  Qed.

  (** Lemma 1 for policy iteration, in values: [‖V^{σ_k} - V*‖ ≤ 2γᵏB]. *)
  Theorem policy_iteration_value (σ : nat -> DecRule) (h : IsPolicyIteration σ) (k : nat)
    : sup_dist (ltv (σ k)) V ≤ pow γ k * (2 * B).
  Proof.
    refine (Rle_trans _ _ _ (policy_iteration_dist σ h k) _).
    exact (Rmult_le_compat_l _ _ _ (pow_le γ k hγ0) (ltv_opt_dist_bound _)).
  Qed.

  (** And in Q-values: [|Q^{σ_k}(s, a) - Q*(s, a)| ≤ 2γ^{k+1}B]. *)
  Theorem policy_iteration_q (σ : nat -> DecRule) (h : IsPolicyIteration σ) (k : nat)
    (s : X) (a : A s)
    : Rabs (qvalue t reward γ hγ0 hγ1 (σ k) s a - opt_q inh t reward γ hγ0 hγ1 (s; a))
      ≤ γ * (pow γ k * (2 * B)).
  Proof.
    rewrite opt_q_act_value. unfold qvalue.
    refine (Rle_trans _ _ _ (act_value_dist t reward γ hγ0 _ _ s a) _).
    exact (Rmult_le_compat_l _ _ _ hγ0 (policy_iteration_value σ h k)).
  Qed.

End PolicyIteration.

(** * 3. Policy iteration on the plug-in model *)

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section PluginPolicyIteration.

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

  (** For each sample, a policy iteration on the plug-in model. *)
  Context (σ : Ω -> nat -> DecRule)
    (hσ : forall ω, IsPolicyIteration (plugin n Y ω) reward γ hγ0 hγ1 (σ ω)).

  Local Notation Qt := (opt_q inh t reward γ hγ0 hγ1).
  Local Notation N := (INR (S n)).
  Local Notation β := (/ (1 - γ)).
  Local Notation B := (ρ * / (1 - γ)).
  Local Notation level δ := (budget_level (A := A) δ).

  (** Theorem 1 for policy iteration: with probability at least
      [1 - δ], the Q-values of the [k]th rule of policy iteration on the
      plug-in model are within [3ε] of [Q*], once [N ≥ β³L],
      [N ≥ 100 ρ² β³ L / ε²] and [2γᵏB ≤ ε]. *)
  Theorem policy_iteration_budget (δ ε : R) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε)
    (s0 : X) (hN : β * β * β * level δ ≤ N)
    (hNε : 100 * (ρ * ρ) * (β * β * β) * level δ ≤ ε * ε * N)
    (k : nat) (hk : pow γ k * (2 * B) ≤ ε)
    : { E : Ω -> HProp & (is_measurable E * (1 - δ ≤ P E)
          * forall ω, E ω -> forall s a,
              Rabs (qvalue (plugin n Y ω) reward γ hγ0 hγ1 (σ ω k) s a - Qt (s; a))
              ≤ 3 * ε)%type }.
  Proof.
    destruct (opt_q_budget P inh t reward γ hγ0 hγ1 n Y hYm hYi hYe ρ hρ0 hρ δ ε hδ0 hδ1 hε
                s0 hN hNε) as [E [[mE pE] hE]].
    refine (E; (mE, pE, _)). intros ω hω s a.
    pose proof (hE ω hω s a) as h2. set (u := plugin n Y ω) in *.
    pose proof (policy_iteration_q inh u reward γ hγ0 hγ1 ρ (Rlt_le_incl _ _ hρ0) hρ
                  (σ ω) (hσ ω) k s a) as h1.
    pose proof (Rmult_le_compat_l _ _ _ hγ0 hk) as h3.
    pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hε) (Rlt_le_incl _ _ hγ1)).
    rewrite (ltac:(ring_paths)
              : qvalue u reward γ hγ0 hγ1 (σ ω k) s a - Qt (s; a)
                = (qvalue u reward γ hγ0 hγ1 (σ ω k) s a - opt_q inh u reward γ hγ0 hγ1 (s; a))
                  + (opt_q inh u reward γ hγ0 hγ1 (s; a) - Qt (s; a))).
    refine (Rle_trans _ _ _ (Rabs_triang _ _) _). linarith.
  Qed.

  (** With the count of iterations: for [0 < γ],
      [k ≥ ln(2B/ε)/ln(1/γ)] gives [2γᵏB ≤ ε]. *)
  Corollary policy_iteration_budget_count (δ ε : R) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε : 0 < ε) (s0 : X) (hγ : 0 < γ) (hN : β * β * β * level δ ≤ N)
    (hNε : 100 * (ρ * ρ) * (β * β * β) * level δ ≤ ε * ε * N)
    (k : nat) (hk : ln (2 * ρ * / (1 - γ) / ε) * / ln (/ γ) ≤ INR k)
    : { E : Ω -> HProp & (is_measurable E * (1 - δ ≤ P E)
          * forall ω, E ω -> forall s a,
              Rabs (qvalue (plugin n Y ω) reward γ hγ0 hγ1 (σ ω k) s a - Qt (s; a))
              ≤ 3 * ε)%type }.
  Proof.
    refine (policy_iteration_budget δ ε hδ0 hδ1 hε s0 hN hNε k _).
    pose proof (iterate_count_le γ (2 * ρ) ε hγ hγ1 ltac:(linarith) hε k hk) as h.
    rewrite (ltac:(ring_paths) : 2 * ρ * / (1 - γ) = 2 * B) in h. exact h.
  Qed.

End PluginPolicyIteration.

(** * 4. Examples *)

(** A rule greedy for its own value, repeated, is a policy iteration. *)
Example policy_iteration_const `{Funext} {X : Type} `{Finite X} {A : X -> Type}
  `{forall s, Finite (A s)} (t : forall s, A s -> Pmf X) (reward : forall s, A s -> X -> R)
  (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ : DecRule)
  (g : IsGreedy t reward γ (ltv t reward σ γ hγ0 hγ1) σ)
  : IsPolicyIteration t reward γ hγ0 hγ1 (fun _ => σ).
Proof. exact (fun _ => g). Qed.

(** At [k = 0] the bound of [policy_iteration_dist] is the distance of
    the first rule. *)
Example policy_iteration_dist_zero (γ d : R) : pow γ 0 * d = d.
Proof. change (pow γ 0) with 1. ring_paths. Qed.
