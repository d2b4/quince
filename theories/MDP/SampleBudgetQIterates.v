(** Theorem 1 in the action values. Q-value iteration from [0],
    [Q_k = T_Qᵏ 0] for the Bellman operator [T_Q] on Q-functions, is
    within [γᵏ B] of [Q*], since [‖Q*‖ ≤ B]. On the event of
    [MDP/OptimalSampleBudget] the pair deviations at [V*_t] are at most
    the radius [B √(2L/N)], at most [ε] by SampleBudgetLevel's
    [dev_radius_le], and [‖V*_u - V*_t‖ ≤ ε], so OptimalSimulation's
    [opt_q_close] puts the plug-in model's [Q*] within [2ε] of the true
    one. So [k] steps of Q-value iteration on the plug-in model are
    within [3ε] of the true [Q*] with probability at least [1 - δ].

    Original, following Azar, Munos and Kappen, "Minimax PAC bounds on
    the sample complexity of reinforcement learning with a generative
    model", Machine Learning 91(3), 2013, read in the authors'
    manuscript hal-00831875v1: theorem 1 (pp. 6–7), lemma 1 (p. 8,
    rendered) and the proof of theorem 1 (p. 15, rendered), which bounds
    [‖Q* - Q_k‖] by [‖Q* - Q̂*‖ + ‖Q̂* - Q_k‖]. Differences: [‖Q* - Q̂*‖]
    comes from the bound on the optimal value rather than from the
    paper's lemma 8 in the action values, at the cost of the constant
    3 for 1; the iterates start from [0] in place of any [Q₀] in
    [[0, β]], and are Q-value iteration only (policy iteration is
    MDP/SampleBudgetPolicyIteration, over [opt_q_budget]); the bound is
    [γᵏ B] for rewards in [[-ρ, ρ]].

    Contents:
    1. Q-value iteration from zero
    2. The iterates on the plug-in model
    3. Examples

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations Subsets CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs AbsTriangle Dist
  Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Ln.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Topology Require Import Contraction SupMetric.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence.
From Quince.MDP Require Import Pmf PmfExpectation BellmanOptimal QValues OptimalSimulation
  PluginMean OptimalTarget SampleComplexity OptimalSampleComplexity SampleBudgetLevel
  OptimalSampleBudget SampleBudgetIterates.
Local Open Scope hierarchy_scope.

(** * 1. Q-value iteration from zero *)

Section QIterates.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type} `{forall s, Finite (A s)}
    (inh : forall s, merely (A s)) (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1).

  Local Notation V := (opt_value inh t reward γ hγ0 hγ1).
  Local Notation Q := (opt_q inh t reward γ hγ0 hγ1).

  (** The [k]th iterate of the Bellman operator on Q-functions from [0]. *)
  Definition q_iterate `{lem : ExcludedMiddle} `{ua : Univalence} (k : nat) : {s : X & A s} -> R
    := nat_iter k (bellman_q inh t reward γ) (fun _ => 0).

  Context (ρ : R) (hρ0 : 0 ≤ ρ).

  Local Notation B := (ρ * / (1 - γ)).

  Lemma opt_q_abs_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      (hρ : forall s a y, Rabs (reward s a y) ≤ ρ) (sa : {s : X & A s}) : Rabs (Q sa) ≤ B.
  Proof.
    destruct sa as [s a]. rewrite opt_q_act_value. unfold act_value.
    refine (Rle_trans _ _ _ (Rabs_triang _ _) _).
    pose proof (pmf_expect_abs_bound (t s a) ρ _ (hρ s a)) as h1.
    pose proof (pmf_expect_abs_bound (t s a) B _
                  (opt_value_abs_bound inh t reward γ hγ0 hγ1 ρ hρ)) as h2.
    rewrite Rabs_mult, (Rabs_pos_eq _ hγ0).
    pose proof (Rmult_le_compat_l _ _ _ hγ0 h2) as h3.
    assert (h1γ : 0 < 1 - γ) by (change (0 < 1 - γ); linarith).
    assert (e : B = ρ + γ * B) by (cfield_paths; repeat split; positivity).
    linarith.
  Qed.

  (** Lemma 1 for Q-value iteration: [‖Q_k - Q*‖ ≤ γᵏ B]. *)
  Theorem q_iterate_dist `{lem : ExcludedMiddle} `{ua : Univalence}
      (hρ : forall s a y, Rabs (reward s a y) ≤ ρ)
      (k : nat) : sup_dist (q_iterate k) Q ≤ pow γ k * B.
  Proof.
    pose proof (iscontraction_bellman_q inh t reward γ hγ0 hγ1).
    refine (Rle_trans _ _ _ (iter_fixed_dist sup_dist γ (bellman_q inh t reward γ)
                               (fun _ => 0) Q (opt_q_fixed inh t reward γ hγ0 hγ1) k) _).
    apply (Rmult_le_compat_l _ _ _ (pow_le γ k hγ0)).
    assert (hB : 0 ≤ B).
    { apply Rmult_le_pos; [exact hρ0 |]. apply Rlt_le_incl, Rinv_pos.
      change (0 < 1 - γ); linarith. }
    apply (sup_dist_le _ _ _ hB). intros sa. unfold Rdist.
    rewrite (ltac:(cring_paths) : 0 - Q sa = - Q sa), Rabs_Ropp.
    exact (opt_q_abs_bound hρ sa).
  Qed.

End QIterates.

(** * 2. The iterates on the plug-in model *)

#[local] Existing Instance finite_pairs.
#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section PluginQIterates.

  Context {Ω : Type} `{IsSigmaAlgebra Ω} (P : (Ω -> HProp) -> R).

  Context {X : Type} `{Finite X} {A : X -> Type} `{forall s, Finite (A s)}
    (inh : forall s, merely (A s)) (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1).

  Context (n : nat) (Y : forall s, A s -> nat -> Ω -> X).

  Context (ρ : R) (hρ0 : 0 < ρ).

  Local Notation Vt := (opt_value inh t reward γ hγ0 hγ1).
  Local Notation Qt := (opt_q inh t reward γ hγ0 hγ1).
  Local Notation N := (INR (S n)).
  Local Notation β := (/ (1 - γ)).
  Local Notation B := (ρ * / (1 - γ)).
  Local Notation level δ := (budget_level (A := A) δ).
  Local Notation budget_event L
    := (opt_union_event inh t reward γ hγ0 hγ1 n Y ρ (var_slack γ n ρ L) L
          (sq_radius γ n ρ L) (dev_radius γ n ρ L)).

  (** Off the union, every pair deviation at [V*_t] is within the
      radius. *)
  Lemma pair_dev_off_budget `{lem : ExcludedMiddle} `{ua : Univalence}
      (L : R) (ω : Ω) (hω : ~ budget_event L ω) (x : X) (a : A x)
    : Rabs (pair_dev t (plugin n Y ω) reward γ Vt x a) ≤ dev_radius γ n ρ L.
  Proof.
    rewrite (pair_dev_plugin inh t reward γ hγ0 hγ1 n Y ω x a).
    destruct (Rle_lt_dec (dev_radius γ n ρ L)
                (Rabs (pair_mean_dev t n Y (opt_target inh t reward γ hγ0 hγ1 x a) x a ω)))
      as [l | l].
    - exact (Empty_rec (hω (tr (inr (tr (inr (tr ((x; a); l)))))))).
    - exact (Rlt_le_incl _ _ l).
  Qed.

  (** With probability at least [1 - δ], the plug-in model's [Q*] is
      within [2ε] of the true one. *)
  Theorem opt_q_budget `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (hYm : forall s a (g : X -> R) k, IsMeasurableMap (fun ω => g (Y s a k ω)))
      (hYi : forall s a (g : X -> R), IndependentRVSeq P (fun k ω => g (Y s a k ω)))
      (hYe : forall s a (g : X -> R) k,
           expectation P (fun ω => g (Y s a k ω)) = pmf_expect (t s a) g)
      (hρ : forall s a y, Rabs (reward s a y) ≤ ρ)
      (δ ε : R) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε) (s0 : X)
    (hN : β * β * β * level δ ≤ N)
    (hNε : 100 * (ρ * ρ) * (β * β * β) * level δ ≤ ε * ε * N)
    : { E : Ω -> HProp & (is_measurable E * (1 - δ ≤ P E)
          * forall ω, E ω -> forall s a,
              Rabs (opt_q inh (plugin n Y ω) reward γ hγ0 hγ1 (s; a) - Qt (s; a))
              ≤ 2 * ε)%type }.
  Proof.
    pose proof (Rlt_le_incl _ _ (budget_level_pos (pairs_pos inh s0) δ hδ0 hδ1)) as hL.
    refine (complement (budget_event (level δ)); (_, _, _)).
    - exact (measurable_compl _ (measurable_opt_union_event P inh t reward γ hγ0 hγ1 n Y hYm
                                   hYe ρ _ _ _ _)).
    - exact (prob_good_budget P inh t reward γ hγ0 hγ1 n Y ρ hρ0 hYm hYi hYe hρ δ hδ0 hδ1 s0).
    - intros ω hω s a.
      pose proof (opt_q_close inh t (plugin n Y ω) reward γ hγ0 hγ1 ε ε
                    (plugin_opt_value_eps inh t reward γ hγ0 hγ1 n Y ρ hρ0 hρ
                       _ ε hL hε hN hNε ω hω)
                    (fun x a => Rle_trans _ _ _ (pair_dev_off_budget _ ω hω x a)
                                  (dev_radius_le γ n ρ _ ε hγ0 hγ1 (Rlt_le_incl _ _ hρ0)
                                     hL hε hNε)) s a) as h.
      pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hε) (Rlt_le_incl _ _ hγ1)).
      linarith.
  Qed.

  (** Theorem 1: with probability at least [1 - δ], [k] steps of
      Q-value iteration on the plug-in model are within [3ε] of [Q*],
      once [N ≥ β³L], [N ≥ 100 ρ² β³ L / ε²] and [γᵏ B ≤ ε]. *)
  Theorem q_iterate_budget `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (hYm : forall s a (g : X -> R) k, IsMeasurableMap (fun ω => g (Y s a k ω)))
      (hYi : forall s a (g : X -> R), IndependentRVSeq P (fun k ω => g (Y s a k ω)))
      (hYe : forall s a (g : X -> R) k,
           expectation P (fun ω => g (Y s a k ω)) = pmf_expect (t s a) g)
      (hρ : forall s a y, Rabs (reward s a y) ≤ ρ)
      (δ ε : R) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε) (s0 : X)
    (hN : β * β * β * level δ ≤ N)
    (hNε : 100 * (ρ * ρ) * (β * β * β) * level δ ≤ ε * ε * N)
    (k : nat) (hk : pow γ k * B ≤ ε)
    : { E : Ω -> HProp & (is_measurable E * (1 - δ ≤ P E)
          * forall ω, E ω -> forall s a,
              Rabs (q_iterate inh (plugin n Y ω) reward γ k (s; a) - Qt (s; a)) ≤ 3 * ε)%type }.
  Proof.
    destruct (opt_q_budget hYm hYi hYe hρ δ ε hδ0 hδ1 hε s0 hN hNε) as [E [[mE pE] hE]].
    refine (E; (mE, pE, _)). intros ω hω s a.
    pose proof (hE ω hω s a) as h2. set (u := plugin n Y ω) in *.
    pose proof (Rle_trans _ _ _ (coord_le_sup_dist _ _ (s; a))
                  (q_iterate_dist inh u reward γ hγ0 hγ1 ρ (Rlt_le_incl _ _ hρ0) hρ k))
      as h1.
    unfold Rdist in h1.
    rewrite (ltac:(cring_paths)
              : q_iterate inh u reward γ k (s; a) - Qt (s; a)
                = (q_iterate inh u reward γ k (s; a) - opt_q inh u reward γ hγ0 hγ1 (s; a))
                  + (opt_q inh u reward γ hγ0 hγ1 (s; a) - Qt (s; a))).
    refine (Rle_trans _ _ _ (Rabs_triang _ _) _). linarith.
  Qed.

  (** With the count of iterations: for [0 < γ],
      [k ≥ ln(B/ε)/ln(1/γ)] gives [γᵏ B ≤ ε]. *)
  Corollary q_iterate_budget_count `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (hYm : forall s a (g : X -> R) k, IsMeasurableMap (fun ω => g (Y s a k ω)))
      (hYi : forall s a (g : X -> R), IndependentRVSeq P (fun k ω => g (Y s a k ω)))
      (hYe : forall s a (g : X -> R) k,
           expectation P (fun ω => g (Y s a k ω)) = pmf_expect (t s a) g)
      (hρ : forall s a y, Rabs (reward s a y) ≤ ρ)
      (δ ε : R) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε)
    (s0 : X) (hγ : 0 < γ)
    (hN : β * β * β * level δ ≤ N)
    (hNε : 100 * (ρ * ρ) * (β * β * β) * level δ ≤ ε * ε * N)
    (k : nat) (hk : ln (B / ε) * / ln (/ γ) ≤ INR k)
    : { E : Ω -> HProp & (is_measurable E * (1 - δ ≤ P E)
          * forall ω, E ω -> forall s a,
              Rabs (q_iterate inh (plugin n Y ω) reward γ k (s; a) - Qt (s; a)) ≤ 3 * ε)%type }.
  Proof.
    refine (q_iterate_budget hYm hYi hYe hρ δ ε hδ0 hδ1 hε s0 hN hNε k _).
    exact (iterate_count_le γ ρ ε hγ hγ1 hρ0 hε k hk).
  Qed.

End PluginQIterates.

(** * 3. Examples *)

(** No iterations leave the zero Q-function. *)
Example q_iterate_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {X : Type} `{Finite X} {A : X -> Type}
  `{forall s, Finite (A s)} (inh : forall s, merely (A s)) (t : forall s, A s -> Pmf X)
  (reward : forall s, A s -> X -> R) (γ : R) (s : X) (a : A s)
  : q_iterate inh t reward γ 0 (s; a) = 0.
Proof. reflexivity. Qed.

(** One iteration is the expected one-step reward of the pair. *)
Example q_iterate_one `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {X : Type} `{Finite X} {A : X -> Type}
  `{forall s, Finite (A s)} (inh : forall s, merely (A s)) (t : forall s, A s -> Pmf X)
  (reward : forall s, A s -> X -> R) (γ : R) (s : X) (a : A s)
  : q_iterate inh t reward γ 1 (s; a) = bellman_q inh t reward γ (fun _ => 0) (s; a).
Proof. reflexivity. Qed.
