(** Theorem 1 with the iterates, for the optimal value. Value iteration
    from [0], [V_k = Tᵏ 0] for the Bellman optimality operator [T], is
    within [γᵏ B] of [V*] in the supremum distance, since [T] is a
    [γ]-contraction with fixed point [V*] and [‖V*‖ ≤ B]. For
    [0 < γ < 1], [k ≥ ln(B/ε)/ln(1/γ)] iterations make [γᵏ B ≤ ε]. On
    the event of [MDP/OptimalSampleBudget], value iteration on the
    plug-in model is then within [2ε] of the true [V*].

    Original, following Azar, Munos and Kappen, "Minimax PAC bounds on
    the sample complexity of reinforcement learning with a generative
    model", Machine Learning 91(3), 2013, read in the authors'
    manuscript hal-00831875v1: lemma 1 (p. 8, rendered) and the proof
    of theorem 1 (p. 15, rendered). Differences: the iterates are of
    the optimal value, not of the action values [Q_k], start from [0]
    in place of any [Q₀] in [[0, β]], and are value iteration only, not
    policy iteration; the bound is [γᵏ B] for rewards in [[-ρ, ρ]].

    Contents:
    1. Value iteration from zero
    2. The number of iterations
    3. The iterates on the plug-in model
    4. Examples

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs AbsTriangle Dist
  Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Ln.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Topology Require Import Contraction SupMetric.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence.
From Quince.MDP Require Import Pmf PmfExpectation BellmanOptimal OptimalPolicy
  PerformanceDifference SampleComplexity SampleBudgetLevel
  OptimalSampleBudget.
Local Open Scope hierarchy_scope.

(** * 1. Value iteration from zero *)

Section Iterates.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type} `{forall s, Finite (A s)}
    (inh : forall s, merely (A s)) (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1).

  Local Notation V := (opt_value inh t reward γ hγ0 hγ1).

  (** The [k]th iterate of the Bellman optimality operator from [0]. *)
  Definition value_iterate `{lem : ExcludedMiddle} `{ua : Univalence} (k : nat) : X -> R
    := nat_iter k (bellman_max_op inh t reward γ) (fun _ => 0).

  Context (ρ : R) (hρ0 : 0 ≤ ρ).

  Local Notation B := (ρ * / (1 - γ)).

  Lemma opt_value_abs_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      (hρ : forall s a y, Rabs (reward s a y) ≤ ρ) (s : X) : Rabs (V s) ≤ B.
  Proof.
    pose proof (greedy_merely inh t reward γ V) as g. strip_truncations. destruct g as [σ g].
    rewrite <- (greedy_ltv inh t reward γ hγ0 hγ1 σ g).
    exact (ltv_abs_bound t reward γ hγ0 hγ1 σ ρ hρ s).
  Qed.

  (** Lemma 1 for value iteration: [‖V_k - V*‖ ≤ γᵏ B]. *)
  Theorem value_iterate_dist `{lem : ExcludedMiddle} `{ua : Univalence}
      (hρ : forall s a y, Rabs (reward s a y) ≤ ρ)
      (k : nat) : sup_dist (value_iterate k) V ≤ pow γ k * B.
  Proof.
    pose proof (iscontraction_bellman_max_op inh t reward γ hγ0 hγ1).
    refine (Rle_trans _ _ _ (iter_fixed_dist sup_dist γ (bellman_max_op inh t reward γ)
                               (fun _ => 0) V (opt_value_fixed inh t reward γ hγ0 hγ1) k) _).
    apply (Rmult_le_compat_l _ _ _ (pow_le γ k hγ0)).
    assert (hB : 0 ≤ B).
    { apply Rmult_le_pos; [exact hρ0 |]. apply Rlt_le_incl, Rinv_pos.
      change (0 < 1 - γ); linarith. }
    apply (sup_dist_le _ _ _ hB). intros s. unfold Rdist.
    rewrite (ltac:(cring_paths) : 0 - V s = - V s), Rabs_Ropp.
    exact (opt_value_abs_bound hρ s).
  Qed.

End Iterates.

(** * 2. The number of iterations *)

(** [k ≥ ln(1/c)/ln(1/γ)] gives [γᵏ ≤ c]. *)
Lemma pow_le_of_count `{lem : ExcludedMiddle} `{ua : Univalence}
    (γ c : R) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hc : 0 < c) (k : nat)
  (hk : ln (/ c) * / ln (/ γ) ≤ INR k)
  : pow γ k ≤ c.
Proof.
  assert (hl : 0 < ln (/ γ)).
  { rewrite <- ln_1. apply (ln_increasing _ _ Rlt_0_1).
    rewrite (ltac:(cfield_paths; repeat split; positivity) : / γ = 1 + (1 - γ) / γ).
    pose proof (Rdiv_pos (1 - γ) γ ltac:(linarith) hγ0). linarith. }
  pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hl) hk) as h.
  rewrite (ltac:(cfield_paths; repeat split; positivity)
            : ln (/ c) * / ln (/ γ) * ln (/ γ) = ln (/ c)) in h.
  rewrite (ln_Rinv _ hc), (ln_Rinv _ hγ0) in h.
  rewrite <- (exp_ln _ (pow_lt γ k hγ0)), <- (exp_ln _ hc).
  apply exp_le. rewrite (ln_pow _ k hγ0).
  rewrite (ltac:(cring_paths) : INR k * - ln γ = - (INR k * ln γ)) in h. linarith.
Qed.

(** [k ≥ ln(B/ε)/ln(1/γ)] gives [γᵏ B ≤ ε] for [B = ρ/(1 - γ)]. *)
Lemma iterate_count_le `{lem : ExcludedMiddle} `{ua : Univalence}
    (γ ρ ε : R) (hγ : 0 < γ) (hγ1 : γ < 1) (hρ0 : 0 < ρ) (hε : 0 < ε)
  (k : nat) (hk : ln (ρ * / (1 - γ) / ε) * / ln (/ γ) ≤ INR k)
  : pow γ k * (ρ * / (1 - γ)) ≤ ε.
Proof.
  assert (h1γ : 0 < 1 - γ) by (change (0 < 1 - γ); linarith).
  set (B := ρ * / (1 - γ)) in *.
  assert (hB : 0 < B) by exact (Rmult_lt_0_compat _ _ hρ0 (Rinv_pos _ h1γ)).
  assert (hc : 0 < ε / B) by exact (Rdiv_pos _ _ hε hB).
  rewrite (ltac:(unfold B; cfield_paths; repeat split; apply Rlt_neq;
                 first [assumption | linarith])
            : B / ε = / (ε / B)) in hk.
  pose proof (pow_le_of_count γ (ε / B) hγ hγ1 hc k hk) as h.
  pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hB) h) as h'.
  rewrite (ltac:(unfold B; cfield_paths; repeat split; apply Rlt_neq;
                 first [assumption | linarith]) : ε / B * B = ε) in h'.
  exact h'.
Qed.

(** * 3. The iterates on the plug-in model *)

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section PluginIterates.

  Context {Ω : Type} `{IsSigmaAlgebra Ω} (P : (Ω -> HProp) -> R).

  Context {X : Type} `{Finite X} {A : X -> Type} `{forall s, Finite (A s)}
    (inh : forall s, merely (A s)) (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1).

  Context (n : nat) (Y : forall s, A s -> nat -> Ω -> X).

  Context (ρ : R) (hρ0 : 0 < ρ).

  Local Notation Vt := (opt_value inh t reward γ hγ0 hγ1).
  Local Notation N := (INR (S n)).
  Local Notation β := (/ (1 - γ)).
  Local Notation B := (ρ * / (1 - γ)).
  Local Notation level δ := (budget_level (A := A) δ).

  (** Theorem 1 for the optimal value: with probability at least
      [1 - δ], [k] steps of value iteration on the plug-in model are
      within [2ε] of [V*], once [N ≥ β³L], [N ≥ 100 ρ² β³ L / ε²] and
      [γᵏ B ≤ ε]. *)
  Theorem value_iterate_budget `{lem : ExcludedMiddle} `{ua : Univalence}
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
          * forall ω, E ω -> forall s,
              Rabs (value_iterate inh (plugin n Y ω) reward γ k s - Vt s) ≤ 2 * ε)%type }.
  Proof.
    destruct (opt_value_budget P inh t reward γ hγ0 hγ1 n Y ρ hρ0 hYm hYi hYe hρ δ ε hδ0 hδ1
                hε s0 hN hNε) as [E [[mE pE] hE]].
    refine (E; (mE, pE, _)). intros ω hω s.
    pose proof (hE ω hω s) as h2. set (u := plugin n Y ω) in *.
    pose proof (Rle_trans _ _ _ (coord_le_sup_dist _ _ s)
                  (value_iterate_dist inh u reward γ hγ0 hγ1 ρ (Rlt_le_incl _ _ hρ0) hρ k))
      as h1.
    unfold Rdist in h1.
    rewrite (ltac:(cring_paths)
              : value_iterate inh u reward γ k s - Vt s
                = (value_iterate inh u reward γ k s - opt_value inh u reward γ hγ0 hγ1 s)
                  + (opt_value inh u reward γ hγ0 hγ1 s - Vt s)).
    refine (Rle_trans _ _ _ (Rabs_triang _ _) _). linarith.
  Qed.

  (** With the count of iterations: for [0 < γ],
      [k ≥ ln(B/ε)/ln(1/γ)] gives [γᵏ B ≤ ε]. *)
  Corollary value_iterate_budget_count `{lem : ExcludedMiddle} `{ua : Univalence}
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
          * forall ω, E ω -> forall s,
              Rabs (value_iterate inh (plugin n Y ω) reward γ k s - Vt s) ≤ 2 * ε)%type }.
  Proof.
    refine (value_iterate_budget hYm hYi hYe hρ δ ε hδ0 hδ1 hε s0 hN hNε k _).
    exact (iterate_count_le γ ρ ε hγ hγ1 hρ0 hε k hk).
  Qed.

End PluginIterates.

(** * 4. Examples *)

(** No iterations leave the zero function. *)
Example value_iterate_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {X : Type} `{Finite X} {A : X -> Type}
  `{forall s, Finite (A s)} (inh : forall s, merely (A s)) (t : forall s, A s -> Pmf X)
  (reward : forall s, A s -> X -> R) (γ : R) (s : X)
  : value_iterate inh t reward γ 0 s = 0.
Proof. reflexivity. Qed.

(** One iteration is the best expected one-step reward. *)
Example value_iterate_one `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {X : Type} `{Finite X} {A : X -> Type}
  `{forall s, Finite (A s)} (inh : forall s, merely (A s)) (t : forall s, A s -> Pmf X)
  (reward : forall s, A s -> X -> R) (γ : R) (s : X)
  : value_iterate inh t reward γ 1 s = bellman_max_op inh t reward γ (fun _ => 0) s.
Proof. reflexivity. Qed.
