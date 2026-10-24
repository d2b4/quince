(** Theorem 2 of Azar, Munos and Kappen at its parameters, through a
    union over the rules. In the setting of [MDP/SampleComplexity], with
    [N = n + 1] draws at every pair, [M] state-action pairs, [K] pairs of
    a rule and a state-action pair, [β = 1/(1 - γ)] and [B = ρβ]: take
    [MDP/OptimalSampleBudget]'s radii at the level [L = ln(12M/δ)] and
    [MDP/RuleDevUnion]'s events at [√(2L'/N)] for the rules' level
    [L' = ln(4K/δ)]. The union of the two families has probability at
    most [δ], and off it, once [N ≥ β³L] and [N ≥ 8γ²β²L'], every rule
    [σ] greedy for the [m]th plug-in Q-value iterate has
    [‖V^σ - V*‖ ≤ 40ρβ^{3/2}√(L/N) + 12γᵐρβ²]: [MDP/RuleLossBound]'s
    lemma 14 with its factor [1/(1 - γβ√(2L'/N)) ≤ 2]. So with
    probability at least [1 - δ] the values and the Q-values of every
    such rule are within [2ε] of the optimum once also
    [100ρ²β³L ≤ (ε/4)²N] and [m ≥ ln(12ρβ²/ε)/ln(1/γ)]. Example: at
    [δ = 4K] the rules' level is [0].

    Original, following Azar, Munos and Kappen, "Minimax PAC bounds on
    the sample complexity of reinforcement learning with a generative
    model", Machine Learning 91(3), 2013, read in the authors'
    manuscript hal-00831875v1: theorem 2 (p. 7, rendered), a budget of
    order [β³N log(N/δ)/ε²] for [‖Q* - Q^{π_k}‖ ≤ ε] with probability
    [1 - δ] after [k] of order [log(β/ε)/log(1/γ)] iterations, for
    [ε < c'√(β/(γ|X|))], and the end of the proof of lemma 14 with the
    proof of theorem 2 (p. 18, rendered). Differences: the rules' union
    of [MDP/RuleDevUnion] in place of lemmas 12 and 13, so the second
    condition on [N] has [L'], of order [|X| log |A| + log(M/δ)], where
    the paper's condition (25) has [|X| log(N/δ)]; both conditions on
    [N] stay hypotheses, where the paper folds the second into the
    budget by its bound on [ε]; the bound is [2ε], in values and
    Q-values, with the constants the proof gives.

    Contents:
    1. Arithmetic
    2. The rules' level
    3. Theorem 2
    4. Examples

    Layer: MDP.
    Dependencies: RuleLossBound, RuleDevUnion, GreedyQLoss,
    SampleBudgetQIterates, SampleBudgetIterates, OptimalSampleBudget,
    SampleBudgetLevel, SampleBudgetBound, OptimalSampleComplexity,
    SampleComplexity, QValues, OptimalPolicy, BellmanOptimal, Mdp, Pmf,
    PmfExpectation;
    Probability ProbabilityMeasure, LebesgueExpectation, Independence;
    Measure SigmaAlgebra, MeasurableMap, Borel; Topology SupMetric;
    Analysis Exp, Ln, Sqrt; Combinatorics FiniteTypes, FiniteClosure,
    FiniteSum, FiniteSumRing, ClassCount; Numbers Linarith; Reals Axioms,
    Derived, Ring, Order, Inequalities, Archimedean, Abs, Dist, Pow; Hierarchy
    Operations, Notations, Orders, HPropLattice, Subsets; HoTT Basics,
    Types, Truncations, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice Subsets.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Archimedean Abs Dist Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Ln Sqrt.
From Quince.Combinatorics Require Import FiniteTypes FiniteClosure FiniteSum FiniteSumRing
  ClassCount.
From Quince.Topology Require Import SupMetric.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence.
From Quince.MDP Require Import Pmf PmfExpectation Mdp QValues BellmanOptimal OptimalPolicy SampleComplexity
  OptimalSampleComplexity SampleBudgetBound SampleBudgetLevel OptimalSampleBudget
  SampleBudgetIterates SampleBudgetQIterates GreedyQLoss RuleDevUnion RuleLossBound.
Local Open Scope hierarchy_scope.

(** * 1. Arithmetic *)

Lemma half_lt_one (δ : R) (hδ1 : δ < 1) : δ / 2 < 1.
Proof.
  pose proof (Rmult_lt_compat_r (/ 2) δ 1 (Rinv_pos _ Rlt_0_2) hδ1) as h.
  assert (e : / 2 + / 2 = 1) by (field_paths; apply Rlt_Req_neq'; exact Rlt_0_2).
  rewrite (ltac:(ring_paths) : 1 * / 2 = / (2 : R)) in h. pose proof (Rinv_pos _ Rlt_0_2).
  linarith.
Qed.

Section Arithmetic.

  Context (γ : R) (n : nat) (ρ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hρ0 : 0 < ρ).

  Local Notation N := (INR (S n)).
  Local Notation β := (/ (1 - γ)).

  (** The bound is affine in the target's error. *)
  Lemma var_dev_bound_shift (L e1 e2 g : R)
    : var_dev_bound γ n ρ L e1 (g + e2)
      = var_dev_bound γ n ρ L e1 e2 + sqrt (2 * L / N) * γ * g * β.
  Proof. unfold var_dev_bound. ring_paths. Qed.

  Lemma beta_ge_one : 1 ≤ β.
  Proof.
    clear hρ0.
    assert (h1γ : 0 < 1 - γ) by linarith.
    pose proof (Rinv_le_contravar (1 - γ) 1 h1γ ltac:(linarith)) as h.
    rewrite (ltac:(field_paths; exact (Rlt_Req_neq' _ Rlt_0_1)) : / 1 = 1) in h. exact h.
  Qed.

  (** Once [N ≥ β³L] the shift costs at most twice the error. *)
  Lemma shift_le (L g : R) (hL : 0 ≤ L) (hg : 0 ≤ g) (hN : β * β * β * L ≤ N)
    : sqrt (2 * L / N) * γ * g * β ≤ 2 * g.
  Proof.
    clear hρ0.
    pose proof (INR_S_pos n) as hn. pose proof beta_ge_one as hβ.
    assert (hβ0 : 0 ≤ β) by linarith.
    assert (hLN : 0 ≤ 2 * L / N).
    { apply Rmult_le_pos; [linarith | exact (Rlt_le_incl _ _ (Rinv_pos _ hn))]. }
    set (x := sqrt (2 * L / N) * β).
    assert (hx0 : 0 ≤ x) by exact (Rmult_le_pos _ _ (sqrt_pos _) hβ0).
    assert (hx : x ≤ 2).
    { apply le_of_sqr_le; [exact hx0 | linarith |].
      assert (e : x * x = 2 * (β * β * L * / N)).
      { unfold x.
        rewrite (ltac:(ring_paths) : sqrt (2 * L / N) * β * (sqrt (2 * L / N) * β)
                                     = sqrt (2 * L / N) * sqrt (2 * L / N) * (β * β)).
        rewrite (sqrt_sqrt _ hLN). ring_paths. }
      rewrite e.
      assert (h1 : β * β * L ≤ N).
      { assert (hbb : 0 ≤ β * β * L) by exact (Rmult_le_pos _ _ (Rmult_le_pos _ _ hβ0 hβ0) hL).
        pose proof (Rmult_le_compat_l _ _ _ hbb hβ) as h.
        rewrite (ltac:(ring_paths) : β * β * L * β = β * β * β * L),
          (ltac:(ring_paths) : β * β * L * 1 = β * β * L) in h.
        linarith. }
      pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ hn)) h1) as h2.
      rewrite (ltac:(field_paths; exact (Rlt_Req_neq' _ hn)) : N * / N = 1) in h2.
      linarith. }
    assert (ex : sqrt (2 * L / N) * γ * g * β = γ * (g * x)) by (unfold x; ring_paths).
    rewrite ex.
    pose proof (Rmult_le_compat_l _ _ _ hg hx) as h1.
    assert (h2 : 0 ≤ g * x) by exact (Rmult_le_pos _ _ hg hx0).
    pose proof (Rmult_le_compat_r _ _ _ h2 (Rlt_le_incl _ _ hγ1)) as h3.
    rewrite (ltac:(ring_paths) : 1 * (g * x) = g * x) in h3.
    rewrite (ltac:(ring_paths) : g * 2 = 2 * g) in h1.
    linarith.
  Qed.

  (** Once [N ≥ 8γ²β²L'] the factor of lemma 14 is at most [1/2]. *)
  Lemma rule_factor_le (L' : R) (hL' : 0 ≤ L') (hN : 8 * (γ * γ) * (β * β) * L' ≤ N)
    : γ * sqrt (2 * L' / N) * β ≤ / 2.
  Proof.
    clear hρ0.
    pose proof (INR_S_pos n) as hn. pose proof beta_ge_one as hβ.
    assert (hβ0 : 0 ≤ β) by linarith.
    assert (hLN : 0 ≤ 2 * L' / N).
    { apply Rmult_le_pos; [linarith | exact (Rlt_le_incl _ _ (Rinv_pos _ hn))]. }
    assert (h2 : 0 < / 2) by exact (Rinv_pos _ Rlt_0_2).
    apply le_of_sqr_le;
      [exact (Rmult_le_pos _ _ (Rmult_le_pos _ _ hγ0 (sqrt_pos _)) hβ0)
      | linarith |].
    rewrite (ltac:(ring_paths) : γ * sqrt (2 * L' / N) * β * (γ * sqrt (2 * L' / N) * β)
                                 = sqrt (2 * L' / N) * sqrt (2 * L' / N) * (γ * γ * (β * β))).
    rewrite (sqrt_sqrt _ hLN).
    pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ hn)) hN) as h.
    rewrite (ltac:(field_paths; exact (Rlt_Req_neq' _ hn)) : N * / N = 1) in h.
    assert (h1γ : 0 < 1 - γ) by linarith.
    rewrite (ltac:(field_paths; repeat split; apply Rlt_Req_neq';
                 first [exact hn | exact h1γ | exact Rlt_0_2 | exact Rlt_0_1 | change (0 < 2 * 2); linarith])
              : 2 * L' / N * (γ * γ * (β * β)) = / 4 * (8 * (γ * γ) * (β * β) * L' * / N)).
    rewrite (ltac:(field_paths; repeat split; apply Rlt_Req_neq';
                 first [exact hn | exact h1γ | exact Rlt_0_2 | exact Rlt_0_1 | change (0 < 2 * 2); linarith]) : / 2 * / 2 = / 4 * 1).
    apply Rmult_le_compat_l; [| exact h].
    apply Rlt_le_incl. apply Rinv_pos. change (0 < 4). linarith.
  Qed.

  Lemma half_factor_le (a κ : R) (ha : 0 ≤ a) (hκ : κ ≤ / 2) : a * / (1 - κ) ≤ 2 * a.
  Proof.
    clear hρ0 hγ0 hγ1.
    assert (h2 : 0 < / 2) by exact (Rinv_pos _ Rlt_0_2).
    assert (e2 : / 2 + / 2 = 1) by (field_paths; apply Rlt_Req_neq'; exact Rlt_0_2).
    pose proof (Rinv_le_contravar (/ 2) (1 - κ) h2 ltac:(linarith)) as h.
    rewrite (ltac:(field_paths; split; apply Rlt_Req_neq'; [exact Rlt_0_2 | exact Rlt_0_1]) : / / 2 = 2) in h.
    pose proof (Rmult_le_compat_l _ _ _ ha h) as h'.
    rewrite (ltac:(ring_paths) : a * 2 = 2 * a) in h'. exact h'.
  Qed.

  (** [4 · 10ρβ^{3/2}√(L/N) ≤ ε] once [100ρ²β³L ≤ (ε/4)²N]. *)
  Lemma loss_radius_le (L ε : R) (hL : 0 ≤ L) (hε : 0 < ε)
    (hNε : 100 * (ρ * ρ) * (β * β * β) * L ≤ ε / 4 * (ε / 4) * N)
    : 4 * (10 * ρ * (β * sqrt β) * sqrt (L / N)) ≤ ε.
  Proof.
    assert (h1γ : 0 < 1 - γ) by linarith.
    assert (h4 : 0 < (4 : R)) by (change (0 < 4); linarith).
    assert (hε4 : 0 < ε / 4) by exact (Rdiv_pos _ _ hε h4).
    pose proof (Rinv_pos _ h1γ) as hb. pose proof (INR_S_pos n) as hn.
    assert (hLN : 0 ≤ L / N) by exact (Rmult_le_pos _ _ hL (Rlt_le_incl _ _ (Rinv_pos _ hn))).
    pose proof (sqrt_pos β). pose proof (sqrt_pos (L / N)).
    assert (h : 10 * ρ * (β * sqrt β) * sqrt (L / N) ≤ ε / 4).
    { apply le_of_sqr_le; [repeat apply Rmult_le_pos; linarith | linarith |].
      rewrite (ltac:(ring_paths) : 10 * ρ * (β * sqrt β) * sqrt (L / N)
                                   * (10 * ρ * (β * sqrt β) * sqrt (L / N))
                                   = 100 * (ρ * ρ) * (β * β) * (sqrt β * sqrt β)
                                     * (sqrt (L / N) * sqrt (L / N))).
      rewrite (sqrt_sqrt _ (Rlt_le_incl _ _ hb)), (sqrt_sqrt _ hLN).
      pose proof (Rmult_le_compat_r (/ N) _ _ (Rlt_le_incl _ _ (Rinv_pos _ hn)) hNε) as h.
      assert (e : ε / 4 * (ε / 4) * N * / N = ε / 4 * (ε / 4)).
      { field_paths. repeat split; apply Rlt_Req_neq';
        first [exact hn | exact h4 | change (0 < 2 * 2); linarith]. }
      rewrite e in h.
      rewrite (ltac:(ring_paths) : 100 * (ρ * ρ) * (β * β) * β * (L / N)
                                   = 100 * (ρ * ρ) * (β * β * β) * L * / N).
      exact h. }
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ h4) h) as h'.
    assert (e4 : 4 * (ε / 4) = ε).
    { field_paths. repeat split; apply Rlt_Req_neq'; first [exact h4 | change (0 < 2 * 2); linarith]. }
    rewrite e4 in h'.
    exact h'.
  Qed.

End Arithmetic.

(** * 2. The rules' level *)

Section RuleLevel.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type} `{forall s, Finite (A s)}.

  #[local] Existing Instance OptimalSampleComplexity.finite_pairs.
  #[local] Instance finite_rules_level : Finite (DecRule (A := A)) := finite_forall A.

  Local Notation K := (INR (fcard (DecRule (A := A) * {x : X & A x}))).

  (** The level [L' = ln(4K/δ)] for [K] pairs of a rule and a
      state-action pair. *)
  Definition rule_level (δ : R) : R := ln (4 * K / δ).

  Context (hK : 0 < K).

  Lemma rule_level_pos (δ : R) (hδ0 : 0 < δ) (hδ1 : δ < 1) : 0 < rule_level δ.
  Proof.
    unfold rule_level. rewrite <- ln_1. apply ln_increasing; [exact Rlt_0_1 |].
    assert (h1 : 1 ≤ / δ).
    { pose proof (Rinv_le_contravar δ 1 hδ0 (Rlt_le_incl _ _ hδ1)) as h.
      rewrite (ltac:(field_paths; exact (Rlt_Req_neq' _ Rlt_0_1)) : / 1 = 1) in h. exact h. }
    assert (h4 : 4 ≤ 4 * K).
    { revert hK. generalize (fcard (DecRule (A := A) * {x : X & A x})) as m. intros [|m] hm.
      - change (0 < (0 : R)) in hm. linarith.
      - change (4 ≤ 4 * (1 + INR m)). pose proof (INR_nonneg m).
        rewrite (ltac:(ring_paths) : 4 * (1 + INR m) = 4 + 4 * INR m).
        pose proof (Rmult_le_pos 4 (INR m) ltac:(linarith) X0). linarith. }
    pose proof (Rmult_le_compat_l (4 * K) 1 (/ δ) ltac:(linarith) h1) as h.
    rewrite (ltac:(ring_paths) : 4 * K * 1 = 4 * K) in h. linarith.
  Qed.

  Lemma fsum_rule_level (δ : R) (hδ0 : 0 < δ)
    : fsum (fun _ : DecRule (A := A) * {x : X & A x} => 2 * exp (- rule_level δ)) = δ / 2.
  Proof.
    assert (hx : 0 < 4 * K / δ).
    { apply Rdiv_pos; [| exact hδ0]. apply Rmult_lt_0_compat; [change (0 < 4); linarith | exact hK]. }
    rewrite fsum_const, <- INR_of_nat. unfold rule_level.
    rewrite exp_Ropp, (exp_ln _ hx).
    field_paths. repeat split; apply Rlt_Req_neq';
      first [exact hδ0 | exact hK | exact Rlt_0_2 | change (0 < 2 * 2); linarith].
  Qed.

End RuleLevel.

(** * 3. Theorem 2 *)

#[local] Existing Instance OptimalSampleComplexity.finite_pairs.
#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section RuleSampleBudget.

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

  #[local] Instance finite_rules_budget : Finite (DecRule (A := A)) := finite_forall A.

  Local Notation Vt := (opt_value inh t reward γ hγ0 hγ1).
  Local Notation Q := (opt_q inh t reward γ hγ0 hγ1).
  Local Notation Lt σ := (ltv t reward σ γ hγ0 hγ1).
  Local Notation N := (INR (S n)).
  Local Notation β := (/ (1 - γ)).
  Local Notation B := (ρ * / (1 - γ)).
  Local Notation level δ := (budget_level (A := A) (δ / 2)).
  Local Notation rlevel δ := (rule_level (A := A) δ).

  (** The two families: (b3a)'s at the level [ln(12M/δ)] and the rules'
      at [√(2L'/N)]. *)
  Definition rule_budget_event (δ : R) : Ω -> HProp
    := rule_loss_event inh t reward γ hγ0 hγ1 n Y ρ (var_slack γ n ρ (level δ)) (level δ)
         (sq_radius γ n ρ (level δ)) (dev_radius γ n ρ (level δ)) (sqrt (2 * rlevel δ / N)).

  Lemma rules_pos (s0 : X) : 0 < INR (fcard (DecRule (A := A) * {x : X & A x})).
  Proof.
    pose proof (inh s0) as a0.
    pose proof (greedy_merely inh t reward γ Vt) as g.
    strip_truncations. destruct g as [σ _].
    exact (INR_lt 0 _ (fcard_pos (σ, (s0; a0)))).
  Qed.

  Lemma measurable_rule_budget_event (δ : R) : is_measurable (rule_budget_event δ).
  Proof.
    exact (measurable_join _ _
             (measurable_opt_union_event P inh t reward γ hγ0 hγ1 n Y hYm hYe ρ _ _ _ _)
             (measurable_rules_bad_event P inh t reward γ hγ0 hγ1 n Y hYm hYe _)).
  Qed.

  Theorem prob_rule_budget_event (δ : R) (hδ0 : 0 < δ) (hδ1 : δ < 1) (s0 : X)
    : P (rule_budget_event δ) ≤ δ.
  Proof.
    assert (h2 : 0 < δ / 2) by exact (Rdiv_pos _ _ hδ0 Rlt_0_2).
    pose proof (half_lt_one δ hδ1) as h2'.
    pose proof (rule_level_pos (rules_pos s0) δ hδ0 hδ1) as hL'.
    refine (Rle_trans _ _ _
              (prob_join_le P _ _
                 (measurable_opt_union_event P inh t reward γ hγ0 hγ1 n Y hYm hYe ρ _ _ _ _)
                 (measurable_rules_bad_event P inh t reward γ hγ0 hγ1 n Y hYm hYe _)) _).
    pose proof (prob_budget_event P inh t reward γ hγ0 hγ1 n Y hYm hYi hYe ρ hρ0 hρ
                  (δ / 2) h2 h2' s0) as h1.
    pose proof (prob_rules_bad_event_level P inh t reward γ hγ0 hγ1 n Y hYm hYi hYe
                  (rlevel δ) (Rlt_le_incl _ _ hL')) as hr.
    rewrite (fsum_rule_level (rules_pos s0) δ hδ0) in hr.
    assert (e : δ / 2 + δ / 2 = δ) by (field_paths; apply Rlt_Req_neq'; exact Rlt_0_2).
    linarith.
  Qed.

  Section OffEvent.

    Context (δ : R) (hδ0 : 0 < δ) (hδ1 : δ < 1) (s0 : X)
      (hN : β * β * β * level δ ≤ N) (hNr : 8 * (γ * γ) * (β * β) * rlevel δ ≤ N)
      (ω : Ω) (hω : ~ rule_budget_event δ ω).

    (** Lemma 14 at the parameters. *)
    Theorem greedy_iterate_level (m : nat) (σ : DecRule)
      (gσ : IsGreedyQ (q_iterate inh (plugin n Y ω) reward γ m) σ)
      : sup_dist (Lt σ) Vt
        ≤ 4 * (10 * ρ * (β * sqrt β) * sqrt (level δ / N)) + 12 * (pow γ m * ρ * (β * β)).
    Proof.
      assert (h2 : 0 < δ / 2) by exact (Rdiv_pos _ _ hδ0 Rlt_0_2).
      pose proof (half_lt_one δ hδ1) as h2'.
      pose proof (budget_level_pos (pairs_pos inh s0) (δ / 2) h2 h2') as hL.
      pose proof (rule_level_pos (rules_pos s0) δ hδ0 hδ1) as hL'.
      set (L := level δ) in *. set (L' := rlevel δ) in *.
      destruct (radii_nonneg γ n ρ hγ1 hρ0 _ (Rlt_le_incl _ _ hL)) as [[hr1 hr2] hr3].
      assert (h1γ : 0 < 1 - γ) by linarith.
      pose proof (Rinv_pos _ h1γ) as hb.
      assert (hκ : γ * sqrt (2 * L' / N) * β ≤ / 2)
        by exact (rule_factor_le γ n hγ0 hγ1 L' (Rlt_le_incl _ _ hL') hNr).
      assert (hκ1 : γ * sqrt (2 * L' / N) * β < 1).
      { assert (e : / 2 + / 2 = 1) by (field_paths; apply Rlt_Req_neq'; exact Rlt_0_2).
        pose proof (Rinv_pos _ Rlt_0_2). linarith. }
      (** Passing [hω] to the lemma directly does not finish; [exact] converts it. *)
      assert (hω' : ~ rule_loss_event inh t reward γ hγ0 hγ1 n Y ρ (var_slack γ n ρ L) L
                      (sq_radius γ n ρ L) (dev_radius γ n ρ L) (sqrt (2 * L' / N)) ω)
        by exact hω.
      pose proof (q_iterate_rule_loss inh t reward γ hγ0 hγ1 n Y ρ hρ0 hρ (var_slack γ n ρ L) L
                    (sq_radius γ n ρ L) (dev_radius γ n ρ L) (sqrt (2 * L' / N))
                    hr3 (Rlt_le_incl _ _ hL) hr2 (sqrt_pos _) hκ1 ω hω' m σ gσ) as h.
      set (g := 2 * (pow γ m * B) * / (1 - γ)) in h.
      assert (hg0 : 0 ≤ g).
      { unfold g. apply Rmult_le_pos; [| exact (Rlt_le_incl _ _ hb)].
        apply Rmult_le_pos; [linarith |].
        exact (Rmult_le_pos _ _ (pow_le γ m hγ0)
                 (Rmult_le_pos _ _ (Rlt_le_incl _ _ hρ0) (Rlt_le_incl _ _ hb))). }
      rewrite var_dev_bound_shift in h.
      set (c0 := var_dev_bound γ n ρ L (sq_radius γ n ρ L + 2 * B * dev_radius γ n ρ L
                                        + var_slack γ n ρ L) (dev_radius γ n ρ L * / (1 - γ)))
        in h.
      assert (hc0 : c0 ≤ 10 * ρ * (β * sqrt β) * sqrt (L / N))
        by exact (budget_bound_le γ ρ L N hγ0 hγ1 hρ0 (Rlt_le_incl _ _ hL) (INR_S_pos n) hN).
      assert (hc00 : 0 ≤ c0)
        by exact (var_dev_bound_nonneg γ hγ0 hγ1 n ρ hρ0 L _ _ (Rlt_le_incl _ _ hL)
                    (Rmult_le_pos _ _ hr2 (Rlt_le_incl _ _ hb))).
      pose proof (shift_le γ n hγ0 hγ1 L g (Rlt_le_incl _ _ hL) hg0 hN) as hs.
      assert (hs0 : 0 ≤ sqrt (2 * L / N) * γ * g * β)
        by exact (Rmult_le_pos _ _ (Rmult_le_pos _ _ (Rmult_le_pos _ _ (sqrt_pos _) hγ0) hg0)
                    (Rlt_le_incl _ _ hb)).
      pose proof (half_factor_le (c0 + sqrt (2 * L / N) * γ * g * β + g + c0)
                    (γ * sqrt (2 * L' / N) * / (1 - γ)) ltac:(linarith) hκ) as hf.
      assert (eg : g = 2 * (pow γ m * ρ * (β * β))) by (unfold g; ring_paths).
      clear hω hω'.
      linarith.
    Qed.

  End OffEvent.

  (** Theorem 2: with probability at least [1 - δ], the values and the
      Q-values of every rule greedy for the [m]th plug-in iterate within
      [2ε] of the optimum. *)
  Theorem greedy_iterate_budget (δ ε : R) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε) (s0 : X)
    (hN : β * β * β * level δ ≤ N) (hNr : 8 * (γ * γ) * (β * β) * rlevel δ ≤ N)
    (hNε : 100 * (ρ * ρ) * (β * β * β) * level δ ≤ ε / 4 * (ε / 4) * N)
    : { E : Ω -> HProp & (is_measurable E * (1 - δ ≤ P E)
          * forall ω, E ω -> forall (m : nat) (σ : DecRule),
              IsGreedyQ (q_iterate inh (plugin n Y ω) reward γ m) σ ->
              12 * (pow γ m * ρ * (β * β)) ≤ ε ->
              (sup_dist (Lt σ) Vt ≤ 2 * ε)
              * (forall s a, Rabs (qvalue t reward γ hγ0 hγ1 σ s a - Q (s; a)) ≤ 2 * ε))%type }.
  Proof.
    refine (complement (rule_budget_event δ); (_, _, _)).
    - exact (measurable_compl _ (measurable_rule_budget_event δ)).
    - rewrite (prob_compl P _ (measurable_rule_budget_event δ)).
      pose proof (prob_rule_budget_event δ hδ0 hδ1 s0). linarith.
    - intros ω hω m σ gσ hm.
      assert (h2 : 0 < δ / 2) by exact (Rdiv_pos _ _ hδ0 Rlt_0_2).
      assert (hL : 0 ≤ level δ)
        by exact (Rlt_le_incl _ _ (budget_level_pos (pairs_pos inh s0) (δ / 2) h2
                                     (half_lt_one δ hδ1))).
      pose proof (greedy_iterate_level δ hδ0 hδ1 s0 hN hNr ω hω m σ gσ) as h.
      pose proof (loss_radius_le γ n ρ hγ0 hγ1 hρ0 (level δ) ε hL hε hNε) as hr.
      assert (hd : sup_dist (Lt σ) Vt ≤ 2 * ε) by linarith.
      refine (hd, _). intros s a.
      rewrite opt_q_act_value. unfold qvalue.
      refine (Rle_trans _ _ _ (act_value_dist t reward γ hγ0 _ _ s a) _).
      pose proof (Rmult_le_compat_l _ _ _ hγ0 hd) as h1.
      pose proof (sup_dist_nonneg (Lt σ) Vt) as h0.
      pose proof (Rmult_le_compat_r _ _ _ (ltac:(linarith) : 0 ≤ 2 * ε) (Rlt_le_incl _ _ hγ1))
        as h3.
      rewrite (ltac:(ring_paths) : 1 * (2 * ε) = 2 * ε) in h3.
      linarith.
  Qed.

  (** With the number of iterations: [m ≥ ln(12ρβ²/ε)/ln(1/γ)]. *)
  Corollary greedy_iterate_budget_count (δ ε : R) (hγ : 0 < γ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε : 0 < ε) (s0 : X)
    (hN : β * β * β * level δ ≤ N) (hNr : 8 * (γ * γ) * (β * β) * rlevel δ ≤ N)
    (hNε : 100 * (ρ * ρ) * (β * β * β) * level δ ≤ ε / 4 * (ε / 4) * N)
    : { E : Ω -> HProp & (is_measurable E * (1 - δ ≤ P E)
          * forall ω, E ω -> forall (m : nat) (σ : DecRule),
              IsGreedyQ (q_iterate inh (plugin n Y ω) reward γ m) σ ->
              ln (12 * ρ * (β * β) / ε) * / ln (/ γ) ≤ INR m ->
              (sup_dist (Lt σ) Vt ≤ 2 * ε)
              * (forall s a, Rabs (qvalue t reward γ hγ0 hγ1 σ s a - Q (s; a)) ≤ 2 * ε))%type }.
  Proof.
    destruct (greedy_iterate_budget δ ε hδ0 hδ1 hε s0 hN hNr hNε) as [E [[mE pE] hE]].
    refine (E; (mE, pE, _)). intros ω e m σ gσ hm.
    apply (hE ω e m σ gσ).
    assert (h1γ : 0 < 1 - γ) by linarith.
    pose proof (Rinv_pos _ h1γ) as hb.
    assert (hc : 0 < 12 * ρ * (β * β)).
    { apply Rmult_lt_0_compat; [| exact (Rmult_lt_0_compat _ _ hb hb)].
      apply Rmult_lt_0_compat; [change (0 < 12); linarith | exact hρ0]. }
    assert (hq : 0 < ε * / (12 * ρ * (β * β))) by exact (Rmult_lt_0_compat _ _ hε (Rinv_pos _ hc)).
    assert (ei : / (ε * / (12 * ρ * (β * β))) = 12 * ρ * (β * β) / ε).
    { field_paths. repeat split; apply Rlt_Req_neq';
        first [exact hε | exact h1γ | exact hρ0 | change (0 < 2 * (2 * 3)); linarith]. }
    rewrite <- ei in hm.
    pose proof (pow_le_of_count γ _ hγ hγ1 hq m hm) as hp.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hc) hp) as h.
    assert (e12 : 12 * ρ * (β * β) * (ε * / (12 * ρ * (β * β))) = ε).
    { field_paths. repeat split; apply Rlt_Req_neq';
        first [exact hε | exact h1γ | exact hρ0 | change (0 < 2 * (2 * 3)); linarith]. }
    rewrite e12 in h.
    rewrite (ltac:(ring_paths) : 12 * (pow γ m * ρ * (β * β)) = 12 * ρ * (β * β) * pow γ m).
    exact h.
  Qed.

End RuleSampleBudget.

(** * 4. Examples *)

(** At [δ = 4K] the rules' level is [ln 1 = 0]. *)
Example rule_level_at `{Funext} {X : Type} `{Finite X} {A : X -> Type} `{forall s, Finite (A s)}
  (hK : 0 < INR (fcard (DecRule (A := A) * {x : X & A x})))
  : rule_level (A := A) (4 * INR (fcard (DecRule (A := A) * {x : X & A x}))) = 0.
Proof.
  unfold rule_level.
  rewrite (ltac:(field_paths; split; apply Rlt_Req_neq';
                 first [exact hK | change (0 < 2 * 2); linarith])
            : 4 * INR (fcard (DecRule (A := A) * {x : X & A x}))
              / (4 * INR (fcard (DecRule (A := A) * {x : X & A x}))) = 1).
  exact ln_1.
Qed.
