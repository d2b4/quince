(** Theorem 1's parameters for the optimal value. In the setting of
    [MDP/OptimalSampleComplexity], at the level [L = ln(6M/δ)] and the
    radii of [MDP/SampleBudgetLevel], the union event has probability at
    most [δ]. Off it, when [β³L ≤ N], [|V*_u - V*_t| ≤ 10 ρ β^{3/2} √(L/N)]
    by [MDP/SampleBudgetBound], and so at most [ε] when also
    [100 ρ² β³ L ≤ ε² N]: with probability at least [1 - δ] the plug-in
    model's optimal value is [ε]-accurate.

    Original, following Azar, Munos and Kappen, "Minimax PAC bounds on
    the sample complexity of reinforcement learning with a generative
    model", Machine Learning 91(3), 2013, read in the authors'
    manuscript hal-00831875v1: lemma 8 (p. 14, rendered) and the proof
    of theorem 1 (p. 15, rendered). Differences: the condition
    [β³L ≤ N], which a budget for [ε ≤ ρ] implies, absorbs the paper's
    lower-order terms, and the bound is on the optimal values, not yet
    on the iterates [Q_k].

    Contents:
    1. The probability of the union
    2. The optimal value off the union

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations OrderedSquares Subsets CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Archimedean Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sqrt.
From Quince.Combinatorics Require Import FiniteTypes ClassCount.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence.
From Quince.MDP Require Import Pmf PmfExpectation BellmanOptimal SampleComplexity
  OptimalSampleComplexity SampleBudgetBound SampleBudgetLevel.
Local Open Scope hierarchy_scope.

(** * 1. The probability of the union *)

#[local] Existing Instance finite_pairs.
#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section OptimalSampleBudget.

  Context {Ω : Type} `{IsSigmaAlgebra Ω} (P : (Ω -> HProp) -> R).

  Context {X : Type} `{Finite X} {A : X -> Type} `{forall s, Finite (A s)}
    (inh : forall s, merely (A s)) (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1).

  Context (n : nat) (Y : forall s, A s -> nat -> Ω -> X).

  Context (ρ : R) (hρ0 : 0 < ρ).

  Local Notation Vt := (opt_value inh t reward γ hγ0 hγ1).
  Local Notation N := (INR (S n)).
  Local Notation β := (/ (1 - γ)).
  Local Notation level δ := (budget_level (A := A) δ).

  (** The union event of [MDP/OptimalSampleComplexity] at the radii of
      the level [L]. *)
  Local Notation budget_event L
    := (opt_union_event inh t reward γ hγ0 hγ1 n Y ρ (var_slack γ n ρ L) L
          (sq_radius γ n ρ L) (dev_radius γ n ρ L)).

  Lemma pairs_pos `{ua : Univalence} (s0 : X) : 0 < INR (fcard {x : X & A x}).
  Proof.
    pose proof (inh s0) as a0. strip_truncations.
    exact (INR_lt 0 _ (fcard_pos (s0; a0))).
  Qed.

  Theorem prob_budget_event `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (hYm : forall s a (g : X -> R) k, IsMeasurableMap (fun ω => g (Y s a k ω)))
      (hYi : forall s a (g : X -> R), IndependentRVSeq P (fun k ω => g (Y s a k ω)))
      (hYe : forall s a (g : X -> R) k,
           expectation P (fun ω => g (Y s a k ω)) = pmf_expect (t s a) g)
      (hρ : forall s a y, Rabs (reward s a y) ≤ ρ) (δ : R) (hδ0 : 0 < δ) (hδ1 : δ < 1) (s0 : X)
    : P (budget_event (level δ)) ≤ δ.
  Proof.
    pose proof (pairs_pos s0) as hM.
    pose proof (budget_level_pos hM δ hδ0 hδ1) as hL.
    destruct (radii_nonneg γ n ρ hγ1 hρ0 _ (Rlt_le_incl _ _ hL)) as [[h1 h2] h3].
    refine (Rle_trans _ _ _ (prob_opt_union_event P inh t reward γ hγ0 hγ1 n Y hYm hYi hYe
                               ρ hρ0 hρ _ _ _ _ (var_slack_pos γ n ρ hγ1 hρ0 _ hL)
                               (Rlt_le_incl _ _ hL) h1 h2) _).
    rewrite (sq_exponent_radius γ n ρ hγ1 hρ0 _ (Rlt_le_incl _ _ hL)),
      (hoeffding_exponent_radius γ n ρ hγ1 hρ0 _ (Rlt_le_incl _ _ hL)), (fsum_level hM δ hδ0).
    rewrite (ltac:(cfield_paths; apply Rlt_neq; change (0 < 3); linarith)
              : δ / 3 + (δ / 3 + δ / 3) = δ).
    exact (Rle_refl _).
  Qed.

  Corollary prob_good_budget `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (hYm : forall s a (g : X -> R) k, IsMeasurableMap (fun ω => g (Y s a k ω)))
      (hYi : forall s a (g : X -> R), IndependentRVSeq P (fun k ω => g (Y s a k ω)))
      (hYe : forall s a (g : X -> R) k,
           expectation P (fun ω => g (Y s a k ω)) = pmf_expect (t s a) g)
      (hρ : forall s a y, Rabs (reward s a y) ≤ ρ) (δ : R) (hδ0 : 0 < δ) (hδ1 : δ < 1) (s0 : X)
    : 1 - δ ≤ P (complement (budget_event (level δ))).
  Proof.
    rewrite (prob_compl P _ (measurable_opt_union_event P inh t reward γ hγ0 hγ1 n Y hYm hYe
                               ρ _ _ _ _)).
    pose proof (prob_budget_event hYm hYi hYe hρ δ hδ0 hδ1 s0). linarith.
  Qed.

  (** * 2. The optimal value off the union *)

  Theorem plugin_opt_value_level `{lem : ExcludedMiddle} `{ua : Univalence}
      (hρ : forall s a y, Rabs (reward s a y) ≤ ρ)
      (L : R) (hL : 0 ≤ L) (hN : β * β * β * L ≤ N) (ω : Ω)
    (hω : ~ budget_event L ω) (s : X)
    : Rabs (opt_value inh (plugin n Y ω) reward γ hγ0 hγ1 s - Vt s)
      ≤ 10 * ρ * (β * sqrt β) * sqrt (L / N).
  Proof.
    destruct (radii_nonneg γ n ρ hγ1 hρ0 _ hL) as [[h1 h2] h3].
    refine (Rle_trans _ _ _ (plugin_opt_value_bernstein inh t reward γ hγ0 hγ1 n Y ρ hρ0 hρ
                               _ L _ _ h3 hL ω hω s) _).
    exact (budget_bound_le γ ρ L N hγ0 hγ1 hρ0 hL (INR_S_pos n) hN).
  Qed.

  Theorem plugin_opt_value_eps `{lem : ExcludedMiddle} `{ua : Univalence}
      (hρ : forall s a y, Rabs (reward s a y) ≤ ρ) (L ε : R) (hL : 0 ≤ L) (hε : 0 < ε)
    (hN : β * β * β * L ≤ N) (hNε : 100 * (ρ * ρ) * (β * β * β) * L ≤ ε * ε * N)
    (ω : Ω) (hω : ~ budget_event L ω) (s : X)
    : Rabs (opt_value inh (plugin n Y ω) reward γ hγ0 hγ1 s - Vt s) ≤ ε.
  Proof.
    refine (Rle_trans _ _ _ (plugin_opt_value_level hρ L hL hN ω hω s) _).
    assert (h1γ : 0 < 1 - γ) by (change (0 < 1 - γ); linarith).
    pose proof (Rinv_pos _ h1γ) as hb. pose proof (INR_S_pos n) as hn.
    assert (hLN : 0 ≤ L / N) by exact (Rmult_le_pos _ _ hL (Rlt_le_incl _ _ (Rinv_pos _ hn))).
    pose proof (sqrt_pos β). pose proof (sqrt_pos (L / N)).
    apply le_of_square_le; [linarith |].
    rewrite (ltac:(cring_paths) : 10 * ρ * (β * sqrt β) * sqrt (L / N)
                                 * (10 * ρ * (β * sqrt β) * sqrt (L / N))
                                 = 100 * (ρ * ρ) * (β * β) * (sqrt β * sqrt β)
                                   * (sqrt (L / N) * sqrt (L / N))).
    rewrite (sqrt_sqrt _ (Rlt_le_incl _ _ hb)), (sqrt_sqrt _ hLN).
    pose proof (Rmult_le_compat_r (/ N) _ _ (Rlt_le_incl _ _ (Rinv_pos _ hn)) hNε) as h.
    rewrite (ltac:(cfield_paths; repeat split; positivity) : ε * ε * N * / N = ε * ε) in h.
    rewrite (ltac:(cring_paths) : 100 * (ρ * ρ) * (β * β) * β * (L / N)
                                 = 100 * (ρ * ρ) * (β * β * β) * L * / N).
    exact h.
  Qed.

  (** Theorem 1 for the optimal value: with probability at least
      [1 - δ], [‖V*_u - V*_t‖ ≤ ε] once [N ≥ β³L] and
      [N ≥ 100 ρ² β³ L / ε²], with [L = ln(6M/δ)]. *)
  Theorem opt_value_budget `{lem : ExcludedMiddle} `{ua : Univalence}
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
          * forall ω, E ω -> forall s,
              Rabs (opt_value inh (plugin n Y ω) reward γ hγ0 hγ1 s - Vt s) ≤ ε)%type }.
  Proof.
    pose proof (Rlt_le_incl _ _ (budget_level_pos (pairs_pos s0) δ hδ0 hδ1)) as hL.
    refine (complement (budget_event (level δ)); (_, _, _)).
    - exact (measurable_compl _ (measurable_opt_union_event P inh t reward γ hγ0 hγ1 n Y hYm
                                   hYe ρ _ _ _ _)).
    - exact (prob_good_budget hYm hYi hYe hρ δ hδ0 hδ1 s0).
    - intros ω hω s. exact (plugin_opt_value_eps hρ _ ε hL hε hN hNε ω hω s).
  Qed.

End OptimalSampleBudget.
