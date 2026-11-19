(** Parameters for theorem 2 of Azar, Munos and Kappen. In the
    setting of [MDP/SampleComplexity], with [N = n + 1] draws at every
    pair and [β = 1/(1 - γ)]: [MDP/RuleLossBound]'s [var_dev_bound] is
    affine in the target's error, and once [N ≥ β³L] the shift costs at
    most twice the error; once [N ≥ 8γ²β²L'] lemma 14's factor
    [γβ√(2L'/N)] is at most [1/2], so dividing by one minus it at most
    doubles; and [4 · 10ρβ^{3/2}√(L/N) ≤ ε] once
    [100ρ²β³L ≤ (ε/4)²N]. The rules' level is [L' = ln(4K/δ)] for [K]
    pairs of a rule and a state-action pair: positive for [0 < δ < 1],
    and [K] terms [2 exp(-L')] sum to [δ/2]. [MDP/RuleSampleBudget]
    gives theorem 2 from these. Example: at [δ = 4K] the rules' level
    is [0].
    Original, following Azar, Munos and Kappen, "Minimax PAC bounds on
    the sample complexity of reinforcement learning with a generative
    model", Machine Learning 91(3), 2013, read in the authors'
    manuscript hal-00831875v1: the end of the proof of lemma 14 with
    the proof of theorem 2 (p. 18, rendered). Differences: the paper's
    condition (25) is [n ≥ 8γ²β²|X| log(4N/δ)], from Weissman et al.'s
    bound (lemma 12); here [L' = ln(4K/δ)] counts the rules, as
    MDP/RuleDevUnion's events do; the paper's [ε ≤ c√(β/(γ|X|))], which
    reconciles (25) with its budget, is not assumed, so both conditions
    on [N] stay; and the factors [2] and [(ε/4)²] are this file's.
    Split from
    MDP/RuleSampleBudget on 2026-10-29 (fix of S15-12), statements
    unchanged.

    Contents:
    1. Arithmetic
    2. The rules' level
    3. Examples

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Notations OrderedSquares CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Ln Sqrt.
From Quince.Combinatorics Require Import FiniteTypes FiniteSum FiniteSumRing.
From Quince.MDP Require Import Mdp OptimalSampleComplexity RuleLossBound.
Local Open Scope hierarchy_scope.

(** * 1. Arithmetic *)

Lemma half_lt_one `{lem : ExcludedMiddle} `{ua : Univalence} (δ : R) (hδ1 : δ < 1) : δ / 2 < 1.
Proof.
  pose proof (Rmult_lt_compat_r (/ 2) δ 1 (Rinv_pos _ Rlt_0_2) hδ1) as h.
  assert (e : / 2 + / 2 = 1) by (cfield_paths; apply Rlt_neq; exact Rlt_0_2).
  rewrite (ltac:(cring_paths) : 1 * / 2 = / (2 : R)) in h. pose proof (Rinv_pos _ Rlt_0_2).
  linarith.
Qed.

Section Arithmetic.

  Context (γ : R) (n : nat) (ρ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hρ0 : 0 < ρ).

  Local Notation N := (INR (S n)).
  Local Notation β := (/ (1 - γ)).

  (** The bound is affine in the target's error. *)
  Lemma var_dev_bound_shift `{lem : ExcludedMiddle} `{ua : Univalence} (L e1 e2 g : R)
    : var_dev_bound γ n ρ L e1 (g + e2)
      = var_dev_bound γ n ρ L e1 e2 + sqrt (2 * L / N) * γ * g * β.
  Proof. unfold var_dev_bound. cring_paths. Qed.

  Lemma beta_ge_one `{lem : ExcludedMiddle} `{ua : Univalence} : 1 ≤ β.
  Proof.
    clear hρ0.
    assert (h1γ : 0 < 1 - γ) by linarith.
    pose proof (Rinv_le_contravar (1 - γ) 1 h1γ ltac:(linarith)) as h.
    rewrite (ltac:(cfield_paths; repeat split; positivity) : / 1 = 1) in h. exact h.
  Qed.

  (** Once [N ≥ β³L] the shift costs at most twice the error. *)
  Lemma shift_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (L g : R) (hL : 0 ≤ L) (hg : 0 ≤ g) (hN : β * β * β * L ≤ N)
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
    { apply le_of_square_le; [linarith |].
      assert (e : x * x = 2 * (β * β * L * / N)).
      { unfold x.
        rewrite (ltac:(cring_paths) : sqrt (2 * L / N) * β * (sqrt (2 * L / N) * β)
                                     = sqrt (2 * L / N) * sqrt (2 * L / N) * (β * β)).
        rewrite (sqrt_sqrt _ hLN). cring_paths. }
      rewrite e.
      assert (h1 : β * β * L ≤ N).
      { assert (hbb : 0 ≤ β * β * L) by exact (Rmult_le_pos _ _ (Rmult_le_pos _ _ hβ0 hβ0) hL).
        pose proof (Rmult_le_compat_l _ _ _ hbb hβ) as h.
        rewrite (ltac:(cring_paths) : β * β * L * β = β * β * β * L),
          (ltac:(cring_paths) : β * β * L * 1 = β * β * L) in h.
        linarith. }
      pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ hn)) h1) as h2.
      rewrite (ltac:(cfield_paths; repeat split; positivity) : N * / N = 1) in h2.
      linarith. }
    assert (ex : sqrt (2 * L / N) * γ * g * β = γ * (g * x)) by (unfold x; cring_paths).
    rewrite ex.
    pose proof (Rmult_le_compat_l _ _ _ hg hx) as h1.
    assert (h2 : 0 ≤ g * x) by exact (Rmult_le_pos _ _ hg hx0).
    pose proof (Rmult_le_compat_r _ _ _ h2 (Rlt_le_incl _ _ hγ1)) as h3.
    rewrite (ltac:(cring_paths) : 1 * (g * x) = g * x) in h3.
    rewrite (ltac:(cring_paths) : g * 2 = 2 * g) in h1.
    linarith.
  Qed.

  (** Once [N ≥ 8γ²β²L'] the factor of lemma 14 is at most [1/2]. *)
  Lemma rule_factor_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (L' : R) (hL' : 0 ≤ L') (hN : 8 * (γ * γ) * (β * β) * L' ≤ N)
    : γ * sqrt (2 * L' / N) * β ≤ / 2.
  Proof.
    clear hρ0.
    pose proof (INR_S_pos n) as hn. pose proof beta_ge_one as hβ.
    assert (hβ0 : 0 ≤ β) by linarith.
    assert (hLN : 0 ≤ 2 * L' / N).
    { apply Rmult_le_pos; [linarith | exact (Rlt_le_incl _ _ (Rinv_pos _ hn))]. }
    assert (h2 : 0 < / 2) by exact (Rinv_pos _ Rlt_0_2).
    apply le_of_square_le; [linarith |].
    rewrite (ltac:(cring_paths) : γ * sqrt (2 * L' / N) * β * (γ * sqrt (2 * L' / N) * β)
                                 = sqrt (2 * L' / N) * sqrt (2 * L' / N) * (γ * γ * (β * β))).
    rewrite (sqrt_sqrt _ hLN).
    pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ hn)) hN) as h.
    rewrite (ltac:(cfield_paths; repeat split; positivity) : N * / N = 1) in h.
    assert (h1γ : 0 < 1 - γ) by linarith.
    rewrite (ltac:(cfield_paths; repeat split; apply Rlt_neq;
                 first [assumption | linarith])
              : 2 * L' / N * (γ * γ * (β * β)) = / 4 * (8 * (γ * γ) * (β * β) * L' * / N)).
    rewrite (ltac:(cfield_paths; repeat split; apply Rlt_neq;
                 first [assumption | linarith]) : / 2 * / 2 = / 4 * 1).
    apply Rmult_le_compat_l; [| exact h].
    apply Rlt_le_incl. apply Rinv_pos. change (0 < 4). linarith.
  Qed.

  Lemma half_factor_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (a κ : R) (ha : 0 ≤ a) (hκ : κ ≤ / 2) : a * / (1 - κ) ≤ 2 * a.
  Proof.
    clear hρ0 hγ0 hγ1.
    assert (h2 : 0 < / 2) by exact (Rinv_pos _ Rlt_0_2).
    assert (e2 : / 2 + / 2 = 1) by (cfield_paths; apply Rlt_neq; exact Rlt_0_2).
    pose proof (Rinv_le_contravar (/ 2) (1 - κ) h2 ltac:(linarith)) as h.
    rewrite (ltac:(cfield_paths; repeat split; apply Rlt_neq; first [assumption | linarith]) : / / 2 = 2) in h.
    pose proof (Rmult_le_compat_l _ _ _ ha h) as h'.
    rewrite (ltac:(cring_paths) : a * 2 = 2 * a) in h'. exact h'.
  Qed.

  (** [4 · 10ρβ^{3/2}√(L/N) ≤ ε] once [100ρ²β³L ≤ (ε/4)²N]. *)
  Lemma loss_radius_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (L ε : R) (hL : 0 ≤ L) (hε : 0 < ε)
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
    { apply le_of_square_le; [linarith |].
      rewrite (ltac:(cring_paths) : 10 * ρ * (β * sqrt β) * sqrt (L / N)
                                   * (10 * ρ * (β * sqrt β) * sqrt (L / N))
                                   = 100 * (ρ * ρ) * (β * β) * (sqrt β * sqrt β)
                                     * (sqrt (L / N) * sqrt (L / N))).
      rewrite (sqrt_sqrt _ (Rlt_le_incl _ _ hb)), (sqrt_sqrt _ hLN).
      pose proof (Rmult_le_compat_r (/ N) _ _ (Rlt_le_incl _ _ (Rinv_pos _ hn)) hNε) as h.
      assert (e : ε / 4 * (ε / 4) * N * / N = ε / 4 * (ε / 4)).
      { cfield_paths. repeat split; apply Rlt_neq;
        first [assumption | linarith]. }
      rewrite e in h.
      rewrite (ltac:(cring_paths) : 100 * (ρ * ρ) * (β * β) * β * (L / N)
                                   = 100 * (ρ * ρ) * (β * β * β) * L * / N).
      exact h. }
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ h4) h) as h'.
    assert (e4 : 4 * (ε / 4) = ε).
    { cfield_paths. repeat split; apply Rlt_neq; first [assumption | linarith]. }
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
  Definition rule_level `{lem : ExcludedMiddle} `{ua : Univalence} (δ : R) : R := ln (4 * K / δ).

  Context (hK : 0 < K).

  Lemma rule_level_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      (δ : R) (hδ0 : 0 < δ) (hδ1 : δ < 1) : 0 < rule_level δ.
  Proof.
    unfold rule_level. rewrite <- ln_1. apply ln_increasing; [exact Rlt_0_1 |].
    assert (h1 : 1 ≤ / δ).
    { pose proof (Rinv_le_contravar δ 1 hδ0 (Rlt_le_incl _ _ hδ1)) as h.
      rewrite (ltac:(cfield_paths; repeat split; positivity) : / 1 = 1) in h. exact h. }
    assert (h4 : 4 ≤ 4 * K).
    { revert hK. generalize (fcard (DecRule (A := A) * {x : X & A x})) as m. intros [|m] hm.
      - change (0 < (0 : R)) in hm. linarith.
      - change (4 ≤ 4 * (1 + INR m)). pose proof (INR_nonneg m).
        rewrite (ltac:(cring_paths) : 4 * (1 + INR m) = 4 + 4 * INR m).
        pose proof (Rmult_le_pos 4 (INR m) ltac:(linarith) X0). linarith. }
    pose proof (Rmult_le_compat_l (4 * K) 1 (/ δ) ltac:(linarith) h1) as h.
    rewrite (ltac:(cring_paths) : 4 * K * 1 = 4 * K) in h. linarith.
  Qed.

  Lemma fsum_rule_level `{lem : ExcludedMiddle} `{ua : Univalence} (δ : R) (hδ0 : 0 < δ)
    : fsum (fun _ : DecRule (A := A) * {x : X & A x} => 2 * exp (- rule_level δ)) = δ / 2.
  Proof.
    assert (hx : 0 < 4 * K / δ).
    { apply Rdiv_pos; [| exact hδ0]. apply Rmult_lt_0_compat; [change (0 < 4); linarith | exact hK]. }
    rewrite fsum_const, <- INR_of_nat. unfold rule_level.
    rewrite exp_Ropp, (exp_ln _ hx).
    cfield_paths. repeat split; apply Rlt_neq;
      first [assumption | linarith].
  Qed.

End RuleLevel.

(** * 3. Examples *)

(** At [δ = 4K] the rules' level is [ln 1 = 0]. *)
Example rule_level_at `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {X : Type} `{Finite X} {A : X -> Type} `{forall s, Finite (A s)}
  (hK : 0 < INR (fcard (DecRule (A := A) * {x : X & A x})))
  : rule_level (A := A) (4 * INR (fcard (DecRule (A := A) * {x : X & A x}))) = 0.
Proof.
  unfold rule_level.
  rewrite (ltac:(cfield_paths; split; apply Rlt_neq;
                 first [assumption | linarith])
            : 4 * INR (fcard (DecRule (A := A) * {x : X & A x}))
              / (4 * INR (fcard (DecRule (A := A) * {x : X & A x}))) = 1).
  exact ln_1.
Qed.
