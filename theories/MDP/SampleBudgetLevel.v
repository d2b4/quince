(** The level and the radii of theorem 1. With [M] state-action pairs
    and [δ] in [(0, 1)], the level is [L = ln(6M/δ)], positive, and
    [Σ_{(x,a)} 2e^{-L} = δ/3]. The radii [τ₁ = B²√(L/(2N))] for the
    squared target and [τ = B√(2L/N)] for the target make the Hoeffding
    exponents of [MDP/SampleComplexityBernsteinUnion] and
    [MDP/SampleComplexity] equal to [-L]; the slack in the variance is
    [η = B²√(L/N)]. The radius [τ] is at most [ε] once
    [100 ρ² β³ L ≤ ε² N].

    Original, following Azar, Munos and Kappen, "Minimax PAC bounds on
    the sample complexity of reinforcement learning with a generative
    model", Machine Learning 91(3), 2013, read in the authors'
    manuscript hal-00831875v1: lemma 8 (p. 14, rendered), whose
    logarithms [log(cN/δ)] this level replaces by one [ln(6M/δ)] for
    the three event families.

    Contents:
    1. The radii
    2. The level
    3. Examples

    Layer: MDP.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import Notations OrderedSquares CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Ln Sqrt.
From Quince.Combinatorics Require Import FiniteTypes FiniteSum FiniteSumRing.
From Quince.MDP Require Import SampleComplexity SampleComplexityBernsteinUnion
  OptimalSampleComplexity.
Local Open Scope hierarchy_scope.

(** * 1. The radii *)

Section Radii.

  Context (γ : R) (n : nat) (ρ : R).

  Local Notation N := (INR (S n)).
  Local Notation B := (ρ * / (1 - γ)).

  (** The radius for the squared target, the radius for the target, and
      the slack in the variance, at the level [L]. *)
  Definition sq_radius `{lem : ExcludedMiddle} `{ua : Univalence}
      (L : R) : R := B * B * sqrt (L / (2 * N)).

  Definition dev_radius `{lem : ExcludedMiddle} `{ua : Univalence}
      (L : R) : R := B * sqrt (2 * L / N).

  Definition var_slack `{lem : ExcludedMiddle} `{ua : Univalence}
      (L : R) : R := B * B * sqrt (L / N).

  Context (hγ1 : γ < 1) (hρ : 0 < ρ).

  Lemma sq_exponent_radius `{lem : ExcludedMiddle} `{ua : Univalence}
      (L : R) (hL : 0 ≤ L) : sq_exponent γ n ρ (sq_radius L) = - L.
  Proof.
    assert (h1γ : 0 < 1 - γ) by (change (0 < 1 - γ); linarith).
    pose proof (INR_S_pos n) as hN.
    unfold sq_exponent, sq_radius. set (r := sqrt (L / (2 * N))).
    assert (er : r * r = L / (2 * N)).
    { apply sqrt_sqrt. apply Rmult_le_pos; [exact hL |]. apply Rlt_le_incl, Rinv_pos.
      exact (Rmult_lt_0_compat _ _ Rlt_0_2 hN). }
    rewrite (ltac:(cring_paths) : B * B * r * (B * B * r) = r * r * (B * B * (B * B))), er.
    cfield_paths. repeat split; apply Rlt_neq; first [assumption | linarith].
  Qed.

  Lemma hoeffding_exponent_radius `{lem : ExcludedMiddle} `{ua : Univalence} (L : R) (hL : 0 ≤ L)
    : hoeffding_exponent γ n ρ (dev_radius L) = - L.
  Proof.
    assert (h1γ : 0 < 1 - γ) by (change (0 < 1 - γ); linarith).
    pose proof (INR_S_pos n) as hN.
    unfold hoeffding_exponent, dev_radius. set (r := sqrt (2 * L / N)).
    assert (er : r * r = 2 * L / N).
    { apply sqrt_sqrt. apply Rmult_le_pos; [| exact (Rlt_le_incl _ _ (Rinv_pos _ hN))].
      pose proof Rlt_0_2. apply Rmult_le_pos; linarith. }
    rewrite (ltac:(cring_paths) : B * r * (B * r) = r * r * (B * B)), er.
    cfield_paths. repeat split; apply Rlt_neq; first [assumption | linarith].
  Qed.

  Lemma radii_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} (L : R) (hL : 0 ≤ L)
    : (0 ≤ sq_radius L) * (0 ≤ dev_radius L) * (0 ≤ var_slack L).
  Proof.
    assert (hB : 0 ≤ B).
    { apply Rmult_le_pos; [linarith |]. apply Rlt_le_incl, Rinv_pos.
      change (0 < 1 - γ); linarith. }
    pose proof (Rle_0_sqr B).
    refine (_, _, _); unfold sq_radius, dev_radius, var_slack;
      apply Rmult_le_pos; first [exact (sqrt_pos _) | assumption].
  Qed.

  Lemma var_slack_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      (L : R) (hL : 0 < L) : 0 < var_slack L.
  Proof.
    assert (hB : 0 < B).
    { apply Rmult_lt_0_compat; [exact hρ |]. apply Rinv_pos. change (0 < 1 - γ); linarith. }
    unfold var_slack. apply Rmult_lt_0_compat; [exact (Rmult_lt_0_compat _ _ hB hB) |].
    exact (sqrt_lt_pos _ (Rdiv_pos _ _ hL (INR_S_pos n))).
  Qed.

End Radii.

(** The radius [B √(2L/N)] is at most [ε] once [100 ρ² β³ L ≤ ε² N]. *)
Lemma dev_radius_le `{lem : ExcludedMiddle} `{ua : Univalence}
    (γ : R) (n : nat) (ρ L ε : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hρ0 : 0 ≤ ρ)
  (hL : 0 ≤ L) (hε : 0 < ε)
  (hNε : 100 * (ρ * ρ) * (/ (1 - γ) * / (1 - γ) * / (1 - γ)) * L ≤ ε * ε * INR (S n))
  : dev_radius γ n ρ L ≤ ε.
Proof.
  unfold dev_radius.
  assert (h1γ : 0 < 1 - γ) by (change (0 < 1 - γ); linarith).
  pose proof (Rinv_pos _ h1γ) as hb. pose proof (INR_S_pos n) as hn.
  set (β := / (1 - γ)) in *. set (N := INR (S n)) in *.
  assert (hβ1 : 1 ≤ β).
  { assert (e : 1 = β - γ * β) by (unfold β; cfield_paths; repeat split; positivity).
    pose proof (Rmult_le_pos _ _ hγ0 (Rlt_le_incl _ _ hb)). linarith. }
  assert (hLN : 0 ≤ 2 * L / N).
  { apply Rmult_le_pos; [linarith | exact (Rlt_le_incl _ _ (Rinv_pos _ hn))]. }
  pose proof (sqrt_pos (2 * L / N)).
  assert (hB : 0 ≤ ρ * β) by exact (Rmult_le_pos _ _ hρ0 (Rlt_le_incl _ _ hb)).
  apply le_of_square_le; [linarith |].
  rewrite (ltac:(cring_paths) : ρ * β * sqrt (2 * L / N) * (ρ * β * sqrt (2 * L / N))
                               = (ρ * ρ) * (β * β) * (sqrt (2 * L / N) * sqrt (2 * L / N))).
  rewrite (sqrt_sqrt _ hLN).
  (** [ρ² β² · 2L/N ≤ 2 ε²/(100 β) ≤ ε²]. *)
  pose proof (Rmult_le_compat_r (/ N) _ _ (Rlt_le_incl _ _ (Rinv_pos _ hn)) hNε) as h.
  rewrite (ltac:(cfield_paths; repeat split; positivity) : ε * ε * N * / N = ε * ε) in h.
  assert (hρL : 0 ≤ ρ * ρ * (β * β) * (L * / N)).
  { repeat apply Rmult_le_pos; try assumption; try exact (Rlt_le_incl _ _ hb);
      exact (Rlt_le_incl _ _ (Rinv_pos _ hn)). }
  assert (hβ : ρ * ρ * (β * β) * (L * / N) ≤ ρ * ρ * (β * β) * (L * / N) * β).
  { pose proof (Rmult_le_compat_l _ _ _ hρL hβ1) as h'. rewrite Rmult_1_r in h'. exact h'. }
  rewrite (ltac:(cring_paths) : 100 * (ρ * ρ) * (β * β * β) * L * / N
                               = 100 * (ρ * ρ * (β * β) * (L * / N) * β)) in h.
  rewrite (ltac:(cring_paths) : ρ * ρ * (β * β) * (2 * L / N)
                               = 2 * (ρ * ρ * (β * β) * (L * / N))).
  pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ hε) (Rlt_le_incl _ _ hε)). linarith.
Qed.

(** * 2. The level *)

Section Level.

  Context {X : Type} `{Finite X} {A : X -> Type} `{forall s, Finite (A s)}.

  #[local] Existing Instance finite_pairs.

  Local Notation M := (INR (fcard {x : X & A x})).

  (** The level [L = ln(6M/δ)] for [M] state-action pairs. *)
  Definition budget_level `{lem : ExcludedMiddle} `{ua : Univalence} (δ : R) : R := ln (6 * M / δ).

  Context (hM : 0 < M).

  Lemma budget_level_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      (δ : R) (hδ0 : 0 < δ) (hδ1 : δ < 1) : 0 < budget_level δ.
  Proof.
    unfold budget_level. rewrite <- ln_1. apply ln_increasing; [exact Rlt_0_1 |].
    assert (h1 : 1 ≤ / δ).
    { pose proof (Rinv_le_contravar δ 1 hδ0 (Rlt_le_incl _ _ hδ1)) as h.
      rewrite (ltac:(cfield_paths; repeat split; positivity) : / 1 = 1) in h. exact h. }
    assert (h6 : 6 ≤ 6 * M).
    { revert hM. generalize (fcard {x : X & A x}) as m. intros [|m] hm.
      - change (0 < (0 : R)) in hm. linarith.
      - change (6 ≤ 6 * (1 + INR m)). pose proof (INR_nonneg m).
        rewrite (ltac:(cring_paths) : 6 * (1 + INR m) = 6 + 6 * INR m).
        pose proof (Rmult_le_pos 6 (INR m) ltac:(linarith) X0). linarith. }
    pose proof (Rmult_le_compat_l (6 * M) 1 (/ δ) ltac:(linarith) h1) as h.
    rewrite (ltac:(cring_paths) : 6 * M * 1 = 6 * M) in h. linarith.
  Qed.

  Lemma fsum_level `{lem : ExcludedMiddle} `{ua : Univalence} (δ : R) (hδ0 : 0 < δ)
    : fsum (fun _ : {x : X & A x} => 2 * exp (- budget_level δ)) = δ / 3.
  Proof.
    assert (hx : 0 < 6 * M / δ).
    { apply Rdiv_pos; [| exact hδ0]. apply Rmult_lt_0_compat; [change (0 < 6); linarith | exact hM]. }
    rewrite fsum_const, <- INR_of_nat. unfold budget_level.
    rewrite exp_Ropp, (exp_ln _ hx).
    cfield_paths. repeat split; apply Rlt_neq;
      first [assumption | linarith].
  Qed.

End Level.

(** * 3. Examples *)

Example sq_radius_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    (γ ρ : R) (n : nat) : sq_radius γ n ρ 0 = 0.
Proof.
  unfold sq_radius. rewrite (ltac:(cring_paths) : 0 / (2 * INR (S n)) = 0), sqrt_0.
  cring_paths.
Qed.

Example dev_radius_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    (γ ρ : R) (n : nat) : dev_radius γ n ρ 0 = 0.
Proof.
  unfold dev_radius. rewrite (ltac:(cring_paths) : 2 * 0 / INR (S n) = 0), sqrt_0. cring_paths.
Qed.

Example var_slack_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    (γ ρ : R) (n : nat) : var_slack γ n ρ 0 = 0.
Proof.
  unfold var_slack. rewrite (ltac:(cring_paths) : 0 / INR (S n) = 0), sqrt_0. cring_paths.
Qed.

(** At [δ = 6M] the level is [ln 1 = 0]. *)
Example budget_level_at `{lem : ExcludedMiddle} `{ua : Univalence}
    {X : Type} `{Finite X} {A : X -> Type} `{forall s, Finite (A s)}
  (hM : 0 < INR (fcard {x : X & A x}))
  : budget_level (A := A) (6 * INR (fcard {x : X & A x})) = 0.
Proof.
  unfold budget_level.
  rewrite (ltac:(cfield_paths; split; apply Rlt_neq;
                 first [assumption | linarith])
            : 6 * INR (fcard {x : X & A x}) / (6 * INR (fcard {x : X & A x})) = 1).
  exact ln_1.
Qed.
