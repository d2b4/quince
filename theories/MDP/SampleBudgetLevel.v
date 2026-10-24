(** The level and the radii of theorem 1. With [M] state-action pairs
    and [δ] in [(0, 1)], the level is [L = ln(6M/δ)], positive, and
    [Σ_{(x,a)} 2e^{-L} = δ/3]. The radii [τ₁ = B²√(L/(2N))] for the
    squared target and [τ = B√(2L/N)] for the target make the Hoeffding
    exponents of [MDP/SampleComplexityBernsteinUnion] and
    [MDP/SampleComplexity] equal to [-L]; the slack in the variance is
    [η = B²√(L/N)].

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
    Dependencies: OptimalSampleComplexity, SampleComplexityBernsteinUnion,
    SampleComplexity; Analysis Exp, Ln, Sqrt; Combinatorics FiniteTypes,
    FiniteSum, FiniteSumRing; Numbers Linarith; Reals Axioms, Derived,
    Ring, Order, Inequalities, Archimedean; Hierarchy Operations,
    Notations, Orders; HoTT Basics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Archimedean.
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
  Definition sq_radius (L : R) : R := B * B * sqrt (L / (2 * N)).

  Definition dev_radius (L : R) : R := B * sqrt (2 * L / N).

  Definition var_slack (L : R) : R := B * B * sqrt (L / N).

  Context (hγ1 : γ < 1) (hρ : 0 < ρ).

  Lemma sq_exponent_radius (L : R) (hL : 0 ≤ L) : sq_exponent γ n ρ (sq_radius L) = - L.
  Proof.
    assert (h1γ : 0 < 1 - γ) by (change (0 < 1 - γ); linarith).
    pose proof (INR_S_pos n) as hN.
    unfold sq_exponent, sq_radius. set (r := sqrt (L / (2 * N))).
    assert (er : r * r = L / (2 * N)).
    { apply sqrt_sqrt. apply Rmult_le_pos; [exact hL |]. apply Rlt_le_incl, Rinv_pos.
      exact (Rmult_lt_0_compat _ _ Rlt_0_2 hN). }
    rewrite (ltac:(ring_paths) : B * B * r * (B * B * r) = r * r * (B * B * (B * B))), er.
    field_paths. repeat split; apply Rlt_Req_neq'; first [exact hρ | exact h1γ | exact hN
                                                          | exact Rlt_0_2].
  Qed.

  Lemma hoeffding_exponent_radius (L : R) (hL : 0 ≤ L)
    : hoeffding_exponent γ n ρ (dev_radius L) = - L.
  Proof.
    assert (h1γ : 0 < 1 - γ) by (change (0 < 1 - γ); linarith).
    pose proof (INR_S_pos n) as hN.
    unfold hoeffding_exponent, dev_radius. set (r := sqrt (2 * L / N)).
    assert (er : r * r = 2 * L / N).
    { apply sqrt_sqrt. apply Rmult_le_pos; [| exact (Rlt_le_incl _ _ (Rinv_pos _ hN))].
      pose proof Rlt_0_2. apply Rmult_le_pos; linarith. }
    rewrite (ltac:(ring_paths) : B * r * (B * r) = r * r * (B * B)), er.
    field_paths. repeat split; apply Rlt_Req_neq'; first [exact hρ | exact h1γ | exact hN
                                                          | exact Rlt_0_2].
  Qed.

  Lemma radii_nonneg (L : R) (hL : 0 ≤ L)
    : (0 ≤ sq_radius L) * (0 ≤ dev_radius L) * (0 ≤ var_slack L).
  Proof.
    assert (hB : 0 ≤ B).
    { apply Rmult_le_pos; [linarith |]. apply Rlt_le_incl, Rinv_pos.
      change (0 < 1 - γ); linarith. }
    pose proof (Rle_0_sqr B).
    refine (_, _, _); unfold sq_radius, dev_radius, var_slack;
      apply Rmult_le_pos; first [exact (sqrt_pos _) | assumption].
  Qed.

  Lemma var_slack_pos (L : R) (hL : 0 < L) : 0 < var_slack L.
  Proof.
    assert (hB : 0 < B).
    { apply Rmult_lt_0_compat; [exact hρ |]. apply Rinv_pos. change (0 < 1 - γ); linarith. }
    unfold var_slack. apply Rmult_lt_0_compat; [exact (Rmult_lt_0_compat _ _ hB hB) |].
    exact (sqrt_lt_pos _ (Rdiv_pos _ _ hL (INR_S_pos n))).
  Qed.

End Radii.

(** * 2. The level *)

Section Level.

  Context {X : Type} `{Finite X} {A : X -> Type} `{forall s, Finite (A s)}.

  #[local] Existing Instance finite_pairs.

  Local Notation M := (INR (fcard {x : X & A x})).

  (** The level [L = ln(6M/δ)] for [M] state-action pairs. *)
  Definition budget_level (δ : R) : R := ln (6 * M / δ).

  Context (hM : 0 < M).

  Lemma budget_level_pos (δ : R) (hδ0 : 0 < δ) (hδ1 : δ < 1) : 0 < budget_level δ.
  Proof.
    unfold budget_level. rewrite <- ln_1. apply ln_increasing; [exact Rlt_0_1 |].
    assert (h1 : 1 ≤ / δ).
    { pose proof (Rinv_le_contravar δ 1 hδ0 (Rlt_le_incl _ _ hδ1)) as h.
      rewrite (ltac:(field_paths; exact (Rlt_Req_neq' _ Rlt_0_1)) : / 1 = 1) in h. exact h. }
    assert (h6 : 6 ≤ 6 * M).
    { revert hM. generalize (fcard {x : X & A x}) as m. intros [|m] hm.
      - change (0 < (0 : R)) in hm. linarith.
      - change (6 ≤ 6 * (1 + INR m)). pose proof (INR_nonneg m).
        rewrite (ltac:(ring_paths) : 6 * (1 + INR m) = 6 + 6 * INR m).
        pose proof (Rmult_le_pos 6 (INR m) ltac:(linarith) X0). linarith. }
    pose proof (Rmult_le_compat_l (6 * M) 1 (/ δ) ltac:(linarith) h1) as h.
    rewrite (ltac:(ring_paths) : 6 * M * 1 = 6 * M) in h. linarith.
  Qed.

  Lemma fsum_level (δ : R) (hδ0 : 0 < δ)
    : fsum (fun _ : {x : X & A x} => 2 * exp (- budget_level δ)) = δ / 3.
  Proof.
    assert (hx : 0 < 6 * M / δ).
    { apply Rdiv_pos; [| exact hδ0]. apply Rmult_lt_0_compat; [change (0 < 6); linarith | exact hM]. }
    rewrite fsum_const, <- INR_of_nat. unfold budget_level.
    rewrite exp_Ropp, (exp_ln _ hx).
    field_paths. repeat split; apply Rlt_Req_neq';
      first [exact hδ0 | exact hM | change (0 < 3); linarith | change (0 < 2 * 3); linarith].
  Qed.

End Level.

(** * 3. Examples *)

Example sq_radius_zero (γ ρ : R) (n : nat) : sq_radius γ n ρ 0 = 0.
Proof.
  unfold sq_radius. rewrite (ltac:(ring_paths) : 0 / (2 * INR (S n)) = 0), sqrt_0.
  ring_paths.
Qed.

Example dev_radius_zero (γ ρ : R) (n : nat) : dev_radius γ n ρ 0 = 0.
Proof.
  unfold dev_radius. rewrite (ltac:(ring_paths) : 2 * 0 / INR (S n) = 0), sqrt_0. ring_paths.
Qed.

Example var_slack_zero (γ ρ : R) (n : nat) : var_slack γ n ρ 0 = 0.
Proof.
  unfold var_slack. rewrite (ltac:(ring_paths) : 0 / INR (S n) = 0), sqrt_0. ring_paths.
Qed.

(** At [δ = 6M] the level is [ln 1 = 0]. *)
Example budget_level_at {X : Type} `{Finite X} {A : X -> Type} `{forall s, Finite (A s)}
  (hM : 0 < INR (fcard {x : X & A x}))
  : budget_level (A := A) (6 * INR (fcard {x : X & A x})) = 0.
Proof.
  unfold budget_level.
  rewrite (ltac:(field_paths; split; apply Rlt_Req_neq';
                 first [exact hM | change (0 < 2 * 3); linarith])
            : 6 * INR (fcard {x : X & A x}) / (6 * INR (fcard {x : X & A x})) = 1).
  exact ln_1.
Qed.
