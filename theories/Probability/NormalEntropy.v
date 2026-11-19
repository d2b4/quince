(** The differential entropy of the normal density. With
    [s = σ √2], [ln φ (x) = - ln √π - ln s - (x - μ)² / s²], so
    [- φ ln φ] is [(ln √π + ln s) φ + (x - μ)² φ / s²], whose integral
    is [ln √π + ln s + σ² / s² = ln √π + ln σ + ln 2 / 2 + 1 / 2], that
    is [ln (2 π e σ²) / 2] with [e = exp 1]. Under [ExcludedMiddle].

    Original; Cover and Thomas, *Elements of Information Theory*,
    chapter 8, for the statement only.

    Layer: Probability.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Order Inequalities.
From Quince.Analysis Require Import Exp Ln Sqrt Pi GaussianDerivative GaussianTail ImproperLine
  ImproperAlgebra.
From Quince.Probability Require Import Density DiffEntropy NormalDensity.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Section NormalEntropy.

  Context (mu sigma : R) (hs : 0 < sigma).

  Lemma normal_entropy_integrand (x : R)
    : - xlogx (normal mu sigma x)
      = (ln (sqrt pi) + ln (normal_scale sigma)) * normal mu sigma x
        + / (normal_scale sigma * normal_scale sigma)
          * ((x - mu) * (x - mu) * normal mu sigma x).
  Proof.
    pose proof (scale_pos sigma hs) as s0. pose proof sqrt_pi_pos as q0.
    pose proof (gauss_pos ((x - mu) / normal_scale sigma)) as g0.
    rewrite (xlogx_pos _ (normal_pos mu sigma hs x)).
    unfold normal.
    rewrite (ln_mult _ _ (Rinv_pos _ q0) (Rmult_lt_0_compat _ _ g0 (Rinv_pos _ s0))),
      (ln_mult _ _ g0 (Rinv_pos _ s0)), (ln_Rinv _ q0), (ln_Rinv _ s0).
    unfold gauss. rewrite ln_exp.
    cfield_paths; repeat split; apply Rlt_neq; assumption.
  Qed.

  Lemma normal_entropy_value
    : (ln (sqrt pi) + ln (normal_scale sigma)) * 1
      + / (normal_scale sigma * normal_scale sigma) * (sigma * sigma)
      = ln (2 * pi * exp 1 * (sigma * sigma)) / 2.
  Proof.
    pose proof Rlt_0_2 as p2. pose proof pi_pos as pp. pose proof (exp_pos 1) as e0.
    pose proof (sqrt_lt_pos _ p2) as r0.
    pose proof (Rmult_lt_0_compat _ _ p2 pp) as a0.
    rewrite (ln_mult _ _ (Rmult_lt_0_compat _ _ a0 e0) (Rmult_lt_0_compat _ _ hs hs)),
      (ln_mult _ _ a0 e0), (ln_mult _ _ p2 pp), (ln_mult _ _ hs hs), ln_exp.
    unfold normal_scale. rewrite (ln_mult _ _ hs r0), (ln_sqrt _ pp), (ln_sqrt _ p2).
    assert (e : sigma * sqrt 2 * (sigma * sqrt 2) = (sigma * sigma) * (sqrt 2 * sqrt 2))
      by cring_paths.
    rewrite e, sqrt2_sq. cfield_paths; repeat split; apply Rlt_neq; assumption.
  Qed.

  Theorem normal_entropy
    : is_diff_entropy (normal_density mu sigma hs) (ln (2 * pi * exp 1 * (sigma * sigma)) / 2).
  Proof.
    refine (transport (is_diff_entropy (normal_density mu sigma hs)) normal_entropy_value
              (improper_ext _ _ _ (fun x => (normal_entropy_integrand x)^)
                 (improper_plus _ _ _ _ (improper_scal _ _ _ (normal_total mu sigma hs))
                    (improper_scal _ _ _ (snd (normal_variance mu sigma hs)))))).
  Qed.

End NormalEntropy.

End Classical.
