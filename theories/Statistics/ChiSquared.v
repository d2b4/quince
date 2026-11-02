(** The χ² law. With [k] degrees of freedom it is the gamma law
    [Γ(k/2, 1/2)] of Statistics/GammaLaw ([chi2_dens]), with density

      [x^{k/2-1} e^{-x/2} / (Γ(k/2) 2^{k/2})] for [x > 0]

    ([chi2_formula]), total mass [1] ([chi2_total], [chi2_law_total])
    and mean [k] ([chi2_mean]). For [k = 1] the density is unbounded at
    [0], so it is not a Probability/Density, which asks for Riemann
    integrability on every bounded interval; it is a Lebesgue density.

    Original, following Gentle, *Theory of Statistics* (the author's
    PDF ©2000–2025), Table A.3 (p. 841), for the density and the mean.

    Contents:
    1. The χ² density and its mean

    Layer: Statistics.
    Dependencies: Statistics GammaLaw; Probability DensityHalfLine;
    Measure Integrable, LebesgueBorel, ExtendedSeries, ExtendedReal, Borel,
    SigmaAlgebra;
    Analysis GammaReal, Rpower, Ln, Exp; Reals Axioms, Derived, Ring,
    Order, Inequalities, Archimedean; Hierarchy Operations, Notations,
    HPropLattice, Subsets, Projective; HoTT Basics, Types,
    ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Archimedean.
From Quince.Analysis Require Import Exp Ln Rpower GammaReal.
From Quince.Measure Require Import SigmaAlgebra Borel ExtendedReal ExtendedSeries LebesgueBorel
  Integrable.
From Quince.Probability Require Import DensityHalfLine.
From Quince.Statistics Require Import GammaLaw.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section ChiSquared.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  (** * 1. The χ² density and its mean *)

  (** χ² with [k] degrees of freedom: [Γ(k/2, 1/2)]. *)
  Definition chi2_dens (k : nat) (hk : 0 < INR k / 2) : R -> R
    := gamma_dens (INR k / 2) (/ 2) hk.

  Example chi2_dens_at (k : nat) (hk : 0 < INR k / 2) (x : R)
    : chi2_dens k hk x
      = / 2 / gamma (INR k / 2) hk * half_line (euler_integrand (INR k / 2)) (/ 2 * x)
    := idpath.

  Lemma inv_two_pos : 0 < (/ 2 : R).
  Proof. exact (Rinv_pos _ Rlt_0_2). Qed.

  Lemma Rpower_inv_2 (s : R) : Rpower (/ 2) s = / Rpower 2 s.
  Proof.
    unfold Rpower. rewrite (ln_Rinv 2 Rlt_0_2).
    assert (e : s * - ln 2 = - (s * ln 2)) by ring_paths. rewrite e. exact (exp_Ropp _).
  Qed.

  Theorem chi2_formula (k : nat) (hk : 0 < INR k / 2) (x : R) (hx : 0 < x)
    : chi2_dens k hk x
      = Rpower x (INR k / 2 - 1) * exp (- (x / 2)) / gamma (INR k / 2) hk
        / Rpower 2 (INR k / 2).
  Proof.
    unfold chi2_dens. rewrite (gamma_dens_formula _ _ hk inv_two_pos x hx), Rpower_inv_2.
    assert (e : / 2 * x = x / 2) by ring_paths. rewrite e. ring_paths.
  Qed.

  Theorem chi2_total (k : nat) (hk : 0 < INR k / 2) : integral lebesgue (chi2_dens k hk) = 1.
  Proof. exact (integral_gamma_dens _ _ hk inv_two_pos). Qed.

  Theorem chi2_law_total (k : nat) (hk : 0 < INR k / 2)
    : gamma_law (INR k / 2) (/ 2) hk ⊤ = of_real 1.
  Proof. exact (gamma_law_total _ _ hk inv_two_pos). Qed.

  Theorem chi2_mean (k : nat) (hk : 0 < INR k / 2)
    : integral lebesgue (fun x => x * chi2_dens k hk x) = INR k.
  Proof.
    unfold chi2_dens. rewrite (gamma_dens_mean _ _ hk inv_two_pos).
    transitivity (INR k * / 2 * / / 2); [ring_paths |].
    rewrite (Rinv_involutive_pos 2 Rlt_0_2).
    transitivity (INR k * (2 * / 2)); [ring_paths |].
    rewrite (Rinv_l 2 (Rlt_neq 2 Rlt_0_2)). ring_paths.
  Qed.

End ChiSquared.
