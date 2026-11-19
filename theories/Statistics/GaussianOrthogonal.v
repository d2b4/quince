(** Rotating a standard normal vector: for independent standard normals
    [Z] and an orthogonal [Q], the random vector [μ + Q Z] has the law of
    [μ + Z] ([gauss_affine_orthogonal_law]), so measurable functions
    [gₖ(μ + Z)] are independent when the [gₖ(μ + Q Z)] are
    ([independent_gauss_rotate]).

    Both laws are MultivariateNormal's [N_d(μ, Σ)] with [Σ = Q Qᵀ = I]
    ([gauss_cov_orthogonal]), and Probability/IndependentLaw carries
    independence along equal laws. This is the step of the route of
    docs/hints/22-statistics.md to Cochran's theorem in the form of
    Gentle, *Theory of Statistics* (the author's PDF ©2000–2025),
    Theorem 5.13, p. 432, that replaces [Y = μ + Z] by [μ + Q Z].

    Original.

    Contents:
    1. The covariance of an orthogonal matrix
    2. The rotated law

    Layer: Statistics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Fin Operations Notations Subsets Projective.
From Quince.Reals Require Import Axioms Inequalities.
From Quince.Algebra Require Import Matrix MatrixTranspose.
From Quince.LinearAlgebra Require Import LinearMap Householder.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel VecSigma ExtendedArith.
From Quince.Probability Require Import ProbabilityMeasure RandomVariable Independence
  DensityMeasure NormalDensity LebesgueExpectation IndependentLaw.
From Quince.Statistics Require Import JointDensity GaussianVector MultivariateNormal
  NoncentralChiSquared.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. The covariance of an orthogonal matrix *)

Section Covariance.


  Lemma gauss_cov_orthogonal `{lem : ExcludedMiddle} `{ua : Univalence}
      {d : nat} (Q : matrix (R := R) d d) (hQ : matrix_orthogonal Q)
    : gauss_cov Q = identity_matrix d.
  Proof. exact (fst (orthogonal_inverse Q hQ)). Qed.

  Lemma inverse_identity `{ua : Univalence}
      (d : nat) : matrix_inverse (identity_matrix (R := R) d) (identity_matrix d).
  Proof. exact (matrix_mult_identity_r _, matrix_mult_identity_r _). Qed.

  Lemma gauss_cov_orthogonal_inverse `{lem : ExcludedMiddle} `{ua : Univalence}
      {d : nat} (Q : matrix (R := R) d d)
    (hQ : matrix_orthogonal Q) : matrix_inverse (gauss_cov Q) (identity_matrix d).
  Proof. rewrite (gauss_cov_orthogonal Q hQ). exact (inverse_identity d). Qed.

End Covariance.

(** * 2. The rotated law *)

Section Rotate.

  Lemma measurable_gauss_affine `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (Z : nat -> X -> R)
      (hm : forall k, IsMeasurableMap (Z k)) {d : nat} (A : matrix (R := R) d d) (mu : Fin d -> R)
    (E : (Fin d -> R) -> HProp) (mE : is_measurable E)
    : is_measurable (preimage (gauss_affine A mu Z) E).
  Proof. exact (measurable_rv_vec Z hm d _ (measurable_vec_affine A mu E mE)). Qed.

  (** [μ + Q Z] has the law of [μ + Z]. *)
  Theorem gauss_affine_orthogonal_law `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : !HasTrChoice 0 nat} {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X}
      (P : (X -> HProp) -> R) `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (Z : nat -> X -> R)
      (hm : forall k, IsMeasurableMap (Z k)) (hi : IndependentRVSeq P Z)
      (hZ : forall k, law P (Z k) = dprob (normal_density 0 1 Rlt_0_1))
      {d : nat} (Q : matrix (R := R) d d)
    (hQ : matrix_orthogonal Q) (mu : Fin d -> R) (E : (Fin d -> R) -> HProp)
    (mE : is_measurable E)
    : P (preimage (gauss_affine Q mu Z) E) = P (preimage (gauss_affine (identity_matrix d) mu Z) E).
  Proof.
    pose proof (orthogonal_identity (F := R) d) as hI.
    apply of_real_inj;
      [exact (probability_nonneg P _ (measurable_gauss_affine Z hm _ mu E mE)) ..|].
    change (pmeasure P (preimage (gauss_affine Q mu Z) E)
            = pmeasure P (preimage (gauss_affine (identity_matrix d) mu Z) E)).
    rewrite (gaussian_vector_mvn P Z hm hi hZ d Q (matrix_transpose Q) (identity_matrix d)
               (orthogonal_inverse Q hQ) (gauss_cov_orthogonal_inverse Q hQ) mu E mE).
    rewrite (gaussian_vector_mvn P Z hm hi hZ d (identity_matrix d) (identity_matrix d)
               (identity_matrix d) (inverse_identity d) (gauss_cov_orthogonal_inverse _ hI)
               mu E mE).
    rewrite (gauss_cov_orthogonal Q hQ), (gauss_cov_orthogonal _ hI). reflexivity.
  Qed.

  (** Independence of the [gₖ(μ + Q Z)] gives that of the [gₖ(μ + Z)]. *)
  Corollary independent_gauss_rotate `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : !HasTrChoice 0 nat} {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X}
      (P : (X -> HProp) -> R) `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (Z : nat -> X -> R)
      (hm : forall k, IsMeasurableMap (Z k)) (hi : IndependentRVSeq P Z)
      (hZ : forall k, law P (Z k) = dprob (normal_density 0 1 Rlt_0_1))
      {d : nat} (Q : matrix (R := R) d d)
    (hQ : matrix_orthogonal Q) (mu : Fin d -> R) (g : nat -> (Fin d -> R) -> R)
    (mg : forall k, IsMeasurableMap (g k))
    (h : IndependentRVSeq P (fun k x => g k (gauss_affine Q mu Z x)))
    : IndependentRVSeq P (fun k x => g k (gauss_affine (identity_matrix d) mu Z x)).
  Proof.
    refine (independent_of_law P _ _ (fun E mE => _) g mg h).
    exact (gauss_affine_orthogonal_law P Z hm hi hZ Q hQ mu E mE)^.
  Qed.

End Rotate.
