(** The density of [A Z + μ] from Statistics/GaussianVector, for
    independent standard normals [Z] and an invertible matrix [A] with
    inverse [B], is the multivariate normal density

      [(2π)^{-d/2} |Σ|^{-1/2} e^{-(x-μ)ᵀ Σ⁻¹ (x-μ)/2}],  [Σ = A Aᵀ]

    ([affine_density_mvn]), so the law of [A Z + μ] is [N_d(μ, Σ)]
    ([gaussian_vector_mvn]).

    The identity is pointwise. [φ_d(y) = Π φ(yᵢ)] is
    [(2π)^{-d/2} e^{-|y|²/2}] by induction on [d]
    ([std_normal_vec_formula]); [|B v|² = vᵀ (Bᵀ B) v] is
    LinearAlgebra/SVDNorm's [quad_form_gram], and [Bᵀ B] is the inverse
    of [A Aᵀ] ([gauss_cov_inverse]); [det (A Aᵀ) = (det A)²] and
    [det A det B = 1] give [|det B| = (det Σ)^{-1/2}]
    ([abs_det_inverse]).

    Original; following Gentle, *Theory of Statistics* (the author's PDF
    ©2000–2025), section 2.9.1, p. 186, where [N_d(μ, Σ)] is given by
    this density for [Σ ≻ 0].

    Contents:
    1. The covariance [A Aᵀ] and the density of [N_d(μ, Σ)]
    2. The product of standard normal densities
    3. The covariance's inverse and determinant
    4. The density of [A Z + μ] is that of [N_d(μ, Σ)]
    5. Examples

    Layer: Statistics.
    Dependencies: Statistics GaussianVector, ProductDensity,
    JointDensity; Probability NormalDensity, ProbabilityMeasure,
    RandomVariable, Independence, Density, DensityMeasure,
    LebesgueExpectation; Measure LinearIntegral, WithDensity, VecSigma,
    LebesgueVec, LebesgueVecInvariant, MeasurableMap, Borel,
    SigmaAlgebra, Measure; LinearAlgebra Determinant, DetMult,
    LinearMap, PermSum, DotProduct, Semidefinite, SVDNorm; Algebra
    Matrix, MatrixRing, MatrixTranspose; Combinatorics ListSum;
    Analysis Sqrt, Exp, Pi; Reals Axioms, Derived, Ring, Inequalities,
    Abs, AbsTriangle, Pow; Numbers OfQ (by qualified name); Hierarchy
    Fin, Operations, Notations, Subsets, Projective; HoTT Basics, Types,
    ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Fin Operations Notations Subsets Projective.
From Quince.Reals Require Import Axioms Derived Ring Inequalities Abs AbsTriangle Pow.
From Quince.Analysis Require Import Sqrt Exp Pi.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import Matrix MatrixRing MatrixTranspose.
From Quince.LinearAlgebra Require Import Determinant DetMult LinearMap PermSum DotProduct
  Semidefinite SVDNorm.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel Measure WithDensity VecSigma
  LebesgueVec LebesgueVecInvariant LinearIntegral.
From Quince.Probability Require Import ProbabilityMeasure RandomVariable Independence Density
  DensityMeasure NormalDensity LebesgueExpectation.
From Quince.Statistics Require Import ProductDensity JointDensity GaussianVector.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. The covariance [A Aᵀ] and the density of [N_d(μ, Σ)] *)

(** [Σ = A Aᵀ], the covariance of [A Z + μ]. *)
Definition gauss_cov {d : nat} (A : matrix (R := R) d d) : matrix (R := R) d d
  := matrix_mult A (matrix_transpose A).

(** Gentle's density of [N_d(μ, Σ)], [1 / ((2π)^{d/2} |Σ|^{1/2})
    e^{-(x-μ)ᵀ S (x-μ)/2}], [S] standing for [Σ⁻¹]. *)
Definition mvn_density `{Funext} {d : nat} (Sigma S : matrix (R := R) d d)
  (mu x : Fin d -> R) : R
  := / sqrt (pow (2 * pi) d * det Sigma) * exp (- quad_form S (vec_shift mu x) / 2).

Section MultivariateNormal.

  Context `{Funext}.

  (** * 2. The product of standard normal densities *)

  Lemma normal_std_formula (t : R) : normal 0 1 t = / sqrt (2 * pi) * exp (- (t * t) / 2).
  Proof.
    rewrite (normal_formula 0 1 Rlt_0_1 t), !Rmult_1_l, !Rmult_1_r.
    apply ap011; [reflexivity | apply ap; ring_paths].
  Qed.

  (** [φ_d(y) = (2π)^{-d/2} e^{-|y|²/2}]. *)
  Lemma std_normal_vec_formula (d : nat) (y : Fin d -> R)
    : std_normal_vec d y = / sqrt (pow (2 * pi) d) * exp (- dot y y / 2).
  Proof.
    induction d as [|d IH].
    - change (1 = / sqrt (pow (2 * pi) 0) * exp (- 0 / 2)).
      rewrite pow_0, sqrt_1.
      assert (e : - 0 / 2 = (0 : R)) by ring_paths.
      rewrite e, exp_0, DecField.decfield_inv_one. ring_paths.
    - change (std_normal_vec d (fun i => y (inl i)) * normal 0 1 (y (inr tt))
              = / sqrt (pow (2 * pi) d.+1)
                * exp (- (dot (fun i => y (inl i)) (fun i => y (inl i))
                          + y (inr tt) * y (inr tt)) / 2)).
      rewrite IH, normal_std_formula, pow_S.
      assert (hc : 0 < 2 * pi) by (apply Rmult_lt_0_compat; [exact Rlt_0_2 | exact pi_pos]).
      rewrite (sqrt_mult _ _ hc (pow_lt _ d hc)).
      rewrite (Quince.Hierarchy.DecField.decfield_inv_mult _ _ (Order.Rlt_neq _ (sqrt_lt_pos _ hc))
                 (Order.Rlt_neq _ (sqrt_lt_pos _ (pow_lt _ d hc)))).
      assert (e : forall a b : R, - (a + b) / 2 = - a / 2 + - b / 2) by (intros; ring_paths).
      rewrite e, exp_plus. ring_paths.
  Qed.

  (** * 3. The covariance's inverse and determinant *)

  Lemma matrix_inverse_unique {d : nat} (M S T : matrix (R := R) d d)
    : matrix_inverse M S -> matrix_inverse M T -> S = T.
  Proof.
    intros [hS1 hS2] [hT1 hT2].
    rewrite <- (matrix_mult_identity_r S), <- hT1, matrix_mult_assoc, hS2.
    exact (matrix_mult_identity_l T).
  Qed.

  (** [(A Aᵀ)⁻¹ = Bᵀ B] for [B = A⁻¹]. *)
  Lemma gauss_cov_inverse {d : nat} (A B : matrix (R := R) d d)
    : matrix_inverse A B -> matrix_inverse (gauss_cov A) (matrix_mult (matrix_transpose B) B).
  Proof.
    intros [h1 h2]. unfold gauss_cov. split.
    - rewrite <- matrix_mult_assoc, (matrix_mult_assoc (matrix_transpose A)),
        <- matrix_transpose_mult, h2, matrix_transpose_identity, matrix_mult_identity_l.
      exact h1.
    - rewrite <- matrix_mult_assoc, (matrix_mult_assoc B), h2, matrix_mult_identity_l,
        <- matrix_transpose_mult, h1.
      exact (matrix_transpose_identity d).
  Qed.

  Lemma det_gauss_cov {d : nat} (A : matrix (R := R) d d)
    : det (gauss_cov A) = det A * det A.
  Proof.
    unfold gauss_cov. rewrite det_mult. apply ap. exact (det_transpose A).
  Qed.

  Lemma det_gauss_cov_pos {d : nat} (A B : matrix (R := R) d d)
    : matrix_inverse A B -> 0 < det (gauss_cov A).
  Proof.
    intros inv. pose proof (abs_det_invertible_pos A B inv) as ha.
    rewrite det_gauss_cov, <- (Rabs_pos_eq _ (Rle_0_sqr _)), Rabs_mult.
    exact (Rmult_lt_0_compat _ _ ha ha).
  Qed.

  (** [|det B| = (det Σ)^{-1/2}]. *)
  Lemma abs_det_inverse {d : nat} (A B : matrix (R := R) d d)
    : matrix_inverse A B -> Rabs (det B) = / sqrt (det (gauss_cov A)).
  Proof.
    intros inv.
    assert (e : sqrt (det A * det A) = Rabs (det A)).
    { apply sqrt_unique; [exact (Rabs_pos _) |].
      rewrite <- Rabs_mult. exact (Rabs_pos_eq _ (Rle_0_sqr _)). }
    rewrite det_gauss_cov, e.
    apply Quince.Numbers.OfQ.inv_of_mult_one.
    rewrite <- Rabs_mult, (det_inverse_mult A B inv). exact Rabs_R1.
  Qed.

  (** * 4. The density of [A Z + μ] is that of [N_d(μ, Σ)] *)

  Theorem affine_density_mvn {d : nat} (A B S : matrix (R := R) d d)
    (inv : matrix_inverse A B) (invS : matrix_inverse (gauss_cov A) S) (mu x : Fin d -> R)
    : affine_density B mu x = mvn_density (gauss_cov A) S mu x.
  Proof.
    rewrite <- (matrix_inverse_unique _ _ _ (gauss_cov_inverse A B inv) invS).
    unfold affine_density, mvn_density.
    change (matrix_mult (matrix_transpose B) B) with (Quince.LinearAlgebra.Symmetric.gram B).
    rewrite std_normal_vec_formula, quad_form_gram, (abs_det_inverse A B inv).
    assert (hc : 0 < 2 * pi) by (apply Rmult_lt_0_compat; [exact Rlt_0_2 | exact pi_pos]).
    pose proof (det_gauss_cov_pos A B inv) as hD.
    rewrite (sqrt_mult _ _ (pow_lt _ d hc) hD).
    rewrite (Quince.Hierarchy.DecField.decfield_inv_mult _ _ (Order.Rlt_neq _ (sqrt_lt_pos _ (pow_lt _ d hc)))
               (Order.Rlt_neq _ (sqrt_lt_pos _ hD))).
    ring_paths.
  Qed.

End MultivariateNormal.

Section MultivariateNormalLaw.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  (** The law of [A Z + μ] is [N_d(μ, Σ)] with [Σ = A Aᵀ]. *)
  Theorem gaussian_vector_mvn {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R)
    `{!IsProbabilityMeasure P} (Z : nat -> X -> R) (hm : forall k, IsMeasurableMap (Z k))
    (hi : IndependentRVSeq P Z) (hZ : forall k, law P (Z k) = dprob (normal_density 0 1 Rlt_0_1))
    (d : nat) (A B S : matrix (R := R) d d) (inv : matrix_inverse A B)
    (invS : matrix_inverse (gauss_cov A) S) (mu : Fin d -> R)
    (E : (Fin d -> R) -> HProp) (mE : is_measurable E)
    : pmeasure P (preimage (gauss_affine A mu Z) E)
      = with_density (lebesgue_vec d) (mvn_density (gauss_cov A) S mu) E.
  Proof.
    rewrite (gaussian_vector_density P Z hm hi hZ d A B inv mu E mE).
    apply (ap (fun g => with_density (lebesgue_vec d) g E)).
    apply path_forall. intros x. exact (affine_density_mvn A B S inv invS mu x).
  Qed.

End MultivariateNormalLaw.

(** * 5. Examples *)

Example gauss_cov_at {d : nat} (A : matrix (R := R) d d) (i j : Fin d)
  : gauss_cov A i j = sum_fin d (fun k => A i k * A j k) := idpath.

Example mvn_density_at `{Funext} {d : nat} (Sigma S : matrix (R := R) d d) (mu x : Fin d -> R)
  : mvn_density Sigma S mu x
    = / sqrt (pow (2 * pi) d * det Sigma) * exp (- quad_form S (vec_shift mu x) / 2)
  := idpath.

(** With [A = B = I], [N_d(μ, I)] has the density [φ_d(x - μ)]. *)
Example mvn_density_identity `{Funext} {d : nat} (mu x : Fin d -> R)
  : mvn_density (gauss_cov (identity_matrix d)) (identity_matrix d) mu x
    = std_normal_vec d (vec_shift mu x).
Proof.
  pose proof (matrix_inverse_identity d) as inv.
  assert (e : gauss_cov (identity_matrix d) = identity_matrix (R := R) d).
  { unfold gauss_cov. rewrite matrix_transpose_identity. exact (matrix_mult_identity_l _). }
  rewrite <- (affine_density_mvn _ _ _ inv (transport (fun M => matrix_inverse M _) e^ inv)).
  unfold affine_density. rewrite det_identity, Rabs_R1, matrix_apply_identity. ring_paths.
Qed.
