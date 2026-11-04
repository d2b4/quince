(** The noncentral chi-squared law [χ²_r(λ)]: the law of [|Y|²] for
    [Y ~ N_r(m, I)] with [|m|² = λ] ([nc_chi2]). It depends on [m] only
    through [λ] ([nc_chi2_invariant]), and it is the law of
    [Σ_{j<r} (Zⱼ + mⱼ)²] for independent standard normals [Z]
    ([nc_chi2_law]).

    [N_r(m, I)] has the density [φ_r(x - m)], and [φ_r(y)] is
    [(2π)^{-r/2} e^{-|y|²/2}], so it is unchanged by an orthogonal [Q]
    ([std_normal_vec_orthogonal]). The substitution [x = Q y], whose
    Jacobian [|det Q|] is [1] ([abs_det_orthogonal]), turns
    [∫ 1_E(|x|²) φ_r(x - Q m) dx] into [∫ 1_E(|y|²) φ_r(y - m) dy]
    ([nc_chi2_rotate]). Two vectors of one length are exchanged by a
    Householder reflection ([orthogonal_swap]).

    Original; following Gentle, *Theory of Statistics* (the author's PDF
    ©2000–2025), Table A.3, p. 841, which gives [χ²_ν(λ)] by its density,
    with mean [ν + λ], so that [λ] is the sum of the squared means; and
    Theorem 5.13, p. 432, whose quadratic forms have these laws.

    Contents:
    1. The law [χ²_r(λ)]
    2. Orthogonal matrices
    3. Invariance
    4. The law of [Σ (Zⱼ + mⱼ)²]
    5. Examples

    Layer: Statistics.
    Dependencies: Statistics MultivariateNormal, GaussianVector,
    JointDensity, ProductDensity; Probability ProbabilityMeasure,
    RandomVariable, Independence, Density, DensityMeasure, NormalDensity,
    NormalAffine, LebesgueExpectation; Measure LinearIntegral,
    LinearChange, LebesgueVecInvariant, LebesgueVec, VecSigma,
    WithDensity, IndicatorReal, Integral, Measure, ExtendedArith,
    ExtendedSeries, ExtendedReal, MeasurableExtended, MeasurableConst,
    MeasurableReal, MeasurableMap, Borel, SigmaAlgebra; LinearAlgebra
    Householder, Invertible, TraceBounds, EuclideanNorm, DotProduct,
    LinearMap, DetMult, Determinant; Algebra Module, FreeModule, Matrix,
    MatrixRing, MatrixTranspose; Combinatorics ListSum, FiniteSumRing;
    Analysis Sqrt; Reals Axioms, Derived, Order, Ring, Inequalities, Abs,
    AbsTriangle; Hierarchy Fin, Operations, Notations, Subsets,
    Projective; HoTT Basics, Types, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Fin Operations Notations Subsets Projective.
From Quince.Reals Require Import Axioms Derived Order Ring Inequalities Abs AbsTriangle.
From Quince.Analysis Require Import Sqrt.
From Quince.Combinatorics Require Import ListSum FiniteSumRing.
From Quince.Algebra Require Import Module FreeModule Matrix MatrixRing MatrixTranspose.
From Quince.LinearAlgebra Require Import Determinant DetMult LinearMap DotProduct EuclideanNorm
  TraceBounds Invertible Householder.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal
  MeasurableConst MeasurableExtended ExtendedReal ExtendedSeries ExtendedArith Measure Integral
  IndicatorReal WithDensity VecSigma LebesgueVec LebesgueVecInvariant LinearChange LinearIntegral.
From Quince.Probability Require Import ProbabilityMeasure RandomVariable Independence Density
  DensityMeasure NormalDensity NormalAffine LebesgueExpectation.
From Quince.Statistics Require Import ProductDensity JointDensity GaussianVector
  MultivariateNormal.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_ennreal.

(** * 1. The law [χ²_r(λ)] *)

(** [χ²_r(|m|²)] on [E]: the mass [N_r(m, I)] gives to [{x : |x|² ∈ E}]. *)
Definition nc_chi2 `{Univalence} `{ExcludedMiddle} (r : nat) (m : Fin r -> R)
  (E : R -> HProp) : ennreal
  := with_density (lebesgue_vec r) (fun x => std_normal_vec r (vec_shift m x))
       (preimage (fun x : Fin r -> R => dot x x) E).

Section NoncentralChiSquared.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  #[local] Existing Instance R_decpaths.

  Lemma measurable_sq_norm (r : nat) : IsMeasurableMap (fun x : Fin r -> R => dot x x).
  Proof.
    unfold dot. apply measurable_sum_fin_real. intros i.
    pose proof (measurable_vec_coord r i).
    exact (measurable_real_mult (fun x : Fin r -> R => x i) (fun x => x i)).
  Qed.

  (** * 2. Orthogonal matrices *)

  Lemma orthogonal_inverse {r : nat} (Q : matrix (R := R) r r) (hQ : matrix_orthogonal Q)
    : matrix_inverse Q (matrix_transpose Q).
  Proof. exact (left_inverse_invertible Q (matrix_transpose Q) hQ). Qed.

  Lemma abs_det_orthogonal {r : nat} (Q : matrix (R := R) r r) (hQ : matrix_orthogonal Q)
    : Rabs (det Q) = 1.
  Proof.
    assert (e : det Q * det Q = 1).
    { refine (ap (fun t => t * det Q) (det_transpose Q)^ @ _).
      rewrite <- det_mult. unfold matrix_orthogonal in hQ. rewrite hQ. exact (det_identity r). }
    rewrite <- sqrt_1. symmetry. apply sqrt_unique; [exact (Rabs_pos _) |].
    rewrite <- Rabs_mult, e. exact Rabs_R1.
  Qed.

  Lemma std_normal_vec_orthogonal {r : nat} (Q : matrix (R := R) r r)
    (hQ : matrix_orthogonal Q) (v : Fin r -> R)
    : std_normal_vec r (matrix_apply Q v) = std_normal_vec r v.
  Proof.
    rewrite !std_normal_vec_formula, (orthogonal_dot Q hQ). reflexivity.
  Qed.

  Lemma matrix_apply_vec_shift {r : nat} (Q : matrix (R := R) r r) (m y : Fin r -> R)
    : matrix_apply Q (vec_shift m y) = vec_shift (matrix_apply Q m) (matrix_apply Q y).
  Proof.
    apply path_forall. intros i. unfold vec_shift, matrix_apply.
    rewrite (sum_fin_minus _). apply sum_fin_ext. intros k. ring_paths.
  Qed.

  (** A Householder reflection, or the identity, takes [m] to [m'] when
      [|m| = |m'|]. *)
  Lemma orthogonal_swap {r : nat} (m m' : Fin r -> R) (e : dot m m = dot m' m')
    : {Q : matrix (R := R) r r & (matrix_orthogonal Q * (matrix_apply Q m = m'))%type}.
  Proof.
    pose (w := (m' : fvec (R := R) r) - m).
    destruct (LEM (w = 0) _) as [z | nz].
    - exists (identity_matrix r). split; [exact (orthogonal_identity r) |].
      rewrite matrix_apply_identity.
      apply path_forall. intros i. pose proof (apD10 z i) as zi.
      change (m' i + - m i = 0) in zi.
      refine ((Rplus_0_l _)^ @ ap (fun t => t + m i) zi^ @ _). ring_paths.
    - exists (householder w). split.
      + exact (householder_orthogonal _ (dot_self_pos _ nz)).
      + exact (householder_swap m' m e^ (dot_self_pos _ nz)).
  Qed.

  (** * 3. Invariance *)

  Theorem nc_chi2_rotate {r : nat} (Q : matrix (R := R) r r) (hQ : matrix_orthogonal Q)
    (m : Fin r -> R) (E : R -> HProp) (mE : is_measurable E)
    : nc_chi2 r (matrix_apply Q m) E = nc_chi2 r m E.
  Proof.
    pose (U := preimage (fun x : Fin r -> R => dot x x) E).
    assert (mU : is_measurable U) by exact (measurable_sq_norm r E mE).
    pose (h := fun x => of_real (std_normal_vec r (vec_shift (matrix_apply Q m) x) * rind U x)).
    assert (mh : IsMeasurableMap h).
    { pose proof (measurable_vec_density (fun _ => normal 0 1)
                    (fun _ => measurable_normal_density 0 1 Rlt_0_1) r).
      pose proof (measurable_vec_shift r (matrix_apply Q m)).
      pose proof (measurable_compose (vec_shift (matrix_apply Q m)) (std_normal_vec r)).
      pose proof (measurable_rind U mU).
      pose proof (measurable_real_mult (std_normal_vec r o vec_shift (matrix_apply Q m)) (rind U)).
      exact (measurable_of_real
               (fun x => std_normal_vec r (vec_shift (matrix_apply Q m) x) * rind U x)). }
    unfold nc_chi2. rewrite !with_density_at.
    (* [x = Q y]: [|det Q| = 1], [Q y - Q m = Q (y - m)] and [|Q y| = |y|]. *)
    pose proof (lintegral_linear r Q _ (orthogonal_inverse Q hQ) h mh) as L.
    rewrite (abs_det_orthogonal Q hQ), DecField.decfield_inv_one, of_real_one,
      ennreal_mult_one_l in L.
    refine (L^ @ _).
    apply (ap (lintegral (lebesgue_vec r))). apply path_forall. intros y. unfold h. apply ap.
    rewrite <- matrix_apply_vec_shift, (std_normal_vec_orthogonal Q hQ). apply ap.
    unfold U, rind, preimage. rewrite (orthogonal_dot Q hQ). reflexivity.
  Qed.

  Theorem nc_chi2_invariant {r : nat} (m m' : Fin r -> R) (e : dot m m = dot m' m')
    (E : R -> HProp) (mE : is_measurable E) : nc_chi2 r m E = nc_chi2 r m' E.
  Proof.
    destruct (orthogonal_swap m m' e) as [Q [hQ p]].
    rewrite <- p. exact (nc_chi2_rotate Q hQ m E mE)^.
  Qed.

  (** * 4. The law of [Σ (Zⱼ + mⱼ)²] *)

  Theorem nc_chi2_law {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R)
    `{!IsProbabilityMeasure P} (Z : nat -> X -> R) (hm : forall k, IsMeasurableMap (Z k))
    (hi : IndependentRVSeq P Z) (hZ : forall k, law P (Z k) = dprob (normal_density 0 1 Rlt_0_1))
    (r : nat) (m : Fin r -> R) (E : R -> HProp) (mE : is_measurable E)
    : pmeasure P (preimage (fun x => sum_fin r (fun j => (Z (fin_to_nat j) x + m j)
                                                      * (Z (fin_to_nat j) x + m j))) E)
      = nc_chi2 r m E.
  Proof.
    pose proof (matrix_inverse_identity (R := R) r) as inv.
    assert (e : (fun x => sum_fin r (fun j => (Z (fin_to_nat j) x + m j)
                                             * (Z (fin_to_nat j) x + m j)))
                = (fun y : Fin r -> R => dot y y) o gauss_affine (identity_matrix r) m Z).
    { apply path_forall. intros x. unfold gauss_affine, vec_affine. cbn.
      rewrite matrix_apply_identity. reflexivity. }
    rewrite e.
    refine (gaussian_vector_density P Z hm hi hZ r _ _ inv m _ (measurable_sq_norm r E mE) @ _).
    unfold nc_chi2. apply (ap (fun g => with_density (lebesgue_vec r) g _)).
    apply path_forall. intros x. unfold affine_density.
    rewrite det_identity, Rabs_R1, matrix_apply_identity. exact (Rmult_1_l _).
  Qed.

End NoncentralChiSquared.

(** * 5. Examples *)

Example nc_chi2_at `{Univalence} `{ExcludedMiddle} (r : nat) (m : Fin r -> R) (E : R -> HProp)
  : nc_chi2 r m E
    = lintegral (lebesgue_vec r)
        (fun x => of_real (std_normal_vec r (vec_shift m x) * rind (preimage (fun x => dot x x) E) x))
  := idpath.
