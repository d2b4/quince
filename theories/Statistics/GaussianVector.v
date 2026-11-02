(** The law of [A Z + μ] for independent standard normals [Z] and an
    invertible matrix [A] with inverse [B] has the density
    [|det B| φ_d(B (x - μ))] against Lebesgue measure on [Fin d -> R]
    ([gaussian_vector_density]), where [φ_d(y) = Π_{i<d} φ(yᵢ)] is the
    product of standard normal densities.

    By Statistics/JointDensity, [Z = (Z₀, …, Z_{d-1})] has the density
    [φ_d]; the preimage of [E] under [y ↦ A y + μ] is integrated against
    it. With [h(x) = φ_d(B x) 1_E(x + μ)] the integrand is [h(A y)], so
    Measure/LinearIntegral's [lintegral_linear] gives
    [|det A|⁻¹ ∫ h], Measure/LebesgueVecInvariant's translation
    invariance gives [∫ h = ∫ h(x - μ)], and [|det A|⁻¹ = |det B|].

    Original; following Gentle, *Theory of Statistics* (the author's PDF
    ©2000–2025), section 2.9.1, p. 186, where [N_d(μ, Σ)] is given by its
    density; here the law is [A Z + μ], whose density takes Gentle's form
    with [Σ = A Aᵀ].

    Contents:
    1. Affine images of a random vector
    2. Their density
    3. Examples

    Layer: Statistics.
    Dependencies: Statistics JointDensity, ProductDensity; Probability
    NormalDensity, Independence, RandomVariable, ProbabilityMeasure,
    NormalAffine, Density, DensityMeasure, LebesgueExpectation; Measure
    LinearIntegral,
    LinearChange, LebesgueVecInvariant, LebesgueVec, VecSigma,
    WithDensity, IndicatorReal, IntegralAdditive, Integral,
    MeasurableConst, MeasurableExtended, MeasurableReal, ExtendedArith,
    ExtendedSeries, ExtendedReal, Measure, MeasurableMap, Borel,
    SigmaAlgebra; LinearAlgebra Determinant, LinearMap; Algebra Matrix,
    MatrixRing; Reals Axioms, Derived, Ring, Inequalities, Abs; Hierarchy
    Fin, Operations, Notations, Subsets, Projective; HoTT Basics, Types,
    ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Fin Operations Notations Subsets Projective.
From Quince.Reals Require Import Axioms Derived Ring Inequalities Abs.
From Quince.Algebra Require Import Matrix MatrixRing.
From Quince.LinearAlgebra Require Import Determinant LinearMap.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal MeasurableConst
  MeasurableExtended ExtendedReal ExtendedSeries ExtendedArith Measure Integral IntegralAdditive
  IndicatorReal WithDensity VecSigma LebesgueVec LebesgueVecInvariant LinearChange
  LinearIntegral.
From Quince.Probability Require Import ProbabilityMeasure RandomVariable Independence Density
  DensityMeasure NormalDensity NormalAffine LebesgueExpectation.
From Quince.Statistics Require Import ProductDensity JointDensity.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_ennreal.

(** * 1. Affine images of a random vector *)

(** [y ↦ A y + μ] on [Fin d -> R]. *)
Definition vec_affine {d : nat} (A : matrix (R := R) d d) (mu y : Fin d -> R) : Fin d -> R
  := fun i => matrix_apply A y i + mu i.

(** The random vector [A Z + μ]. *)
Definition gauss_affine {X : Type} {d : nat} (A : matrix (R := R) d d) (mu : Fin d -> R)
  (Z : nat -> X -> R) (x : X) : Fin d -> R
  := vec_affine A mu (rv_vec Z d x).

(** [φ_d], the product of [d] standard normal densities. *)
Definition std_normal_vec (d : nat) : (Fin d -> R) -> R
  := vec_density (fun _ => normal 0 1) d.

(** [x ↦ |det B| φ_d(B (x - μ))]. *)
Definition affine_density `{Funext} {d : nat} (B : matrix (R := R) d d) (mu : Fin d -> R)
  (x : Fin d -> R) : R
  := Rabs (det B) * std_normal_vec d (matrix_apply B (vec_shift mu x)).

Section GaussianVector.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  Lemma measurable_vec_affine {d : nat} (A : matrix (R := R) d d) (mu : Fin d -> R)
    : IsMeasurableMap (vec_affine A mu).
  Proof.
    apply measurable_into_vec. intros i.
    pose proof (measurable_linear_form d (A i)).
    pose proof (measurable_real_plus (fun t : R => t) (fun _ => mu i)).
    exact (measurable_compose (fun y : Fin d -> R => matrix_apply A y i) (fun t => t + mu i)).
  Qed.

  (** * 2. Their density *)

  Theorem gaussian_vector_density {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R)
    `{!IsProbabilityMeasure P} (Z : nat -> X -> R) (hm : forall k, IsMeasurableMap (Z k))
    (hi : IndependentRVSeq P Z) (hZ : forall k, law P (Z k) = dprob (normal_density 0 1 Rlt_0_1))
    (d : nat) (A B : matrix (R := R) d d) (inv : matrix_inverse A B) (mu : Fin d -> R)
    (E : (Fin d -> R) -> HProp) (mE : is_measurable E)
    : pmeasure P (preimage (gauss_affine A mu Z) E)
      = with_density (lebesgue_vec d) (affine_density B mu) E.
  Proof.
    pose (dd := fun _ : nat => normal_density 0 1 Rlt_0_1).
    assert (hd : forall k, IsMeasurableMap (dens (dd k)))
      by (intros k; exact (measurable_normal_density 0 1 Rlt_0_1)).
    pose proof (measurable_vec_affine A mu) as ma.
    assert (mE' : is_measurable (preimage (vec_affine A mu) E)) by exact (ma E mE).
    change (pmeasure P (preimage (rv_vec Z d) (preimage (vec_affine A mu) E))
            = with_density (lebesgue_vec d) (affine_density B mu) E).
    rewrite (joint_density P Z hm hi dd hd hZ d _ mE').
    rewrite !with_density_at.
    pose (t := fun x : Fin d -> R => fun i => x i + mu i).
    assert (mt : IsMeasurableMap t).
    { apply measurable_into_vec. intros i.
      pose proof (measurable_vec_coord d i).
      pose proof (measurable_real_plus (fun s : R => s) (fun _ => mu i)).
      exact (measurable_compose (fun y : Fin d -> R => y i) (fun s => s + mu i)). }
    (* [h(x) = φ_d(B x) 1_E(x + μ)], so the integrand is [h(A y)]. *)
    pose (h := fun x => of_real (std_normal_vec d (matrix_apply B x) * rind (preimage t E) x)).
    assert (mh : IsMeasurableMap h).
    { pose proof (measurable_vec_density (fun _ => normal 0 1)
                    (fun _ => measurable_normal_density 0 1 Rlt_0_1) d).
      pose proof (measurable_matrix_apply d B).
      pose proof (measurable_compose (matrix_apply B) (std_normal_vec d)).
      pose proof (measurable_rind (preimage t E) (mt E mE)).
      pose proof (measurable_real_mult (std_normal_vec d o matrix_apply B) (rind (preimage t E))).
      exact (measurable_of_real
               (fun x => std_normal_vec d (matrix_apply B x) * rind (preimage t E) x)). }
    transitivity (lintegral (lebesgue_vec d) (fun y => h (matrix_apply A y))).
    { apply lintegral_ext. intros y. unfold h.
      rewrite <- matrix_apply_mult, (snd inv), matrix_apply_identity. reflexivity. }
    rewrite (lintegral_linear d A B inv h).
    2: exact mh.
    rewrite <- (lintegral_lebesgue_vec_translate d mu h).
    assert (eB : Rabs (det B) = / Rabs (det A)).
    { apply Quince.Numbers.OfQ.inv_of_mult_one.
      rewrite <- Quince.Reals.AbsTriangle.Rabs_mult, (det_inverse_mult A B inv). exact Rabs_R1. }
    rewrite <- eB.
    pose proof (measurable_vec_shift d mu) as ms.
    pose proof (measurable_compose (vec_shift mu) h) as mhs.
    rewrite <- (lintegral_scale_of_real _ _ (Rabs_pos (det B)) _).
    apply lintegral_ext. intros x. unfold h, affine_density.
    rewrite (of_real_mult_nonneg _ _ (Rabs_pos _)). apply ap.
    rewrite Rmult_assoc. apply ap.
    refine (_ @ ap (rind E) (_ : t (vec_shift mu x) = x)); [reflexivity |].
    apply path_forall. intros i. unfold t, vec_shift. ring_paths.
  Qed.

End GaussianVector.

(** * 3. Examples *)

Example vec_affine_at {d : nat} (A : matrix (R := R) d d) (mu y : Fin d -> R) (i : Fin d)
  : vec_affine A mu y i = matrix_apply A y i + mu i := idpath.

Example std_normal_vec_zero (y : Fin 0 -> R) : std_normal_vec 0 y = 1 := idpath.
