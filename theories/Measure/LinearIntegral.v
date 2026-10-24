(** The linear change of variables for the integral on [Rⁿ]: for an
    invertible matrix [A] and a measurable [f : Rⁿ -> [0, ∞]],
    [∫ f(A x) dx = |det A|⁻¹ ∫ f] ([lintegral_linear]), and with the
    inverse [B], [∫ f(B x) dx = |det A| ∫ f] ([lintegral_linear_image]).
    The integral of [f ∘ A] is that of [f] against the pushforward of
    [λⁿ] along [A] (Measure/ChangeOfVariables' [lintegral_pushforward]),
    which on measurable sets is [|det A|⁻¹ λⁿ] (Measure/LinearElementary's
    [lebesgue_vec_linear]); Measure/LintegralCongr's
    [lintegral_measure_congr] replaces one by the other, and
    Measure/IntegralScaling's [lintegral_measure_scale] takes the
    constant out. The hypothesis [lintegral_measure_congr] gives is
    measurability at the σ-algebra of [lintegral]'s instance, which
    [lebesgue_vec_linear] reads at its own through
    [measurable_vec_change]; without it the step fails with a type
    mismatch between terms that print the same.

    Original, following Tao, *An Introduction to Measure Theory* (AMS
    Graduate Studies in Mathematics 126, 2011; preliminary version),
    Exercise 1.3.16, p. 66, for both forms of the statement.

    Contents:
    1. The determinant of an invertible matrix
    2. The change of variables

    Layer: Measure.
    Dependencies: LinearElementary, LinearChange, LintegralCongr,
    IntegralScaling, Integral, ChangeOfVariables, LebesgueVec, VecSigma,
    Measure, MeasurableExtended, ExtendedSeries, ExtendedReal, MeasurableMap,
    SigmaAlgebra;
    LinearAlgebra Determinant, DetMult, LinearMap; Algebra Matrix,
    MatrixRing; Reals Axioms, Derived, Ring, Order, Inequalities, Abs,
    AbsTriangle;
    Hierarchy Fin, Operations, Notations, Subsets, Projective; HoTT
    Basics, Types, ExcludedMiddle; Stdlib Setoid, Morphisms, Ring, Field
    (for [field_paths]).

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Fin Operations Notations Subsets Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle.
From Quince.Algebra Require Import Matrix MatrixRing.
From Quince.LinearAlgebra Require Import Determinant DetMult LinearMap.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap ExtendedReal ExtendedSeries Measure
  MeasurableExtended Integral IntegralScaling ChangeOfVariables VecSigma LebesgueVec LinearChange LinearElementary
  LintegralCongr.
From Stdlib Require Import Setoid Morphisms Ring Field.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_ennreal.

(** * 1. The determinant of an invertible matrix *)

Lemma det_inverse_mult `{Funext} {n : nat} (A B : matrix (R := R) n n) (inv : matrix_inverse A B)
  : det A * det B = 1.
Proof. rewrite <- det_mult, (fst inv). exact (det_identity n). Qed.

Lemma abs_det_invertible_pos `{Funext} {n : nat} (A B : matrix (R := R) n n)
  (inv : matrix_inverse A B) : 0 < Rabs (det A).
Proof.
  apply Rabs_pos_lt. intros q. pose proof (det_inverse_mult A B inv) as p. rewrite q in p.
  apply R1_neq_R0. refine (p^ @ _). ring_paths.
Qed.

(** * 2. The change of variables *)

Theorem lintegral_linear `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} (n : nat)
  (A B : matrix (R := R) n n) (inv : matrix_inverse A B)
  (f : (Fin n -> R) -> ennreal) (mf : IsMeasurableMap f)
  : lintegral (lebesgue_vec n) (fun x => f (matrix_apply A x))
    = of_real (/ Rabs (det A)) * lintegral (lebesgue_vec n) f.
Proof.
  refine ((_ : lintegral (epushforward (fun x : Fin n -> R => (matrix_apply A x : Fin n -> R))
                            (lebesgue_vec n)) f
               = lintegral (lebesgue_vec n) (fun x => f (matrix_apply A x)))^
          @ (_ : _ = lintegral (fun E => of_real (/ Rabs (det A)) * lebesgue_vec n E) f) @ _).
  - exact (lintegral_pushforward (fun x : Fin n -> R => (matrix_apply A x : Fin n -> R))
             (lebesgue_vec n) f (IsMeasure0 := ismeasure_lebesgue_vec n)
             (IsMeasurableMap0 := measurable_vec_map_change _ _ _ (measurable_matrix_apply n A))
             (IsMeasurableMap1 := mf)).
  - exact (lintegral_measure_congr _ _
             (fun E mE => lebesgue_vec_linear n A B inv E (measurable_vec_change _ _ mE)) f).
  - pose proof (Rlt_le_incl _ _ (Rinv_pos _ (abs_det_invertible_pos A B inv))) as hc.
    rewrite (of_real_fin _ hc).
    exact (lintegral_measure_scale (lebesgue_vec n) (IsMeasure0 := ismeasure_lebesgue_vec n)
             (_; hc) f (IsMeasurableMap0 := mf)).
Qed.

(** [∫ f(B x) dx = |det A| ∫ f] for the inverse [B] of [A]. *)
Corollary lintegral_linear_image `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} (n : nat)
  (A B : matrix (R := R) n n) (inv : matrix_inverse A B)
  (f : (Fin n -> R) -> ennreal) (mf : IsMeasurableMap f)
  : lintegral (lebesgue_vec n) (fun x => f (matrix_apply B x))
    = of_real (Rabs (det A)) * lintegral (lebesgue_vec n) f.
Proof.
  refine (lintegral_linear n B A (snd inv, fst inv) f mf @ _).
  pose proof (abs_det_invertible_pos B A (snd inv, fst inv)) as hB.
  assert (p : Rabs (det A) * Rabs (det B) = 1).
  { rewrite <- Rabs_mult, (det_inverse_mult A B inv). exact Rabs_R1. }
  apply (ap (fun r => of_real r * _)).
  transitivity (/ Rabs (det B) * (Rabs (det A) * Rabs (det B))).
  - rewrite p. ring_paths.
  - field_paths. apply neq_not_Req. intros q. rewrite q in hB. exact (Rlt_irrefl _ hB).
Qed.
