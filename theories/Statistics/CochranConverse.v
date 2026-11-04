(** Cochran's theorem, the converse: for [Y = μ + Z], [Z] a vector of
    independent standard normals, and [d × d] matrices [A₀, …, A_{k-1}]
    with [Σ Aᵢ = I], if each form [YᵀAᵢY] has a noncentral law
    [χ²_{rᵢ}(μᵀAᵢμ)], then [Σ rᵢ = d] ([cochran_converse]).

    The proof compares means. By NoncentralMean, [E YᵀAᵢY = rᵢ + μᵀAᵢμ];
    the forms add up to [YᵀY] ([quad_form_sum], [quad_form_identity]),
    whose mean is [d + μᵀμ], and the [μᵀAᵢμ] add up to [μᵀμ]. So
    [Σ rᵢ = d] as reals, hence as naturals ([INR_inj]). Neither the
    independence of the forms nor the symmetry of the [Aᵢ] is used.
    With Statistics/CochranLaw, whose laws have [rᵢ = rank Aᵢ], this
    gives Gentle's "if and only if".

    Original, following Gentle, *Theory of Statistics* (the author's PDF
    ©2000–2025), Theorem 5.13, p. 432, for the statement. This is the
    step (d3e3) of the route of docs/hints/22-statistics.md.

    Contents:
    1. Sums of quadratic forms
    2. Naturals as reals
    3. The converse

    Layer: Statistics.
    Dependencies: Statistics NoncentralMean, NoncentralChiSquared,
    GaussianOrthogonal, GaussianVector, CochranIndependent; Probability
    LebesgueExpectation, RandomVariable, Independence, NormalDensity,
    DensityMeasure, ProbabilityMeasure; Measure Integrable, MeasurableMap,
    SigmaAlgebra, Borel; LinearAlgebra Semidefinite, DotProduct; Algebra
    FreeModule, Matrix, MatrixRing; Combinatorics ListSum, FiniteSum,
    FiniteSumRing; Reals Axioms, Derived, Ring, Order, Inequalities,
    Archimedean; Hierarchy Fin, Operations, Notations, Subsets,
    Projective; HoTT Basics, Types, ExcludedMiddle, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Fin Operations Notations Subsets Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Archimedean.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.Algebra Require Import FreeModule Matrix MatrixRing.
From Quince.LinearAlgebra Require Import DotProduct Semidefinite.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel Integrable.
From Quince.Probability Require Import ProbabilityMeasure RandomVariable Independence
  NormalDensity DensityMeasure LebesgueExpectation.
From Quince.Statistics Require Import GaussianVector GaussianOrthogonal NoncentralChiSquared
  CochranIndependent NoncentralMean.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

#[local] Instance plus_nat_cochran_converse : Plus nat := nat_add.
#[local] Instance zero_nat_cochran_converse : Zero nat := O.

(** * 1. Sums of quadratic forms *)

Lemma quad_form_sum {k d : nat} (A : Fin k -> matrix (R := R) d d) (v : Fin d -> R)
  : sum_fin k (fun i => quad_form (A i) v)
    = quad_form (fun u w => sum_fin k (fun i => A i u w)) v.
Proof.
  unfold quad_form, dot, matrix_apply.
  rewrite sum_fin_swap. apply sum_fin_ext. intros u.
  rewrite <- sum_fin_mult_l. apply ap.
  rewrite sum_fin_swap. apply sum_fin_ext. intros w.
  exact (sum_fin_mult_r _ _ _)^.
Qed.

Lemma quad_form_identity `{Funext} {d : nat} (v : Fin d -> R)
  : quad_form (identity_matrix d) v = dot v v.
Proof. unfold quad_form. rewrite matrix_apply_identity. reflexivity. Qed.

(** * 2. Naturals as reals *)

Lemma INR_sum_fin (k : nat) (r : Fin k -> nat)
  : INR (sum_fin k r) = sum_fin k (fun i => INR (r i)).
Proof.
  induction k as [| k IH].
  - rewrite INR_of_nat. reflexivity.
  - cbn [sum_fin]. refine (INR_add _ _ @ _). rewrite IH. reflexivity.
Qed.

Lemma INR_inj (n m : nat) (e : INR n = INR m) : n = m.
Proof.
  destruct (dec (n < m)%nat) as [l | nl].
  - destruct (Rlt_irrefl _ (transport (fun t => t < INR m) e (INR_lt _ _ l))).
  - destruct (dec (m < n)%nat) as [l' | nl'].
    + destruct (Rlt_irrefl _ (transport (fun t => INR m < t) e (INR_lt _ _ l'))).
    + exact (leq_antisym (fst geq_iff_not_lt nl') (fst geq_iff_not_lt nl)).
Qed.

Example INR_sum_fin_two : INR (sum_fin 2 (fun _ => 3%nat)) = INR 3 + INR 3.
Proof. rewrite INR_sum_fin. cbn [sum_fin]. ring_paths. Qed.

(** * 3. The converse *)

Section Converse.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (Z : nat -> X -> R) (hm : forall k, IsMeasurableMap (Z k)) (hi : IndependentRVSeq P Z)
    (hZ : forall k, law P (Z k) = dprob (normal_density 0 1 Rlt_0_1)).

  Lemma measurable_form_at {d : nat} (A : matrix (R := R) d d) (mu : Fin d -> R)
    : IsMeasurableMap (fun x => quad_form A (gauss_affine (identity_matrix d) mu Z x)).
  Proof.
    intros E mE.
    exact (measurable_gauss_affine Z hm (identity_matrix d) mu _ (measurable_quad_form A E mE)).
  Qed.

  (** Cochran's theorem, the converse (Gentle, Theorem 5.13). *)
  Theorem cochran_converse {k d : nat} (A : Fin k -> matrix (R := R) d d)
    (hsum : forall u v, sum_fin k (fun i => A i u v) = identity_matrix d u v) (mu : Fin d -> R)
    (r : Fin k -> nat) (m : forall i, Fin (r i) -> R)
    (hl : forall i, dot (m i) (m i) = quad_form (A i) mu)
    (hlaw : forall i E, is_measurable E ->
       pmeasure P (preimage (fun x => quad_form (A i) (gauss_affine (identity_matrix d) mu Z x)) E)
       = nc_chi2 (r i) (m i) E)
    : sum_fin k r = d.
  Proof.
    set (Y := gauss_affine (identity_matrix d) mu Z).
    set (F := fun i x => quad_form (A i) (Y x)).
    (* [E YᵀAᵢY = rᵢ + μᵀAᵢμ], from the law. *)
    assert (hF : forall i, prod (IsIntegrable (pmeasure P) (F i))
                             (expectation P (F i) = INR (r i) + quad_form (A i) mu)).
    { intros i. pose proof (measurable_form_at (A i) mu).
      destruct (nc_chi2_mean P Z hm hi hZ (r i) (m i) (F i) (hlaw i)) as [iF eF].
      exact (iF, eF @ ap (fun t => INR (r i) + t) (hl i)). }
    assert (eI : (fun u w => sum_fin k (fun i => A i u w)) = identity_matrix d).
    { apply path_forall; intros u. apply path_forall; intros w. exact (hsum u w). }
    (* [Σ YᵀAᵢY = YᵀY = Σ (Zⱼ + μⱼ)²]. *)
    assert (eS : (fun x => sum_fin k (fun i => F i x))
                 = (fun x => sum_fin d (fun j => (Z (fin_to_nat j) x + mu j)
                                                 * (Z (fin_to_nat j) x + mu j)))).
    { apply path_forall. intros x. unfold F. rewrite quad_form_sum, eI, quad_form_identity.
      unfold Y, gauss_affine, vec_affine. rewrite matrix_apply_identity. reflexivity. }
    pose proof (expectation_sum_fin P k F (fun i => fst (hF i))) as e1.
    rewrite eS, (nc_chi2_mean_sum P Z hm hZ d mu) in e1.
    rewrite (sum_fin_ext k _ _ (fun i => snd (hF i))), sum_fin_plus, quad_form_sum, eI,
      quad_form_identity in e1.
    apply INR_inj. rewrite INR_sum_fin.
    pose proof (ap (fun t => t + - dot mu mu) e1) as e2. cbn beta in e2.
    refine (_ @ e2^ @ _); ring_paths.
  Qed.

End Converse.
