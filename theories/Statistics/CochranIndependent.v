(** Cochran's theorem, the independence: for [Y = μ + Z], [Z] a vector
    of independent standard normals, and symmetric [d × d] matrices
    [A₀, …, A_{k-1}] with [Σ Aᵢ = I] and [Σ rank Aᵢ = d], the quadratic
    forms [YᵀAᵢY] are independent ([cochran_independent]).

    CochranBasis gives one orthogonal [Q] and labels [b] with
    [Aᵢ = Q Dᵢ Qᵀ], [Dᵢ] the diagonal of the indicator of [b⁻¹(i)].
    GaussianOrthogonal replaces [Y] by [μ + Q Z], at which
    [YᵀAᵢY = Σ_{b j = i} (Zⱼ + νⱼ)²], [ν = Qᵀμ] ([cochran_form_block]): a
    measurable function of the masked vector of the coordinates labelled
    [i] ([cochran_form_group]), so Probability/IndependentGroup makes
    them independent. The forms are indexed by [nat], as
    [IndependentRVSeq] is, with [0] past [k] ([cochran_forms]).

    This is the step (d3e1) of the route of docs/hints/22-statistics.md
    to Gentle, *Theory of Statistics* (the author's PDF ©2000–2025),
    Theorem 5.13, p. 432; the laws [χ²_{rᵢ}(μᵀAᵢμ)] and the converse
    are later rows.

    Original.

    Contents:
    1. Extending a family past its length
    2. The forms at the rotated vector
    3. Independence

    Layer: Statistics.
    Dependencies: Statistics CochranBasis, GaussianOrthogonal,
    GaussianVector, JointDensity; Probability IndependentGroup,
    Independence, ProbabilityMeasure, RandomVariable, NormalDensity,
    DensityMeasure;
    Measure MeasurableConst, MeasurableReal, MeasurableMap, Borel,
    VecSigma, SigmaAlgebra; LinearAlgebra Symmetric, Semidefinite, DotProduct,
    Householder, RankNullity; Algebra FreeModule, Matrix, MatrixRing,
    MatrixTranspose, PairSums; Combinatorics ListSum, FiniteSum; Reals
    Axioms, Derived, Ring, Order, Inequalities; Hierarchy Fin, FinNat, Operations, Notations,
    Monoid, Ring, Subsets, Projective; HoTT Basics, Types, Truncations,
    ExcludedMiddle, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Fin FinNat Operations Notations Monoid Ring Subsets
  Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities.
From Quince.Combinatorics Require Import ListSum FiniteSum.
From Quince.Algebra Require Import FreeModule Matrix MatrixRing MatrixTranspose PairSums.
From Quince.LinearAlgebra Require Import DotProduct Symmetric Semidefinite Householder RankNullity.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap MeasurableReal MeasurableConst Borel
  VecSigma.
From Quince.Probability Require Import ProbabilityMeasure RandomVariable Independence NormalDensity
  DensityMeasure IndependentGroup.
From Quince.Statistics Require Import JointDensity GaussianVector GaussianOrthogonal CochranBasis.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

#[local] Instance plus_nat_cochran_independent : Plus nat := nat_add.
#[local] Instance zero_nat_cochran_independent : Zero nat := O.

(** * 1. Extending a family past its length *)

Lemma fin_extend_ge {T : Type} (e : T) (n : nat) (a : Fin n -> T) (l : nat) (le : (n <= l)%nat)
  : fin_extend e n a l = e.
Proof.
  induction n as [| n IH]; [reflexivity |]. cbn [fin_extend].
  destruct (dec_paths l n) as [p | _].
  - destruct p. destruct (lt_irrefl l le).
  - exact (IH _ (leq_succ_l le)).
Qed.

(** An index below the length is [fin_to_nat] of a point of [Fin n]. *)
Lemma fin_of_lt (n l : nat) (lt : (l < n)%nat) : {i : Fin n & fin_to_nat i = l}.
Proof. exact (finnat_to_fin (l; lt); ap pr1 (path_finnat_to_fin_to_finnat (l; lt))). Qed.

(** The forms [x ↦ xᵀAᵢx] as a sequence, [0] past [k]. *)
Definition cochran_forms `{Funext} {k d : nat} (A : Fin k -> matrix (R := R) d d)
  : nat -> (Fin d -> R) -> R
  := fin_extend (fun _ => 0) k (fun i => quad_form (A i)).

Lemma cochran_forms_at `{Funext} {k d : nat} (A : Fin k -> matrix (R := R) d d) (i : Fin k)
  : cochran_forms A (fin_to_nat i) = quad_form (A i).
Proof. exact (fin_extend_at _ k _ i). Qed.

Example cochran_forms_past `{Funext} {d : nat} (A : Fin 0 -> matrix (R := R) d d) (y : Fin d -> R)
  : cochran_forms A 3 y = 0
  := idpath.

(** The labels as a sequence, and the forms read off the masked
    vectors: [w ↦ Σ_{b j = l} (wⱼ + νⱼ)²]. *)
Definition cochran_labels {k d : nat} (b : Fin d -> Fin k) : nat -> nat
  := fin_extend 0%nat d (fun j => fin_to_nat (b j)).

Definition cochran_block `{Funext} {k d : nat} (b : Fin d -> Fin k) (nu : Fin d -> R) (l : nat)
  (w : Fin d -> R) : R
  := sum_fin d (fun j => if dec (cochran_labels b (fin_to_nat j) = l)
                         then (w j + nu j) * (w j + nu j) else 0).

Example cochran_labels_at (b : Fin 1 -> Fin 2) (e : b (inr tt) = inr tt)
  : cochran_labels b 0 = 1%nat
  := ap fin_to_nat e.

Example cochran_block_empty `{Funext} {k : nat} (b : Fin 0 -> Fin k) (nu w : Fin 0 -> R) (l : nat)
  : cochran_block b nu l w = 0
  := idpath.

(** * 2. The forms at the rotated vector *)

Section Forms.

  Context `{Univalence} `{ExcludedMiddle}.

  Lemma measurable_quad_form {n : nat} (A : matrix (R := R) n n) : IsMeasurableMap (quad_form A).
  Proof.
    change (IsMeasurableMap
              (fun v : Fin n -> R => sum_fin n (fun i => v i * sum_fin n (fun j => A i j * v j)))).
    apply measurable_sum_fin_real. intros i.
    pose proof (measurable_vec_coord n i).
    assert (IsMeasurableMap (fun v : Fin n -> R => sum_fin n (fun j => A i j * v j))).
    { apply measurable_sum_fin_real. intros j.
      pose proof (measurable_vec_coord n j).
      pose proof (measurable_const_map (X := Fin n -> R) (A i j)).
      exact (measurable_real_mult (fun _ => A i j) (fun v => v j)). }
    exact (measurable_real_mult (fun v => v i) _).
  Qed.

  Lemma measurable_cochran_forms {k d : nat} (A : Fin k -> matrix (R := R) d d) (l : nat)
    : IsMeasurableMap (cochran_forms A l).
  Proof.
    unfold cochran_forms. destruct (dec (l < k)%nat) as [lt | nl].
    - destruct (fin_of_lt k l lt) as [i p]. destruct p.
      rewrite fin_extend_at. exact (measurable_quad_form (A i)).
    - rewrite (fin_extend_ge _ k _ l (fst geq_iff_not_lt nl)). exact (measurable_const_map 0).
  Qed.

  (** At [y = Q z + μ], the form of [Q Dᵢ Qᵀ] is [Σ_{b j = i} (zⱼ + νⱼ)²]. *)
  Lemma cochran_form_block {k d : nat} (Q : matrix (R := R) d d) (hQ : matrix_orthogonal Q)
    (b : Fin d -> Fin k) (i : Fin k) (mu z : Fin d -> R)
    : quad_form (matrix_mult Q (matrix_mult (matrix_diag (fun j => kronecker k (b j) i))
                                  (matrix_transpose Q)))
        (vec_affine Q mu z)
      = sum_fin d (fun j => kronecker k (b j) i
                             * ((z j + matrix_apply (matrix_transpose Q) mu j)
                                * (z j + matrix_apply (matrix_transpose Q) mu j))).
  Proof.
    change Q with (matrix_transpose (matrix_transpose Q)) at 1.
    rewrite quad_form_congr, quad_form_diag.
    assert (e : matrix_apply (matrix_transpose Q) (vec_affine Q mu z)
                = z + matrix_apply (matrix_transpose Q) mu).
    { change (vec_affine Q mu z) with (matrix_apply Q z + mu).
      rewrite matrix_apply_plus, <- matrix_apply_mult, hQ, matrix_apply_identity. reflexivity. }
    rewrite e. reflexivity.
  Qed.

End Forms.

(** * 3. Independence *)

Section Independent.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (Z : nat -> X -> R) (hm : forall k, IsMeasurableMap (Z k)) (hi : IndependentRVSeq P Z)
    (hZ : forall k, law P (Z k) = dprob (normal_density 0 1 Rlt_0_1)).

  #[local] Existing Instance R_decpaths.

  Lemma measurable_cochran_block {k d : nat} (b : Fin d -> Fin k) (nu : Fin d -> R) (l : nat)
    : IsMeasurableMap (cochran_block b nu l).
  Proof.
    apply measurable_sum_fin_real. intros j.
    destruct (dec (cochran_labels b (fin_to_nat j) = l)).
    - pose proof (measurable_vec_coord d j).
      pose proof (measurable_const_map (X := Fin d -> R) (nu j)).
      pose proof (measurable_real_plus (fun w : Fin d -> R => w j) (fun _ => nu j)).
      exact (measurable_real_mult (fun w : Fin d -> R => w j + nu j) (fun w => w j + nu j)).
    - exact (measurable_const_map 0).
  Qed.

  Lemma cochran_form_group {k d : nat} (A : Fin k -> matrix (R := R) d d)
    (Q : matrix (R := R) d d) (hQ : matrix_orthogonal Q) (b : Fin d -> Fin k)
    (hA : forall i, A i = matrix_mult Q (matrix_mult (matrix_diag (fun j => kronecker k (b j) i))
                                                    (matrix_transpose Q)))
    (mu : Fin d -> R) (l : nat) (x : X)
    : cochran_forms A l (gauss_affine Q mu Z x)
      = cochran_block b (matrix_apply (matrix_transpose Q) mu) l
          (group_vec Z (cochran_labels b) d l x).
  Proof.
    set (nu := matrix_apply (matrix_transpose Q) mu).
    unfold cochran_block, group_vec. set (c := cochran_labels b).
    assert (eg : forall j,
               (if dec (c (fin_to_nat j) = l)
                then ((if dec (c (fin_to_nat j) = l) then Z (fin_to_nat j) x else 0) + nu j)
                     * ((if dec (c (fin_to_nat j) = l) then Z (fin_to_nat j) x else 0) + nu j)
                else 0)
               = if dec (fin_to_nat (b j) = l)
                 then (rv_vec Z d x j + nu j) * (rv_vec Z d x j + nu j) else 0).
    { intros j. unfold c, cochran_labels. rewrite fin_extend_at.
      destruct (dec (fin_to_nat (b j) = l)); reflexivity. }
    rewrite (sum_fin_ext _ _ _ eg). clear eg.
    unfold cochran_forms, gauss_affine. destruct (dec (l < k)%nat) as [lt | nl].
    - destruct (fin_of_lt k l lt) as [i p]. destruct p.
      rewrite fin_extend_at, (hA i), cochran_form_block; [| exact hQ].
      apply sum_fin_ext. intros j. destruct (dec (fin_to_nat (b j) = fin_to_nat i)) as [p | np].
      + rewrite (fin_to_nat_inj _ _ p), kronecker_refl. unfold nu. ring_paths.
      + rewrite (kronecker_neq k (b j) i (fun q => np (ap fin_to_nat q))). unfold nu. ring_paths.
    - rewrite (fin_extend_ge _ k _ l (fst geq_iff_not_lt nl)).
      refine (_ @ (sum_fin_ext d _ _ (fun j => _))).
      + exact (sum_fin_zero d)^.
      + destruct (dec (fin_to_nat (b j) = l)) as [p | _]; [| reflexivity].
        destruct p. destruct (nl (is_bounded_fin_to_nat (b j))).
  Qed.

  (** Cochran's theorem, the independence (Gentle, Theorem 5.13). *)
  Theorem cochran_independent {k d : nat} (A : Fin k -> matrix (R := R) d d)
    (hs : forall i, matrix_symmetric (A i))
    (hsum : forall u v, sum_fin k (fun i => A i u v) = identity_matrix d u v)
    (hr : sum_fin k (fun i => matrix_rank (A i)) = d) (mu : Fin d -> R)
    : IndependentRVSeq P
        (fun l x => cochran_forms A l (gauss_affine (identity_matrix d) mu Z x)).
  Proof.
    destruct (cochran_basis A hs hsum hr) as [Q [b [[hQ hA] _]]].
    apply (independent_gauss_rotate P Z hm hi hZ Q hQ mu _ (measurable_cochran_forms A)).
    assert (e : (fun l x => cochran_forms A l (gauss_affine Q mu Z x))
                = (fun l x => cochran_block b (matrix_apply (matrix_transpose Q) mu) l
                                (group_vec Z (cochran_labels b) d l x))).
    { apply path_forall; intros l. apply path_forall; intros x.
      exact (cochran_form_group A Q hQ b hA mu l x). }
    rewrite e.
    refine (independent_group_map P Z hm hi (cochran_labels b) d _ _).
    - exact HasTrChoice0.
    - exact (measurable_cochran_block b _).
  Qed.

End Independent.
