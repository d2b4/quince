(** Positive semidefinite matrices and the covariance matrix. Over an
    ordered field a matrix [A] is positive semidefinite when it is
    symmetric and its quadratic form [v ↦ v · A v] is non-negative. A diagonal matrix with non-negative
    entries is positive semidefinite, and so is [Bᵀ W B] whenever [W]
    is, since [v · Bᵀ W B v = (B v) · W (B v)]; in particular the Gram
    matrix is. The covariance matrix of finitely many points [x_k] with
    non-negative weights [w_k] is [Dᵀ diag(w) D], where the rows of [D]
    are the deviations [x_k - μ] from the weighted mean [μ = Σ w_k x_k];
    its entries are [Σ_k w_k (x_k i - μ i) (x_k j - μ j)], and it is
    positive semidefinite. The sample covariance, with the weights
    [1 / N], is a case.

    Original over section 9's MatrixTranspose and section 11's
    Symmetric, DotProduct and EuclideanNorm; the statements are the
    textbook ones, with Mathlib's [Matrix.PosSemidef],
    [Matrix.posSemidef_conjTranspose_mul_self] and
    [Matrix.PosSemidef.conjTranspose_mul_mul_same] as the statement
    shapes only.

    Contents:
    1. The covariance matrix
    2. Positive semidefinite matrices
    3. Over the two-element field

    Layer: LinearAlgebra.
    Dependencies: Symmetric, DotProduct, EuclideanNorm, LinearMap; Algebra
    Module, FreeModule, PairSums, Matrix, MatrixRing, MatrixTranspose,
    CRingTactic; Combinatorics ListSum, FiniteSum, FiniteSumRing; Hierarchy
    Operations, Notations, Orders, Monoid, Ring, Field, OrderedRing,
    OrderedField, OrderedSquares; HoTT Basics, Types, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring Field OrderedRing
  OrderedField OrderedSquares.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.Algebra Require Import Module FreeModule PairSums Matrix MatrixRing MatrixTranspose
  CRingTactic.
From Quince.LinearAlgebra Require Import LinearMap Symmetric DotProduct EuclideanNorm.

Local Open Scope hierarchy_scope.

(** * 1. The covariance matrix

    The weighted mean, the matrix of deviations from it, and the
    covariance matrix [Dᵀ diag(w) D], over any commutative ring. *)

Section CovarianceDef.

  Context {R : Type} `{IsCommutativeRing R}.

  Definition weighted_mean {N n : nat} (w : Fin N -> R) (xs : Fin N -> fvec (R := R) n)
    : fvec n
    := fun i => sum_fin N (fun k => w k * xs k i).

  Definition deviations {N n : nat} (w : Fin N -> R) (xs : Fin N -> fvec (R := R) n)
    : matrix N n
    := fun k i => xs k i - weighted_mean w xs i.

  Definition covariance {N n : nat} (w : Fin N -> R) (xs : Fin N -> fvec (R := R) n)
    : matrix n n
    := matrix_mult (matrix_transpose (deviations w xs))
         (matrix_mult (matrix_diag w) (deviations w xs)).

  (** The sample covariance of [N + 1] points, each with weight
      [1 / (N + 1)]. *)

  Definition sample_covariance `{Inv R} {N n : nat} (xs : Fin (S N) -> fvec (R := R) n)
    : matrix n n
    := covariance (fun _ => / of_nat (S N)) xs.

  Context `{Funext}.

  Lemma matrix_diag_mult_l {m n : nat} (w : fvec (R := R) m) (B : matrix m n)
    : matrix_mult (matrix_diag w) B = fun k j => w k * B k j.
  Proof.
    apply path_forall; intro k; apply path_forall; intro j. unfold matrix_mult, matrix_diag.
    refine (sum_fin_single m _ k _ @ _).
    - intros l q. rewrite (kronecker_neq m k l (fun p => q p^)), ring_mult_0_r.
      exact (ring_mult_0_l _).
    - rewrite kronecker_refl, (monoid_unit_r (op := mult) (w k)). reflexivity.
  Qed.

  Theorem covariance_at {N n : nat} (w : Fin N -> R) (xs : Fin N -> fvec (R := R) n) (i j : Fin n)
    : covariance w xs i j
      = sum_fin N (fun k => w k * ((xs k i - weighted_mean w xs i)
                                   * (xs k j - weighted_mean w xs j))).
  Proof.
    unfold covariance. rewrite matrix_diag_mult_l.
    apply sum_fin_ext; intro k. unfold matrix_transpose, deviations. cring_paths.
  Qed.

End CovarianceDef.

(** * 2. Positive semidefinite matrices *)

Section Semidefinite.

  Context `{Funext} {F : Type} `{IsOrderedField F}.

  Definition quad_form {n : nat} (A : matrix (R := F) n n) (v : fvec n) : F
    := dot v (matrix_apply A v).

  Example quad_form_at {n : nat} (A : matrix (R := F) n n) (v : fvec n)
    : quad_form A v = sum_fin n (fun i => v i * sum_fin n (fun j => A i j * v j)) := idpath.

  Definition matrix_psd {n : nat} (A : matrix (R := F) n n) : Type
    := matrix_symmetric A * forall v, 0 ≤ quad_form A v.

  Lemma quad_form_congr {m n : nat} (B : matrix (R := F) m n) (W : matrix m m) (v : fvec n)
    : quad_form (matrix_mult (matrix_transpose B) (matrix_mult W B)) v
      = quad_form W (matrix_apply B v).
  Proof.
    unfold quad_form. rewrite !matrix_apply_mult.
    exact (dot_matrix_apply B v _)^.
  Qed.

  Lemma matrix_apply_diag {n : nat} (w v : fvec (R := F) n)
    : matrix_apply (matrix_diag w) v = fun i => w i * v i.
  Proof.
    apply path_forall; intro i. unfold matrix_apply, matrix_diag.
    refine (sum_fin_single n _ i _ @ _).
    - intros l q. rewrite (kronecker_neq n i l (fun p => q p^)), ring_mult_0_r.
      exact (ring_mult_0_l _).
    - rewrite kronecker_refl, (monoid_unit_r (op := mult) (w i)). reflexivity.
  Qed.

  Lemma quad_form_diag {n : nat} (w v : fvec (R := F) n)
    : quad_form (matrix_diag w) v = sum_fin n (fun i => w i * (v i * v i)).
  Proof.
    unfold quad_form. rewrite matrix_apply_diag.
    apply sum_fin_ext; intro i. cring_paths.
  Qed.

  Theorem psd_diag {n : nat} (w : fvec (R := F) n) (hw : forall i, 0 ≤ w i)
    : matrix_psd (matrix_diag w).
  Proof.
    refine (symmetric_diag w, fun v => _). rewrite quad_form_diag.
    apply sum_fin_nonneg; intro i.
    exact (ordered_ring_mult_nonneg _ _ (hw i) (square_nonneg (v i))).
  Qed.

  Theorem psd_congr {m n : nat} (B : matrix (R := F) m n) (W : matrix m m) (pW : matrix_psd W)
    : matrix_psd (matrix_mult (matrix_transpose B) (matrix_mult W B)).
  Proof.
    refine (symmetric_congr B W (fst pW), fun v => _). rewrite quad_form_congr. exact (snd pW _).
  Qed.

  Theorem psd_identity (n : nat) : matrix_psd (identity_matrix (R := F) n).
  Proof.
    refine (symmetric_identity n, fun v => _). unfold quad_form. rewrite matrix_apply_identity.
    exact (dot_self_nonneg v).
  Qed.

  Theorem gram_psd {m n : nat} (B : matrix (R := F) m n) : matrix_psd (gram B).
  Proof.
    refine (gram_symmetric B, fun v => _). unfold quad_form, gram. rewrite matrix_apply_mult.
    rewrite <- dot_matrix_apply. exact (dot_self_nonneg _).
  Qed.

  Theorem covariance_psd {N n : nat} (w : Fin N -> F) (xs : Fin N -> fvec (R := F) n)
    (hw : forall k, 0 ≤ w k)
    : matrix_psd (covariance w xs).
  Proof. exact (psd_congr _ _ (psd_diag w hw)). Qed.

  Corollary sample_covariance_psd {N n : nat} (xs : Fin (S N) -> fvec (R := F) n)
    : matrix_psd (sample_covariance xs).
  Proof.
    apply covariance_psd; intro k. exact (strict_ordered_ring_lt_le _ _ (inv_pos _ (of_nat_pos N))).
  Qed.

End Semidefinite.

(** * 3. Over the two-element field

    For the three points [e₁], [e₂] and [0] of [Bool²], each with weight
    [1], the mean is [e₁ + e₂] and the deviations are [e₂], [e₁] and
    [e₁ + e₂]; the covariance has diagonal [0] and off-diagonal [1].
    Since [1 + 1 + 1 = 1], the sample covariance is the same matrix. *)

Section Bool.

  Local Existing Instances plus_bool_xor mult_bool_and' zero_bool one_bool neg_bool inv_bool
    isdecfield_bool.

  Definition points_bool : Fin 3 -> fvec (R := Bool) 2
    := fun k => match k with
                | inl (inl (inr tt)) => fbasis 2 (inl (inr tt))
                | inl (inr tt) => fbasis 2 (inr tt)
                | _ => fun _ => false
                end.

  Example weighted_mean_bool
    : (weighted_mean (fun _ => true) points_bool (inl (inr tt)),
       weighted_mean (fun _ => true) points_bool (inr tt)) = (true, true)
    := idpath.

  Example deviations_bool
    : (deviations (fun _ => true) points_bool (inl (inl (inr tt))) (inl (inr tt)),
       deviations (fun _ => true) points_bool (inl (inl (inr tt))) (inr tt)) = (false, true)
    := idpath.

  Example covariance_bool
    : (covariance (fun _ => true) points_bool (inl (inr tt)) (inl (inr tt)),
       covariance (fun _ => true) points_bool (inl (inr tt)) (inr tt)) = (false, true)
    := idpath.

  Example sample_covariance_bool
    : sample_covariance points_bool (inr tt) (inl (inr tt)) = true := idpath.

End Bool.
