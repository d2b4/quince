(** Multiple linear regression in matrix form. A design matrix [X]
    with [m] observations of [p] regressors and a response [y] give the
    residual sum of squares [rss X y β = |y - X β|²] of a coefficient
    vector [β]. When the Gram matrix [Xᵀ X] has an inverse [M], the
    ordinary least-squares estimate is [β̂ = M Xᵀ y] and the hat matrix
    is [H = X M Xᵀ]. Then [β̂] solves the normal equations
    [Xᵀ X β̂ = Xᵀ y], so it minimises the residual sum of squares, and it
    is the only minimiser. The hat matrix maps [y] to the fitted values
    [X β̂], the orthogonal projection of [y] onto the columns of [X]; it
    is symmetric, because the inverse of the symmetric [Xᵀ X] is
    symmetric, and idempotent, because [M Xᵀ X = I]. Without the
    inverse, section 11's least-squares solution still minimises.

    The estimate and the hat matrix are defined over any commutative
    ring, the inverse given; the minimisation needs an ordered field
    with decidable paths.

    Original over section 11's LinearMap, DotProduct and LeastSquares;
    the statements are the textbook ones, with Mathlib's
    [Matrix.transpose_mul_mulVec_eq_iff], [Matrix.transpose_nonsing_inv]
    and [Matrix.IsHermitian] as the statement shapes only.

    Contents:
    1. The residual sum of squares, the estimate and the hat matrix
    2. The inverse of a symmetric matrix
    3. The hat matrix
    4. The estimate minimises the residual sum of squares
    5. Over the two-element field

    Layer: Statistics.
    Dependencies: LinearAlgebra VectorSpace, LinearMap, DotProduct,
    OrthogonalProjection, LeastSquares; Algebra Module, FreeModule,
    Matrix, MatrixRing, MatrixTranspose; Hierarchy Operations,
    Notations, Orders, Monoid, Ring, Field, OrderedRing; HoTT Basics,
    Types, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring Field OrderedRing.
From Quince.Algebra Require Import Module FreeModule Matrix MatrixRing MatrixTranspose.
From Quince.LinearAlgebra Require Import VectorSpace LinearMap DotProduct OrthogonalProjection
  LeastSquares.

Local Open Scope hierarchy_scope.

Section Regression.

  Context {R : Type} `{IsCommutativeRing R}.

  (** * 1. The residual sum of squares, the estimate and the hat matrix *)

  Definition rss {m p : nat} (X : matrix (R := R) m p) (y : fvec m) (β : fvec p) : R
    := dot (y - matrix_apply X β) (y - matrix_apply X β).

  Definition gram {m p : nat} (X : matrix (R := R) m p) : matrix p p
    := matrix_mult (matrix_transpose X) X.

  (** The estimate and the hat matrix for a given inverse [M] of the
      Gram matrix. *)

  Definition ols {m p : nat} (X : matrix (R := R) m p) (M : matrix p p) (y : fvec m) : fvec p
    := matrix_apply (matrix_mult M (matrix_transpose X)) y.

  Definition hat {m p : nat} (X : matrix (R := R) m p) (M : matrix p p) : matrix m m
    := matrix_mult X (matrix_mult M (matrix_transpose X)).

  Context `{Funext}.

  (** * 2. The inverse of a symmetric matrix *)

  Lemma gram_symmetric {m p : nat} (X : matrix (R := R) m p)
    : matrix_transpose (gram X) = gram X.
  Proof. exact (matrix_transpose_mult _ _). Qed.

  Theorem matrix_inverse_symmetric {n : nat} (A M : matrix (R := R) n n)
    (sA : matrix_transpose A = A) (inv : matrix_inverse A M)
    : matrix_transpose M = M.
  Proof.
    refine ((matrix_mult_identity_r _)^ @ _).
    refine (ap (matrix_mult _) (fst inv)^ @ _).
    refine (matrix_mult_assoc _ _ _ @ _).
    refine (_ @ matrix_mult_identity_l M).
    apply (ap (fun B => matrix_mult B M)).
    refine (ap (fun B => matrix_mult _ B) sA^ @ _).
    refine ((matrix_transpose_mult A M)^ @ _).
    refine (ap matrix_transpose (fst inv) @ _).
    exact (matrix_transpose_identity n).
  Qed.

  (** * 3. The hat matrix *)

  Section Hat.

    Context {m p : nat} (X : matrix (R := R) m p) (M : matrix p p)
      (inv : matrix_inverse (gram X) M).

    Lemma hat_apply (y : fvec m) : matrix_apply (hat X M) y = matrix_apply X (ols X M y).
    Proof. exact (matrix_apply_mult _ _ _). Qed.

    Theorem hat_symmetric : matrix_transpose (hat X M) = hat X M.
    Proof.
      unfold hat. refine (matrix_transpose_mult _ _ @ _).
      refine (ap (fun B => matrix_mult B _) (matrix_transpose_mult M _) @ _).
      refine (ap (fun B => matrix_mult (matrix_mult X B) _)
                (matrix_inverse_symmetric _ M (gram_symmetric X) inv) @ _).
      exact (matrix_mult_assoc _ _ _)^.
    Qed.

    Theorem hat_idempotent : matrix_mult (hat X M) (hat X M) = hat X M.
    Proof.
      unfold hat. refine ((matrix_mult_assoc _ _ _)^ @ _). apply (ap (matrix_mult X)).
      refine (matrix_mult_assoc _ _ _ @ _).
      refine (ap (fun B => matrix_mult B _) (matrix_mult_assoc _ _ _)^ @ _).
      refine (ap (fun B => matrix_mult B _) (snd inv) @ _).
      exact (matrix_mult_identity_l _).
    Qed.

    (** The estimate solves the normal equations [Xᵀ X β̂ = Xᵀ y], and
        is their only solution. *)

    Theorem ols_gram (y : fvec m)
      : matrix_apply (gram X) (ols X M y) = matrix_apply (matrix_transpose X) y.
    Proof.
      unfold ols. refine ((matrix_apply_mult _ _ _)^ @ _).
      refine (ap (fun B => matrix_apply B y) (matrix_mult_assoc _ M _) @ _).
      refine (ap (fun B => matrix_apply (matrix_mult B _) y) (fst inv) @ _).
      exact (ap (fun B => matrix_apply B y) (matrix_mult_identity_l _)).
    Qed.

    Theorem ols_gram_unique (y : fvec m) (β : fvec p)
      (e : matrix_apply (gram X) β = matrix_apply (matrix_transpose X) y)
      : β = ols X M y.
    Proof.
      refine ((matrix_apply_identity β)^ @ _).
      refine (ap (fun B => matrix_apply B β) (snd inv)^ @ _).
      refine (matrix_apply_mult _ _ _ @ _).
      refine (ap (matrix_apply M) e @ _).
      exact (matrix_apply_mult _ _ _)^.
    Qed.

  End Hat.

End Regression.

(** * 4. The estimate minimises the residual sum of squares *)

Section Minimise.

  Context `{Funext} {F : Type} `{IsOrderedField F} `{!DecidablePaths F}.

  Lemma normal_equations_gram {m p : nat} (X : matrix (R := F) m p) (y : fvec m) (β : fvec p)
    : normal_equations X y β <-> matrix_apply (gram X) β = matrix_apply (matrix_transpose X) y.
  Proof.
    unfold normal_equations, gram. rewrite matrix_apply_mult. exact (idmap, idmap).
  Qed.

  (** Some coefficient vector minimises the residual sum of squares,
      whether or not the Gram matrix is invertible. *)

  Corollary rss_minimum_exists {m p : nat} (X : matrix (R := F) m p) (y : fvec m)
    : {β : fvec p & forall β', rss X y β ≤ rss X y β'}.
  Proof. exact (least_squares_exists X y). Defined.

  Section Inverse.

    Context {m p : nat} (X : matrix (R := F) m p) (M : matrix p p)
      (inv : matrix_inverse (gram X) M).

    Theorem ols_normal (y : fvec m) : normal_equations X y (ols X M y).
    Proof. exact (snd (normal_equations_gram X y _) (ols_gram X M inv y)). Qed.

    Theorem ols_minimises (y : fvec m) (β : fvec p) : rss X y (ols X M y) ≤ rss X y β.
    Proof. exact (snd (least_squares_iff_normal X y _) (ols_normal y) β). Qed.

    Theorem ols_unique (y : fvec m) (β : fvec p) (h : forall β', rss X y β ≤ rss X y β')
      : β = ols X M y.
    Proof.
      apply (ols_gram_unique X M inv y β).
      exact (fst (normal_equations_gram X y β) (fst (least_squares_iff_normal X y β) h)).
    Qed.

    (** The fitted values [H y] are the projection of [y] onto the
        columns of [X], and the residual [y - H y] is orthogonal to each
        column. *)

    Theorem hat_proj (y : fvec m) : matrix_apply (hat X M) y = orth_proj (matrix_col X) y.
    Proof.
      refine (hat_apply X M y @ _).
      exact (fst (least_squares_iff_proj X y _) (ols_minimises y)).
    Qed.

    Theorem hat_residual (y : fvec m) (j : Fin p)
      : dot (y - matrix_apply (hat X M) y) (matrix_col X j) = 0.
    Proof. rewrite hat_proj. exact (orth_proj_residual _ y j). Qed.

  End Inverse.

End Minimise.

(** * 5. Over the two-element field

    The design is the single column [e₁] of two observations, whose
    Gram matrix is the identity; the hat matrix projects onto the first
    coordinate. For [y = e₁ + e₂] the estimate is [1], and the residual
    sum of squares of the zero coefficient is [|y|² = 1 + 1 = 0]. *)

Section Bool.

  Local Existing Instances plus_bool_xor mult_bool_and' zero_bool one_bool neg_bool inv_bool
    isdecfield_bool.

  Definition design_bool : matrix (R := Bool) 2 1 := fun i _ => fbasis 2 (inl (inr tt)) i.

  Example gram_bool : gram design_bool (inr tt) (inr tt) = true := idpath.

  Example ols_bool : ols design_bool (identity_matrix 1) (fun _ => true) (inr tt) = true
    := idpath.

  Example hat_bool
    : (hat design_bool (identity_matrix 1) (inl (inr tt)) (inl (inr tt)),
       hat design_bool (identity_matrix 1) (inl (inr tt)) (inr tt),
       hat design_bool (identity_matrix 1) (inr tt) (inr tt)) = (true, false, false)
    := idpath.

  Example rss_bool : rss design_bool (fun _ => true) (fun _ => false) = false := idpath.

End Bool.
