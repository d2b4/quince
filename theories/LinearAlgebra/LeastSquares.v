(** Least squares over an ordered field with decidable paths. By
    Pythagoras, the orthogonal projection [p] of [b] onto the span of a
    family is the nearest point of the span: for [y] in the span,
    [b - y = (b - p) + (p - y)] with the two terms orthogonal, so
    [|b - p|² ≤ |b - y|²], with equality only at [y = p]. For a matrix
    [A], a vector [x] solves the least-squares problem for [b] when
    the residual sum of squares [rss A b x = |b - A x|²] is least among
    all [|b - A y|²]. Since the image of [A]
    is the span of its columns, the following are equivalent: [x] solves
    the least-squares problem; [A x] is the projection of [b] onto the
    columns; the residual [b - A x] is orthogonal to every column; the
    normal equations [Aᵀ A x = Aᵀ b] hold. Solving [A x = p] by
    elimination computes a least-squares solution.

    Original over section 11's VectorSpace, DotProduct, EuclideanNorm,
    OrthogonalProjection and LinearSystem; the statements are the
    textbook ones, with Mathlib's [norm_sub_sq_eq_norm_sq_add_norm_sq],
    [orthogonalProjection_minimal] and
    [Matrix.transpose_mul_mulVec_eq_iff] (the normal equations) as the
    statement shapes only.

    Contents:
    1. Pythagoras and the nearest point
    2. The normal equations
    3. Least squares
    4. A least-squares solution

    Layer: LinearAlgebra.
    Dependencies: VectorSpace, Solutions, LinearSystem, DotProduct,
    EuclideanNorm, GramSchmidt, OrthogonalProjection; Algebra Subgroup,
    Module, Submodule, FreeModule, Matrix, MatrixRing, MatrixTranspose,
    CRingTactic; Hierarchy Operations, Notations, Orders, Monoid, Ring,
    Field, OrderedRing, OrderedSquares; HoTT Basics, Types,
    Truncations, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring Field OrderedRing
  OrderedSquares.
From Quince.Algebra Require Import Subgroup Module Submodule FreeModule Matrix MatrixRing
  MatrixTranspose CRingTactic.
From Quince.LinearAlgebra Require Import VectorSpace Solutions LinearSystem DotProduct
  EuclideanNorm GramSchmidt OrthogonalProjection.

Local Open Scope hierarchy_scope.

(** The residual sum of squares [|b - A x|²], over any commutative
    ring. *)

Section Residual.

  Context {R : Type} `{IsCommutativeRing R}.

  Definition rss {m n : nat} (A : matrix (R := R) m n) (b : fvec m) (x : fvec n) : R
    := dot (b - matrix_apply A x) (b - matrix_apply A x).

End Residual.

Section LeastSquares.

  Context `{Funext} {F : Type} `{IsOrderedField F} `{!DecidablePaths F}.

  (** * 1. Pythagoras and the nearest point *)

  Lemma dot_plus_self_orth {n : nat} (u v : fvec (R := F) n) (huv : dot u v = 0)
    : dot (u + v) (u + v) = dot u u + dot v v.
  Proof.
    rewrite dot_plus_l, !dot_plus_r, (dot_comm v u), huv. cring_paths.
  Qed.

  (** [b - y] splits as the residual plus a vector of the span. *)
  Lemma orth_proj_split {n k : nat} (vs : Fin k -> fvec (R := F) n) (b y : fvec n)
    (sy : span vs y)
    : dot (b - y) (b - y)
      = dot (b - orth_proj vs b) (b - orth_proj vs b)
        + dot (orth_proj vs b - y) (orth_proj vs b - y).
  Proof.
    set (p := orth_proj vs b).
    refine (ap (fun w => dot w w) (path_forall (b - y) ((b - p) + (p - y)) (fun i => _)) @ _).
    - change (b i - y i = (b i - p i) + (p i - y i)). cring_paths.
    - apply dot_plus_self_orth.
      exact (dot_span_zero vs _ (orth_proj_residual vs b) _
               (subgroup_op_inv (op := plus) (span vs) p y (orth_proj_span vs b) sy)).
  Qed.

  Theorem orth_proj_nearest {n k : nat} (vs : Fin k -> fvec (R := F) n) (b y : fvec n)
    (sy : span vs y)
    : dot (b - orth_proj vs b) (b - orth_proj vs b) ≤ dot (b - y) (b - y).
  Proof.
    rewrite (orth_proj_split vs b y sy).
    refine (transport (fun w => w ≤ _) (monoid_unit_r (op := plus) (unit := zero) _) _).
    exact (ordered_ring_plus_le_l _ _ _ (dot_self_nonneg _)).
  Qed.

  Theorem orth_proj_nearest_unique {n k : nat} (vs : Fin k -> fvec (R := F) n) (b y : fvec n)
    (sy : span vs y) (h : dot (b - y) (b - y) ≤ dot (b - orth_proj vs b) (b - orth_proj vs b))
    : y = orth_proj vs b.
  Proof.
    set (p := orth_proj vs b). rewrite (orth_proj_split vs b y sy) in h.
    pose proof (ordered_ring_plus_le_cancel_l _ _ 0
                  (transport (fun w => _ ≤ w) (monoid_unit_r (op := plus) (unit := zero) _)^ h))
      as h'.
    pose proof (dot_self_zero _ (antisymmetry le _ _ h' (dot_self_nonneg _))) as d.
    apply path_forall; intro i. pose proof (ap (fun v => v i) d) as di.
    change (p i - y i = 0) in di.
    refine (_ @ ap (fun w => w + y i) di^ @ _); cring_paths.
  Qed.

  (** * 2. The normal equations *)

  Definition normal_equations {m n : nat} (A : matrix (R := F) m n) (b : fvec m) (x : fvec n)
    : Type
    := matrix_apply (matrix_transpose A) (matrix_apply A x) = matrix_apply (matrix_transpose A) b.

  Lemma transpose_apply_col {m n : nat} (A : matrix (R := F) m n) (w : fvec m) (j : Fin n)
    : matrix_apply (matrix_transpose A) w j = dot (matrix_col A j) w.
  Proof. reflexivity. Qed.

  Theorem normal_equations_iff_residual {m n : nat} (A : matrix (R := F) m n) (b : fvec m)
    (x : fvec n)
    : normal_equations A b x <-> forall j, dot (b - matrix_apply A x) (matrix_col A j) = 0.
  Proof.
    assert (r : forall j, dot (b - matrix_apply A x) (matrix_col A j)
                          = matrix_apply (matrix_transpose A) b j
                            - matrix_apply (matrix_transpose A) (matrix_apply A x) j).
    { intro j. rewrite !transpose_apply_col, dot_plus_l, dot_neg_l, !(dot_comm _ (matrix_col A j)).
      reflexivity. }
    split.
    - intros e j. refine (r j @ _). rewrite (ap (fun v => v j) e).
      exact (group_inv_r (op := plus) _).
    - intro h. apply path_forall; intro j. pose proof ((r j)^ @ h j) as d.
      symmetry.
      refine (_ @ ap (fun w => w + matrix_apply (matrix_transpose A) (matrix_apply A x) j) d
                @ monoid_unit_l (op := plus) _).
      cring_paths.
  Qed.

  (** * 3. Least squares *)

  Definition least_squares {m n : nat} (A : matrix (R := F) m n) (b : fvec m) (x : fvec n)
    : Type
    := forall y : fvec n, rss A b x ≤ rss A b y.

  Lemma span_matrix_apply {m n : nat} (A : matrix (R := F) m n) (y : fvec n)
    : span (matrix_col A) (matrix_apply A y).
  Proof. exact (fst (image_matrix_apply A _) (tr (y; idpath))). Qed.

  Theorem least_squares_iff_proj {m n : nat} (A : matrix (R := F) m n) (b : fvec m)
    (x : fvec n)
    : least_squares A b x <-> matrix_apply A x = orth_proj (matrix_col A) b.
  Proof.
    split.
    - intro h. pose proof (snd (image_matrix_apply A _) (orth_proj_span (matrix_col A) b)) as s.
      strip_truncations. destruct s as [y e].
      apply (orth_proj_nearest_unique _ b _ (span_matrix_apply A x)).
      exact (transport (fun w => _ ≤ dot (b - w) (b - w)) e (h y)).
    - intros e y. unfold rss. rewrite e. exact (orth_proj_nearest _ b _ (span_matrix_apply A y)).
  Qed.

  Theorem least_squares_iff_normal {m n : nat} (A : matrix (R := F) m n) (b : fvec m)
    (x : fvec n)
    : least_squares A b x <-> normal_equations A b x.
  Proof.
    refine (iff_compose (least_squares_iff_proj A b x) _).
    refine (iff_compose _ (iff_inverse (normal_equations_iff_residual A b x))).
    split.
    - intros e j. rewrite e. exact (orth_proj_residual _ b j).
    - intro h. exact (orth_proj_unique _ b _ (span_matrix_apply A x) h).
  Qed.

End LeastSquares.

(** * 4. A least-squares solution

    Solving [A x = p] for the projection [p] needs no order, so the
    solution computes over any field with decidable paths. *)

Section Solve.

  Context `{Funext} {F : Type} `{IsDecField F} `{!DecidablePaths F}.

  Definition least_squares_solve {m n : nat} (A : matrix (R := F) m n) (b : fvec m)
    : {x : fvec n & matrix_apply A x = orth_proj (matrix_col A) b}.
  Proof.
    destruct (solutions_dec A (orth_proj (matrix_col A) b)) as [s | ns]; [exact s |].
    elim (Trunc_rec ns (snd (image_matrix_apply A _) (orth_proj_span (matrix_col A) b))).
  Defined. (* data: its value is computed with *)

End Solve.

Corollary least_squares_exists `{Funext} {F : Type} `{IsOrderedField F} `{!DecidablePaths F}
  {m n : nat} (A : matrix (R := F) m n) (b : fvec m) : {x : fvec n & least_squares A b x}.
Proof.
  exact ((least_squares_solve A b).1;
         snd (least_squares_iff_proj A b _) (least_squares_solve A b).2).
Qed.

(** Over the two-element field: for the single column [e₁] and
    [b = e₁ + e₂], the residual of [x = 0] is [|b|² = 1 + 1 = 0], and
    the computed solution is [x = 1]. *)

Section Bool.

  Local Existing Instances plus_bool_xor mult_bool_and' zero_bool one_bool neg_bool inv_bool
    isdecfield_bool.

  Example rss_bool
    : rss (fun (i : Fin 2) (_ : Fin 1) => fbasis 2 (inl (inr tt)) i) (fun _ => true) (fun _ => false)
      = false
    := idpath.

  Example least_squares_solve_bool `{Funext}
    : (least_squares_solve (fun (i : Fin 2) (_ : Fin 1) => fbasis 2 (inl (inr tt)) i)
         (fun _ => true)).1 (inr tt) = true
    := idpath.

End Bool.
