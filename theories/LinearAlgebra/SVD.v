(** The singular value decomposition of a real matrix, from the spectral
    theorem for [Aᵀ A]. With [Qᵀ (Aᵀ A) Q = diag d] and [eₖ] the columns
    of [Q], the vectors [A eₖ] are pairwise orthogonal with
    [|A eₖ|² = dₖ], so [dₖ ≥ 0]. Put [sₖ = √dₖ] and [fₖ = A eₖ / sₖ]
    when [sₖ ≠ 0], [fₖ = 0] otherwise; then [A eₖ = sₖ fₖ] in both cases,
    and expanding [v = Σ ⟨v, eₖ⟩ eₖ] gives
    [A v = Σ sₖ ⟨v, eₖ⟩ fₖ]. The sum runs over all of [Fin n], zero
    singular values included, so the rank is never counted; the singular
    values come ascending, as the spectral theorem leaves the
    eigenvalues. The square root is a section hypothesis, as in
    EuclideanNorm.

    Original, by the route of docs/hints/11-linear-algebra.md (the
    singular value decomposition, steps 1–4). The statements are those
    of Axler, *Linear Algebra Done Right*, 4th ed. (2024), 7.70 (the
    singular value decomposition, p. 273) and 7.80 (its matrix form,
    p. 277), with the zero singular values kept and the order ascending
    rather than decreasing; the proof of 7.70 is Axler's. The matrix form
    is the full one, [A = G diag(s) Eᵀ] with [E] square and orthogonal
    and the columns of [G], the [fₖ], orthonormal where [s] is positive,
    not 7.80's thin [B D C*], which needs the rank as a size and is
    SVDThin's [svd_thin]; [svd_eigen] is the construction from any
    diagonalising [Q], which SVDThin reuses with the order reversed.

    Contents:
    1. Orthonormal expansions
    2. The eigenvectors of [Aᵀ A]
    3. The singular value decomposition

    Layer: LinearAlgebra.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid Ring
  Field OrderedRing OrderedField CRingTactic.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import Module FreeModule FreeModuleRec Matrix
  MatrixRing MatrixTranspose.
From Quince.Reals Require Import Axioms Order.
From Quince.LinearAlgebra Require Import VectorSpace Dual Symmetric Semidefinite DotProduct
  EuclideanNorm Invertible LeastSquares Householder SpectralSymmetric.

Local Open Scope hierarchy_scope.

(** * 1. Orthonormal expansions *)

Section SVD.

  #[local] Existing Instance R_decpaths.

  Lemma orthogonal_transpose `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (Q : matrix (R := R) n n) (hQ : matrix_orthogonal Q)
    : matrix_orthogonal (matrix_transpose Q).
  Proof.
    unfold matrix_orthogonal. rewrite matrix_transpose_transpose.
    exact (fst (left_inverse_invertible Q (matrix_transpose Q) hQ)).
  Qed.

  (** The converse of [orthogonal_col_dot]: orthonormal columns make an
      orthogonal matrix. *)
  Lemma orthogonal_of_col_dot `{H : Funext} {n : nat} (Q : matrix (R := R) n n)
    (h : forall i j, dot (matrix_col Q i) (matrix_col Q j) = kronecker n i j)
    : matrix_orthogonal Q.
  Proof.
    apply path_forall; intro i. apply path_forall; intro j. exact (h i j).
  Qed.

  (** A matrix applied to [v] through the columns of an orthogonal [Q]. *)
  Lemma matrix_apply_orthonormal `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {m n : nat} (B : matrix (R := R) m n) (Q : matrix n n)
    (hQ : matrix_orthogonal Q) (v : fvec n)
    : matrix_apply B v
      = sum_fin n (fun k => scalar (dot v (matrix_col Q k)) (matrix_apply B (matrix_col Q k))).
  Proof.
    pose proof (fst (left_inverse_invertible Q (matrix_transpose Q) hQ)) as hQ'.
    transitivity (matrix_apply B (matrix_apply (matrix_mult Q (matrix_transpose Q)) v)).
    { rewrite hQ', matrix_apply_identity. reflexivity. }
    rewrite matrix_apply_mult, <- matrix_apply_mult, matrix_apply_columns, fvec_rec_at.
    apply sum_fin_ext; intro k.
    rewrite transpose_apply_col, dot_comm, <- (matrix_apply_fbasis (matrix_mult B Q)),
      matrix_apply_mult, matrix_apply_fbasis.
    reflexivity.
  Qed.

  Lemma orthonormal_expand `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (Q : matrix (R := R) n n) (hQ : matrix_orthogonal Q)
    (v : fvec n) : v = sum_fin n (fun k => scalar (dot v (matrix_col Q k)) (matrix_col Q k)).
  Proof.
    pose proof (matrix_apply_orthonormal (identity_matrix n) Q hQ v) as e.
    rewrite matrix_apply_identity in e. refine (e @ _).
    apply sum_fin_ext; intro k. rewrite matrix_apply_identity. reflexivity.
  Qed.

  (** * 2. The eigenvectors of [Aᵀ A] *)

  Lemma gram_eigen_columns `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {m n : nat} (A : matrix (R := R) m n) (Q : matrix n n) (d : fvec n)
    (hQ : matrix_orthogonal Q)
    (hd : matrix_mult (matrix_transpose Q) (matrix_mult (gram A) Q) = matrix_diag d)
    (i j : Fin n)
    : dot (matrix_apply A (matrix_col Q i)) (matrix_apply A (matrix_col Q j))
      = d i * kronecker n i j.
  Proof.
    rewrite dot_matrix_apply, <- matrix_apply_mult.
    change (matrix_mult (matrix_transpose A) A) with (gram A).
    rewrite (orthogonal_diag_eigen _ Q d hQ hd j), dot_scalar_r, orthogonal_col_dot
      by exact hQ.
    exact (kronecker_mult_swap d i j)^.
  Qed.

  Lemma gram_eigen_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {m n : nat} (A : matrix (R := R) m n) (Q : matrix n n) (d : fvec n)
    (hQ : matrix_orthogonal Q)
    (hd : matrix_mult (matrix_transpose Q) (matrix_mult (gram A) Q) = matrix_diag d)
    (i : Fin n) : 0 ≤ d i.
  Proof.
    pose proof (gram_eigen_columns A Q d hQ hd i i) as h.
    rewrite kronecker_refl, (monoid_unit_r (op := mult)) in h.
    rewrite <- h. exact (dot_self_nonneg _).
  Qed.

  (** * 3. The singular value decomposition *)

  (** [v ↦ Σ sₖ ⟨v, eₖ⟩ fₖ]. *)
  Definition svd_apply {m n : nat} (e : Fin n -> fvec (R := R) n) (f : Fin n -> fvec (R := R) m)
    (s : fvec n) (v : fvec n) : fvec m
    := sum_fin n (fun k => scalar (s k * dot v (e k)) (f k)).

  Example svd_apply_empty {m : nat} (e : Fin 0 -> fvec (R := R) 0) (f : Fin 0 -> fvec m)
    (s v : fvec 0) : svd_apply e f s v = 0 := idpath.

  (** Orthonormal [e], non-negative [s], [f] orthonormal where [s] is
      positive, and [A] acting as [svd_apply]. *)
  Definition is_svd {m n : nat} (A : matrix (R := R) m n) (e : Fin n -> fvec n)
    (f : Fin n -> fvec m) (s : fvec n) : Type
    := ((forall i j, dot (e i) (e j) = kronecker n i j)
        * (forall k, 0 ≤ s k)
        * (forall i j, 0 < s i -> 0 < s j -> dot (f i) (f j) = kronecker n i j)
        * (forall v, matrix_apply A v = svd_apply e f s v))%type.

  Example is_svd_empty `{H : Funext} {m : nat} (A : matrix (R := R) m 0) (e : Fin 0 -> fvec 0)
    (f : Fin 0 -> fvec m) (s : fvec 0) : is_svd A e f s.
  Proof.
    refine (((fun i => Empty_rec i, fun k => Empty_rec k), fun i => Empty_rec i), _).
    intro v. apply path_forall; intro a. exact idpath.
  Qed.

  (** The construction from any orthogonal [Q] that diagonalises
      [Aᵀ A]: [eₖ] the columns of [Q] and [sₖ = √dₖ]. *)
  Lemma svd_eigen `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} (sqrt : R -> R) (sqrt_nonneg : forall x, 0 ≤ sqrt x)
      (sqrt_square : forall x, 0 ≤ x -> sqrt x * sqrt x = x)
      {m n : nat} (A : matrix (R := R) m n) (Q : matrix n n) (d : fvec n)
    (hQ : matrix_orthogonal Q)
    (hd : matrix_mult (matrix_transpose Q) (matrix_mult (gram A) Q) = matrix_diag d)
    : {f : Fin n -> fvec m & is_svd A (matrix_col Q) f (fun k => sqrt (d k))}.
  Proof.
    pose (s := fun k => sqrt (d k)).
    assert (hs : forall k, s k * s k = d k)
      by (intro k; exact (sqrt_square _ (gram_eigen_nonneg A Q d hQ hd k))).
    pose (f := fun k => if dec (s k = 0) then (0 : fvec m)
                        else scalar (/ s k) (matrix_apply A (matrix_col Q k))).
    assert (hfpos : forall k, s k <> 0 -> f k = scalar (/ s k) (matrix_apply A (matrix_col Q k))).
    { intros k z. unfold f. destruct (dec (s k = 0)) as [z' | _].
      - elim (z z').
      - reflexivity. }
    assert (hf : forall k, matrix_apply A (matrix_col Q k) = scalar (s k) (f k)).
    { intro k. unfold f. destruct (dec (s k = 0)) as [z | z].
      - rewrite scalar_zero_r.
        apply dot_self_zero.
        rewrite (gram_eigen_columns A Q d hQ hd k k), kronecker_refl, <- hs, z.
        cring_paths.
      - rewrite <- scalar_mult, (decfield_mult_inv (s k) z).
        exact (scalar_one _)^. }
    exists f.
    refine (((orthogonal_col_dot Q hQ, fun k => sqrt_nonneg _), _), _).
    - intros i j hi hj.
      rewrite (hfpos i (fun z => ne_of_lt _ _ hi z^)), (hfpos j (fun z => ne_of_lt _ _ hj z^)),
        dot_scalar_l, dot_scalar_r, (gram_eigen_columns A Q d hQ hd).
      destruct (dec_paths i j) as [p | p].
      + destruct p. rewrite kronecker_refl, <- hs.
        assert (q : / s i * (/ s i * (s i * s i * 1)) = (s i / s i) * (s i / s i)) by cring_paths.
        rewrite q, (decfield_mult_inv (s i) (fun z => ne_of_lt _ _ hi z^)).
        exact (monoid_unit_l (op := mult) _).
      + rewrite (kronecker_neq _ _ _ p), !ring_mult_0_r. reflexivity.
    - intro v. unfold svd_apply. rewrite (matrix_apply_orthonormal A Q hQ v).
      apply sum_fin_ext; intro k.
      rewrite hf, <- scalar_mult. apply (ap (fun r => scalar r (f k))). exact (cring_mult_comm _ _).
  Qed.

  (** Axler, 7.70, with the zero singular values kept. *)
  Theorem svd_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} (sqrt : R -> R) (sqrt_nonneg : forall x, 0 ≤ sqrt x)
      (sqrt_square : forall x, 0 ≤ x -> sqrt x * sqrt x = x) {m n : nat} (A : matrix (R := R) m n)
    : {e : Fin n -> fvec n & {f : Fin n -> fvec m & {s : fvec n & is_svd A e f s}}}.
  Proof.
    destruct (spectral_symmetric sqrt sqrt_square (gram A) (gram_symmetric A))
      as [Q [d [[hQ hd] _]]].
    destruct (svd_eigen sqrt sqrt_nonneg sqrt_square A Q d hQ hd) as [f h].
    exact (matrix_col Q; f; _; h).
  Qed.

  (** The matrix form, Axler 7.80 with [E] square and orthogonal and
      the columns of [G] orthonormal where [s] is positive. *)
  Corollary svd_matrix `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} (sqrt : R -> R) (sqrt_nonneg : forall x, 0 ≤ sqrt x)
      (sqrt_square : forall x, 0 ≤ x -> sqrt x * sqrt x = x) {m n : nat} (A : matrix (R := R) m n)
    : {E : matrix n n & {G : matrix m n & {s : fvec n &
        ((matrix_orthogonal E) * (forall k, 0 ≤ s k)
         * (forall i j, 0 < s i -> 0 < s j
              -> dot (fun a => G a i) (fun a => G a j) = kronecker n i j)
         * (A = matrix_mult G (matrix_mult (matrix_diag s) (matrix_transpose E))))%type}}}.
  Proof.
    destruct (svd_sum sqrt sqrt_nonneg sqrt_square A) as [e [f [s [[[he hs] hf] hA]]]].
    exists (fun a k => e k a), (fun a k => f k a), s.
    refine (((orthogonal_of_col_dot _ he, hs), hf), _).
    apply matrix_eq_of_apply; intro v.
    rewrite hA, !matrix_apply_mult, matrix_apply_columns, fvec_rec_at, matrix_apply_diag.
    unfold svd_apply. apply sum_fin_ext; intro k.
    rewrite transpose_apply_col, dot_comm. reflexivity.
  Qed.

End SVD.
