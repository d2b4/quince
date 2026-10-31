(** The spectral theorem for real symmetric matrices: for symmetric [A]
    there is an orthogonal [Q] with [Qᵀ A Q] diagonal, its diagonal
    ascending, so the columns of [Q] are an orthonormal basis of
    eigenvectors of [A]. The proof is by deflation. Rayleigh gives an
    eigenvector [u] for the largest eigenvalue [λ]; normalised, it is
    the last column of an orthogonal [Q₁] (Householder). Then
    [Q₁ᵀ A Q₁] is symmetric with last column [λ e], so it is the block
    matrix with its top-left block [M] and [λ] in the corner; the
    theorem for [M] gives [Q'], and [Q = Q₁ · (Q' ⊕ 1)]. The diagonal of
    [M]'s decomposition consists of eigenvalues of [A], so none is above
    [λ]. The square root, which lies in Analysis, above this layer, is a
    section hypothesis, as in EuclideanNorm; only the normalisation uses
    it.

    Original, by the route of docs/hints/11-linear-algebra.md (the
    spectral theorem, steps 6–7). The statement is the real spectral
    theorem of Axler, *Linear Algebra Done Right*, 4th ed. (2024), 7.29,
    p. 245, (a) ⇒ (b) and (c), for matrices; Axler proves it from minimal
    polynomials and an upper-triangular matrix in an orthonormal basis
    (6.37 and 7.27), which Quince does not have.

    Contents:
    1. The spectral theorem

    Layer: LinearAlgebra.
    Dependencies: BlockCorner, Householder, Rayleigh, Eigenvalues, TraceBounds,
    Invertible, FinSnoc, BackSubstitution, Symmetric, DotProduct,
    EuclideanNorm, VectorSpace, Dual; Reals Axioms, Derived, Order;
    Algebra Module, FreeModule, Matrix, MatrixRing, MatrixTranspose,
    CRingTactic; Combinatorics ListSum, FiniteSumRing; Hierarchy FinSets, FinSnoc,
    FinNat, Operations, Notations, Monoid, Ring, Field, OrderedRing,
    OrderedField; HoTT Basics, Types, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinSnoc FinNat Operations Notations
  Monoid Ring Field OrderedRing OrderedField.
From Quince.Combinatorics Require Import ListSum FiniteSumRing.
From Quince.Algebra Require Import Module FreeModule Matrix MatrixRing MatrixTranspose
  CRingTactic.
From Quince.Reals Require Import Axioms Derived Order.
From Quince.LinearAlgebra Require Import VectorSpace Dual Symmetric DotProduct
  EuclideanNorm BackSubstitution Invertible FinSnoc TraceBounds Rayleigh
  Householder BlockCorner Eigenvalues.

Local Open Scope hierarchy_scope.

(** * 1. The spectral theorem *)

Section Spectral.

  Context `{Funext} (sqrt : R -> R) (sqrt_square : forall x, 0 ≤ x -> sqrt x * sqrt x = x).

  #[local] Existing Instance R_decpaths.

  Lemma orthogonal_block_corner {n : nat} (Q : matrix (R := R) n n) (hQ : matrix_orthogonal Q)
    : matrix_orthogonal (block_corner Q 1).
  Proof.
    unfold matrix_orthogonal in *.
    rewrite block_corner_transpose, block_corner_mult, hQ, (monoid_unit_l (op := mult)).
    exact block_corner_identity.
  Qed.

  Lemma kronecker_mult_swap {n : nat} (d : fvec (R := R) n) (i j : Fin n)
    : d i * kronecker n i j = d j * kronecker n i j.
  Proof.
    destruct (dec_paths i j) as [p | p].
    - destruct p. reflexivity.
    - rewrite (kronecker_neq _ _ _ p), !ring_mult_0_r. reflexivity.
  Qed.

  (** An orthogonal [Q] with [Qᵀ A Q = diag d] has eigenvectors of [A]
      for its columns. *)
  Lemma orthogonal_diag_eigen {n : nat} (A Q : matrix (R := R) n n) (d : fvec n)
    (hQ : matrix_orthogonal Q)
    (e : matrix_mult (matrix_transpose Q) (matrix_mult A Q) = matrix_diag d) (j : Fin n)
    : is_eigenvector A (d j) (matrix_col Q j).
  Proof.
    unfold is_eigenvector.
    pose proof (fst (left_inverse_invertible Q (matrix_transpose Q) hQ)) as hQ'.
    assert (eAQ : matrix_mult A Q = matrix_mult Q (matrix_diag d)).
    { rewrite <- e, matrix_mult_assoc, hQ'. exact (matrix_mult_identity_l _)^. }
    rewrite <- !matrix_apply_fbasis, <- matrix_apply_mult, eAQ, matrix_apply_mult,
      matrix_apply_fbasis.
    assert (ed : matrix_col (matrix_diag d) j = scalar (d j) (fbasis n j)).
    { apply path_forall; intro i. exact (kronecker_mult_swap d i j). }
    rewrite ed. apply path_forall; intro i. rewrite !matrix_apply_at.
    refine (sum_fin_ext n _ (fun l => d j * (Q i l * fbasis n j l)) (fun l => _) @ _).
    - change (Q i l * (d j * fbasis n j l) = d j * (Q i l * fbasis n j l)). cring_paths.
    - exact (sum_fin_mult_l _ _ _)^.
  Qed.

  Theorem spectral_symmetric {n : nat} (A : matrix (R := R) n n) (hA : matrix_symmetric A)
    : {Q : matrix n n & {d : fvec n &
        (matrix_orthogonal Q
         * (matrix_mult (matrix_transpose Q) (matrix_mult A Q) = matrix_diag d)
         * (forall i j : Fin n, (fin_to_nat i <= fin_to_nat j)%nat -> d i ≤ d j))%type}}.
  Proof.
    induction n as [| n IH].
    - exists (identity_matrix 0), (fun i => Empty_rec i).
      refine ((orthogonal_identity 0, _), fun i => Empty_rec i).
      apply path_forall; intros [].
    - (* A unit eigenvector [u1] for the largest eigenvalue [λ]. *)
      destruct (symmetric_top_eigen A hA) as [u [eu nu]].
      set (lam := rayleigh_sup A) in *.
      pose proof (dot_self_pos u nu) as hpos.
      pose proof (sqrt_square _ (dot_self_nonneg u)) as hs.
      set (s := sqrt (dot u u)) in *.
      assert (hs0 : s <> 0).
      { intro z. rewrite z, ring_mult_0_l in hs. exact (ne_of_lt _ _ hpos hs). }
      pose (u1 := scalar (/ s) u).
      assert (hu1 : dot u1 u1 = 1).
      { unfold u1. rewrite dot_scalar_l, dot_scalar_r, <- hs.
        assert (q : / s * (/ s * (s * s)) = (s / s) * (s / s)) by cring_paths.
        rewrite q, (decfield_mult_inv s hs0). exact (monoid_unit_l (op := mult) _). }
      assert (eu1 : matrix_apply A u1 = scalar lam u1).
      { apply path_forall; intro i. rewrite matrix_apply_at.
        refine (sum_fin_ext _ _ (fun l => / s * (A i l * u l)) (fun l => _) @ _).
        - change (A i l * (/ s * u l) = / s * (A i l * u l)). cring_paths.
        - rewrite <- sum_fin_mult_l, <- matrix_apply_at, eu.
          change (/ s * (lam * u i) = lam * (/ s * u i)). cring_paths. }
      (* Deflation: [Q₁ᵀ A Q₁] is a block matrix with [λ] in the corner. *)
      destruct (orthogonal_with_col u1 hu1 (inr tt)) as [Q1 [hQ1 c1]].
      pose (M := matrix_mult (matrix_transpose Q1) (matrix_mult A Q1)).
      assert (hM : matrix_symmetric M) by exact (symmetric_congr Q1 A hA).
      pose (e := fbasis (R := R) (S n) (inr tt)).
      assert (hMe : matrix_apply M e = scalar lam e).
      { unfold M. rewrite !matrix_apply_mult, matrix_apply_fbasis, c1, eu1.
        rewrite <- c1, <- matrix_apply_fbasis. fold e.
        apply path_forall; intro i. rewrite matrix_apply_at.
        refine (sum_fin_ext _ _ (fun l => lam * (matrix_transpose Q1 i l
                                                 * matrix_apply Q1 e l)) (fun l => _) @ _).
        - change (matrix_transpose Q1 i l * (lam * matrix_apply Q1 e l)
                  = lam * (matrix_transpose Q1 i l * matrix_apply Q1 e l)).
          cring_paths.
        - rewrite <- sum_fin_mult_l, <- matrix_apply_at, <- matrix_apply_mult, hQ1,
            matrix_apply_identity.
          reflexivity. }
      assert (hcol : forall i, M i (inr tt) = lam * kronecker (S n) i (inr tt)).
      { intro i. rewrite <- fbasis_at.
        exact (ap10 ((matrix_apply_fbasis M (inr tt))^ @ hMe) i). }
      pose proof (block_corner_of_col M hM lam hcol) as hblock.
      (* The theorem for the top block, and [Q = Q₁ (Q' ⊕ 1)]. *)
      destruct (IH (matrix_top M) (symmetric_top M hM)) as [Q' [d' [[hQ' hd'] asc']]].
      pose (Q := matrix_mult Q1 (block_corner Q' 1)).
      assert (hQ : matrix_orthogonal Q)
        by exact (orthogonal_mult _ _ hQ1 (orthogonal_block_corner Q' hQ')).
      assert (hd : matrix_mult (matrix_transpose Q) (matrix_mult A Q)
                   = matrix_diag (fin_snoc d' lam)).
      { unfold Q. rewrite matrix_transpose_mult.
        rewrite (matrix_mult_assoc A Q1),
          <- (matrix_mult_assoc (matrix_transpose (block_corner Q' 1))),
          (matrix_mult_assoc (matrix_transpose Q1)).
        change (matrix_mult (matrix_transpose Q1) (matrix_mult A Q1)) with M.
        rewrite hblock, block_corner_transpose, !block_corner_mult, hd', <- block_corner_diag.
        apply ap. cring_paths. }
      exists Q, (fin_snoc d' lam). refine ((hQ, hd), _).
      (* Each [d' i] is an eigenvalue of [A], so at most [λ]. *)
      intros [i | []] [j | []] hij; cbn in hij.
      + exact (asc' i j hij).
      + change (d' i ≤ lam).
        refine (eigenvalue_le_rayleigh_sup A (d' i) (matrix_col Q (inl i)) _
                  (orthogonal_diag_eigen A Q _ hQ hd (inl i))).
        intro z. pose proof (orthogonal_col_dot Q hQ (inl i) (inl i)) as h1.
        rewrite z, dot_zero_l, kronecker_refl in h1.
        exact (ne_of_lt _ _ strict_ordered_ring_zero_lt_one h1).
      + elim (lt_irrefl _ (leq_trans (is_bounded_fin_to_nat j) hij)).
      + exact (Rle_refl _).
  Qed.

  (** The columns of [Q] are an orthonormal basis of eigenvectors. *)
  Corollary spectral_eigenbasis {n : nat} (A : matrix (R := R) n n) (hA : matrix_symmetric A)
    : {Q : matrix n n & {d : fvec n &
        ((forall i j, dot (matrix_col Q i) (matrix_col Q j) = kronecker n i j)
         * (forall j, is_eigenvector A (d j) (matrix_col Q j)))%type}}.
  Proof.
    destruct (spectral_symmetric A hA) as [Q [d [[hQ hd] _]]].
    exact (Q; (d; (orthogonal_col_dot Q hQ, orthogonal_diag_eigen A Q d hQ hd))).
  Qed.

End Spectral.
