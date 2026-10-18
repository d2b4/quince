(** Symmetric matrices over a commutative ring. A square matrix is
    symmetric when it equals its transpose. The identity and diagonal
    matrices are symmetric, sums and scalar multiples of symmetric
    matrices are symmetric, and so is [Bᵀ W B] for symmetric [W]; in
    particular the Gram matrix [Bᵀ B] is. The inverse of a symmetric
    matrix is symmetric: [Mᵀ = Mᵀ (A M) = (Mᵀ Aᵀ) M = (A M)ᵀ M = M].

    Original over section 9's MatrixTranspose and section 11's
    LinearMap; the statements are the textbook ones, with Mathlib's
    [Matrix.IsSymm], [Matrix.IsSymm.transpose_mul_mul] and
    [Matrix.isSymm_transpose_mul_self] as the statement shapes only.

    Contents:
    1. Symmetric matrices
    2. Over the two-element field

    Layer: LinearAlgebra.
    Dependencies: LinearMap; Algebra Module, FreeModule, Matrix,
    MatrixRing, MatrixTranspose; Combinatorics ListSum; Hierarchy
    Operations, Notations, Monoid, Ring; HoTT Basics, Types,
    Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Field.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import Module FreeModule Matrix MatrixRing MatrixTranspose.
From Quince.LinearAlgebra Require Import LinearMap.

Local Open Scope hierarchy_scope.

Section Symmetric.

  Context {R : Type} `{IsCommutativeRing R}.

  (** * 1. Symmetric matrices *)

  Definition matrix_symmetric {n : nat} (A : matrix (R := R) n n) : Type
    := matrix_transpose A = A.

  Definition gram {m n : nat} (B : matrix (R := R) m n) : matrix n n
    := matrix_mult (matrix_transpose B) B.

  Example gram_at {m n : nat} (B : matrix (R := R) m n) (i j : Fin n)
    : gram B i j = sum_fin m (fun k => B k i * B k j) := idpath.

  Definition symmetric_plus {n : nat} (A B : matrix (R := R) n n)
    (sA : matrix_symmetric A) (sB : matrix_symmetric B) : matrix_symmetric (A + B)
    := ap011 plus sA sB.

  Definition symmetric_scalar {n : nat} (r : R) (A : matrix (R := R) n n)
    (sA : matrix_symmetric A) : matrix_symmetric (scalar r A)
    := ap (scalar r) sA.

  Context `{Funext}.

  Lemma symmetric_identity (n : nat) : matrix_symmetric (identity_matrix (R := R) n).
  Proof. exact (matrix_transpose_identity n). Qed.

  Lemma symmetric_diag {n : nat} (v : fvec (R := R) n) : matrix_symmetric (matrix_diag v).
  Proof. exact (matrix_diag_transpose v). Qed.

  Theorem symmetric_congr {m n : nat} (B : matrix (R := R) m n) (W : matrix m m)
    (sW : matrix_symmetric W)
    : matrix_symmetric (matrix_mult (matrix_transpose B) (matrix_mult W B)).
  Proof.
    unfold matrix_symmetric. refine (matrix_transpose_mult _ _ @ _).
    refine (ap (fun C => matrix_mult C _) (matrix_transpose_mult W B) @ _).
    refine (ap (fun C => matrix_mult (matrix_mult _ C) _) sW @ _).
    exact (matrix_mult_assoc _ _ _)^.
  Qed.

  Theorem gram_symmetric {m n : nat} (B : matrix (R := R) m n) : matrix_symmetric (gram B).
  Proof. exact (matrix_transpose_mult _ _). Qed.

  Theorem matrix_inverse_symmetric {n : nat} (A M : matrix (R := R) n n)
    (sA : matrix_symmetric A) (inv : matrix_inverse A M)
    : matrix_symmetric M.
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

End Symmetric.

(** * 2. Over the two-element field *)

Section Bool.

  Local Existing Instances plus_bool_xor mult_bool_and' zero_bool one_bool neg_bool
    iscommutativering_bool.

  Example gram_bool
    : gram (R := Bool) (m := 2) (n := 2) (fun i j => fbasis 2 (inr tt) i) (inr tt) (inr tt)
      = true
    := idpath.

  Example symmetric_identity_bool `{Funext}
    : matrix_symmetric (identity_matrix (R := Bool) 2) := symmetric_identity 2.

End Bool.
