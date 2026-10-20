(** The Kronecker product of matrices. For [A] an [m × n] and [B] a
    [p × q] matrix over a commutative ring, [A ⊗ B] is the [mp × nq]
    matrix whose entry at the row [(i, k)] and the column [(j, l)] is
    [A i j * B k l], pairs of indices numbered through [equiv_fin_mul].
    It represents the tensor product of the maps [A] and [B]: through
    [Rⁿ ⊗ Rᑫ ≃ Rⁿᑫ] and [Rᵐ ⊗ Rᵖ ≃ Rᵐᵖ] of [TensorFree], [A ⊗ B] acting on
    [Rⁿᑫ] is [f_A ⊗ f_B], since both are homomorphisms out of
    [Rⁿ ⊗ Rᑫ] that agree on the pure tensors of basis vectors. The mixed
    product law [(A ⊗ B)(C ⊗ D) = AC ⊗ BD] follows from the functoriality
    of the tensor product and the faithfulness of the matrix action,
    without reindexing a sum; the Kronecker product of identities is the
    identity, and transposition distributes over it.

    Original. Mathlib [Matrix.kroneckerMap], [Matrix.kronecker],
    [Matrix.mul_kronecker_mul] and [TensorProduct.toMatrix_map] read for
    the statement shapes; no code is ported.

    Contents:
    1. The Kronecker product
    2. The Kronecker product represents the tensor product of maps
    3. The mixed product and the identity
    4. Examples

    Layer: Tensor.
    Dependencies: TensorFree, TensorFunctor, TensorRec, TensorProduct;
    Algebra MatrixTranspose, MatrixRing, Matrix, FreeModule, ModuleHom,
    Module; Combinatorics FinArith; Hierarchy Operations, Notations,
    Monoid, Ring; HoTT Basics, Types, Spaces.Finite.Fin.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Combinatorics Require Import FinArith.
From Quince.Algebra Require Import Module ModuleHom FreeModule Matrix MatrixRing MatrixTranspose.
From Quince.Tensor Require Import TensorProduct TensorRec TensorFunctor TensorFree.

Local Open Scope hierarchy_scope.

(** * 1. The Kronecker product *)

Section Kronecker.

  Context {R : Type} `{IsRing R}.

  Definition matrix_kron {m n p q : nat} (A : matrix (R := R) m n) (B : matrix (R := R) p q)
    : matrix (R := R) (m * p) (n * q)
    := fun r c => A (fst ((equiv_fin_mul m p)^-1 r)) (fst ((equiv_fin_mul n q)^-1 c))
                  * B (snd ((equiv_fin_mul m p)^-1 r)) (snd ((equiv_fin_mul n q)^-1 c)).

  Theorem matrix_kron_at {m n p q : nat} (A : matrix (R := R) m n) (B : matrix (R := R) p q)
    (i : Fin m) (j : Fin n) (k : Fin p) (l : Fin q)
    : matrix_kron A B (equiv_fin_mul m p (i, k)) (equiv_fin_mul n q (j, l)) = A i j * B k l.
  Proof.
    unfold matrix_kron. rewrite !eissect. reflexivity.
  Qed.

End Kronecker.

(** * 2. The Kronecker product represents the tensor product of maps *)

Section Represents.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}.

  Lemma matrix_apply_basis {m n : nat} (A : matrix (R := R) m n) (j : Fin n) (i : Fin m)
    : matrix_apply A (fbasis n j) i = A i j.
  Proof.
    exact (ap10 (ap10 (matrix_apply_of_hom A) i) j).
  Qed.

  Theorem matrix_kron_tensor_map {m n p q : nat} (A : matrix (R := R) m n) (B : matrix (R := R) p q)
    (x : tensor_carrier (R := R) (fvec (R := R) n) (fvec (R := R) q))
    : tensor_fvec_equiv m p (tensor_map (matrix_apply A) (matrix_apply B) x)
      = matrix_apply (matrix_kron A B) (tensor_fvec_equiv n q x).
  Proof.
    refine (tensor_fvec_hom_ext n q
              (fun x => tensor_fvec_equiv m p (tensor_map (matrix_apply A) (matrix_apply B) x))
              (fun x => matrix_apply (matrix_kron A B) (tensor_fvec_equiv n q x)) (fun j l => _) x).
    cbn beta. rewrite tensor_map_tmul.
    refine (_ @ ap (matrix_apply (matrix_kron A B)) (tensor_fvec_to_basis n q j l)^).
    apply path_forall. refine (equiv_ind (equiv_fin_mul m p) _ _). intros [i k].
    rewrite tensor_fvec_tmul_at, !matrix_apply_basis, matrix_kron_at. reflexivity.
  Qed.

  Corollary matrix_kron_apply {m n p q : nat} (A : matrix (R := R) m n) (B : matrix (R := R) p q)
    (v : fvec (R := R) (n * q))
    : matrix_apply (matrix_kron A B) v
      = tensor_fvec_equiv m p (tensor_map (matrix_apply A) (matrix_apply B)
                                 ((tensor_fvec_equiv n q)^-1 v)).
  Proof.
    exact (ap (matrix_apply (matrix_kron A B)) (eisretr (tensor_fvec_equiv n q) v)^
           @ (matrix_kron_tensor_map A B _)^).
  Qed.

  (** * 3. The mixed product and the identity *)

  Theorem matrix_kron_mult {m n k p q s : nat} (A : matrix (R := R) m n) (C : matrix (R := R) n k)
    (B : matrix (R := R) p q) (D : matrix (R := R) q s)
    : matrix_mult (matrix_kron A B) (matrix_kron C D) = matrix_kron (matrix_mult A C) (matrix_mult B D).
  Proof.
    refine ((matrix_apply_of_hom _)^ @ _ @ matrix_apply_of_hom _). apply ap.
    apply path_forall; intro v.
    rewrite matrix_apply_mult, !matrix_kron_apply, eissect. apply ap.
    rewrite <- tensor_map_compose. apply tensor_map_ext; intro; symmetry; apply matrix_apply_mult.
  Qed.

  Theorem matrix_kron_identity (m p : nat)
    : matrix_kron (identity_matrix (R := R) m) (identity_matrix p) = identity_matrix (m * p).
  Proof.
    apply path_forall; intro r; apply path_forall; intro c. unfold matrix_kron, identity_matrix.
    refine (kronecker_pair m p _ _ _ _ @ _). rewrite !eisretr. reflexivity.
  Qed.

End Represents.

(** * 4. Examples *)

Section Examples.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}.

  Example matrix_kron_entry {m n p q : nat} (A : matrix (R := R) m n) (B : matrix (R := R) p q)
    (r : Fin (m * p)) (c : Fin (n * q))
    : matrix_kron A B r c
      = A (fst ((equiv_fin_mul m p)^-1 r)) (fst ((equiv_fin_mul n q)^-1 c))
        * B (snd ((equiv_fin_mul m p)^-1 r)) (snd ((equiv_fin_mul n q)^-1 c))
    := idpath.

  (** Transposition distributes over the Kronecker product, by computation. *)
  Example matrix_kron_transpose {m n p q : nat} (A : matrix (R := R) m n) (B : matrix (R := R) p q)
    : matrix_transpose (matrix_kron A B) = matrix_kron (matrix_transpose A) (matrix_transpose B)
    := idpath.

  (** The Kronecker product of an invertible pair is invertible. *)
  Example matrix_kron_inverse {m p : nat} (A A' : matrix (R := R) m m) (B B' : matrix (R := R) p p)
    (hA : matrix_mult A A' = identity_matrix m) (hB : matrix_mult B B' = identity_matrix p)
    : matrix_mult (matrix_kron A B) (matrix_kron A' B') = identity_matrix (m * p).
  Proof. rewrite matrix_kron_mult, hA, hB. exact (matrix_kron_identity m p). Qed.

End Examples.
