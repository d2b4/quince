(** A matrix acting on a vector, [W ↦ W q], is linear in the matrix:
    it takes sums, scalar multiples, negatives, differences and the
    zero matrix to the same of the images. The outer product [a bᵀ]
    ([outer]) acts as [q ↦ ⟨b, q⟩ a] ([matrix_apply_outer]).

    Original over section 9's MatrixRing and section 11's DotProduct
    (moved here from DeepLearning/LinearAttention.v and
    LinearAlgebra/SVDNorm.v 2026-11-21).

    Contents:
    1. Linearity in the matrix
    2. Outer products
    3. Examples

    Layer: LinearAlgebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Ring.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Combinatorics Require Import ListSum.
From Quince.Combinatorics Require Import FiniteSum.
From Quince.Combinatorics Require Import FiniteSumRing.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import FreeModule.
From Quince.Algebra Require Import Matrix.
From Quince.Algebra Require Import MatrixRing.
From Quince.LinearAlgebra Require Import DotProduct.

Local Open Scope hierarchy_scope.

Section MatrixApplyLinear.

  Context {R : Type} `{IsCommutativeRing R} `{Funext}.

  (** * 1. Linearity in the matrix *)

  Lemma matrix_apply_mat_plus {m n : nat} (A B : matrix (R := R) m n) (q : fvec n)
    : matrix_apply (A + B) q = matrix_apply A q + matrix_apply B q.
  Proof.
    apply path_forall; intro i.
    change (sum_fin n (fun l => (A i l + B i l) * q l)
            = sum_fin n (fun l => A i l * q l) + sum_fin n (fun l => B i l * q l)).
    exact (sum_fin_ext n _ _ (fun l => ring_distr_r _ _ _) @ sum_fin_plus n _ _).
  Qed.

  Lemma matrix_apply_mat_scalar {m n : nat} (c : R) (A : matrix (R := R) m n) (q : fvec n)
    : matrix_apply (scalar c A) q = scalar c (matrix_apply A q).
  Proof.
    apply path_forall; intro i.
    change (sum_fin n (fun l => c * A i l * q l) = c * sum_fin n (fun l => A i l * q l)).
    rewrite sum_fin_mult_l. apply sum_fin_ext; intro l. cring_paths.
  Qed.

  Lemma matrix_apply_mat_neg {m n : nat} (A : matrix (R := R) m n) (q : fvec n)
    : matrix_apply (- A) q = - matrix_apply A q.
  Proof.
    apply path_forall; intro i.
    change (sum_fin n (fun l => - A i l * q l) = - sum_fin n (fun l => A i l * q l)).
    rewrite <- sum_fin_neg. apply sum_fin_ext; intro l. cring_paths.
  Qed.

  Lemma matrix_apply_mat_zero {m n : nat} (q : fvec (R := R) n)
    : matrix_apply (0 : matrix (R := R) m n) q = 0.
  Proof.
    apply path_forall; intro i.
    change (sum_fin n (fun l => 0 * q l) = 0).
    refine (sum_fin_ext n _ (fun _ => 0) (fun l => _) @ sum_fin_zero n). cring_paths.
  Qed.

  (** [(M - N) v = M v - N v]. *)
  Lemma matrix_apply_sub {m n : nat} (M N : matrix (R := R) m n) (v : fvec n)
    : matrix_apply (M - N) v = matrix_apply M v - matrix_apply N v.
  Proof. rewrite matrix_apply_mat_plus, matrix_apply_mat_neg. reflexivity. Qed.

  (** * 2. Outer products *)

  (** The outer product [a bᵀ]. *)
  Definition outer {m n : nat} (a : fvec (R := R) m) (b : fvec (R := R) n) : matrix m n
    := fun i j => a i * b j.

  (** [(a bᵀ) q = ⟨b, q⟩ a]. *)
  Lemma matrix_apply_outer {m n : nat} (a : fvec (R := R) m) (b q : fvec (R := R) n)
    : matrix_apply (outer a b) q = scalar (dot b q) a.
  Proof.
    apply path_forall; intro i.
    change (sum_fin n (fun l => a i * b l * q l) = sum_fin n (fun l => b l * q l) * a i).
    rewrite sum_fin_mult_r. apply sum_fin_ext; intro l. cring_paths.
  Qed.

  (** * 3. Examples *)

  Example outer_at {m n : nat} (a : fvec (R := R) m) (b : fvec (R := R) n) (i : Fin.Fin m)
    (j : Fin.Fin n) : outer a b i j = a i * b j := idpath.

End MatrixApplyLinear.
