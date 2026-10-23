(** The Cayley–Hamilton theorem: a square matrix over a commutative
    ring is a root of its characteristic polynomial,
    [Σ_{k ≤ n} cₖ Aᵏ = 0] where [cₖ] are the coefficients of
    [charpoly A]. Section 11's CharmatrixAdjugate gives matrices [Bₖ]
    with [c₀ I = − A B₀] and [cₖ₊₁ I = Bₖ − A Bₖ₊₁], and [Bₖ = 0] from
    [k = n + 1] on. Multiplying the [k]-th identity by [Aᵏ] on the left
    and summing, the terms telescope in any ring: the sum up to [N] is
    [− A^{N+1} B_N], which vanishes at [N = n + 1]; and [c_{n+1} = 0]
    since [charpoly A] has degree [n].

    Original over section 11's CharPolyCoeff and CharmatrixAdjugate;
    the statement shape is Mathlib's [Matrix.aeval_self_charpoly]
    (Mathlib, commit 56a005855ea17e0b0958f73ec801ae140b0a1679,
    [LinearAlgebra.Matrix.Charpoly.Basic]), the evaluation at [A]
    written out as a sum over the coefficients; Mathlib's proof
    telescopes in the polynomials over the matrix ring instead.

    Contents:
    1. Telescoping in a ring
    2. The Cayley–Hamilton theorem

    Layer: LinearAlgebra.
    Dependencies: CharPoly, CharPolyCoeff, CharmatrixAdjugate; Algebra
    Module, FreeModule, Matrix, MatrixRing, Polynomial, PolyDegree;
    Combinatorics ListSum, FiniteSumRing; Hierarchy Operations,
    Notations, Monoid, Group, Ring, Power, RangeSum; HoTT Basics, Types,
    Spaces.Nat, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Monoid Group Ring Power RangeSum.
From Quince.Combinatorics Require Import ListSum FiniteSumRing.
From Quince.Algebra Require Import Module FreeModule Matrix MatrixRing Polynomial PolyDegree.
From Quince.LinearAlgebra Require Import CharPoly CharPolyCoeff CharmatrixAdjugate.

Local Open Scope hierarchy_scope.

(** * 1. Telescoping in a ring *)

Section Telescope.

  Context {M : Type} `{IsRing M}.

  Theorem sum_range_powers_telescope (A : M) (B D : nat -> M) (h0 : D 0%nat = - (A * B 0%nat))
    (hS : forall k, D (S k) = B k - A * B (S k)) (N : nat)
    : sum_range (fun k => npow A k * D k) (S N) = - (npow A (S N) * B N).
  Proof.
    induction N as [| N IH].
    - change (0 + npow A 0 * D 0%nat = - (npow A 1 * B 0%nat)).
      refine (monoid_unit_l _ @ monoid_unit_l _ @ h0 @ _).
      exact (ap (fun w => - (w * B 0%nat)) (monoid_unit_r A)^).
    - change (sum_range (fun k => npow A k * D k) (S N) + npow A (S N) * D (S N)
              = - (npow A (S (S N)) * B (S N))).
      rewrite IH, hS, ring_distr_l, ring_neg_mult_r, (sg_assoc (op := mult) (npow A (S N))).
      rewrite <- (npow_succ_r A (S N)).
      exact (group_inv_op_cancel_l (op := plus) _ _).
  Qed.

End Telescope.

(** * 2. The Cayley–Hamilton theorem *)

Section CayleyHamilton.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}.

  Lemma matrix_mult_scalar_identity {n : nat} (X : matrix (R := R) n n) (c : R)
    : matrix_mult X (scalar c (identity_matrix n)) = scalar c X.
  Proof.
    funext i j. unfold matrix_mult.
    refine (sum_fin_ext n _ (fun l => c * (X i l * identity_matrix n l j)) _ @ _).
    - intro l. change (X i l * (c * identity_matrix n l j) = c * (X i l * identity_matrix n l j)).
      rewrite (sg_assoc (op := mult)), (cring_mult_comm (X i l) c). exact (sg_assoc _ _ _)^.
    - refine ((sum_fin_mult_l c n _)^ @ _).
      exact (ap (mult c) (ap10 (ap10 (matrix_mult_identity_r X) i) j)).
  Qed.

  Theorem cayley_hamilton {n : nat} (A : matrix (R := R) n n)
    : sum_range (fun k => scalar (pcoeff (charpoly A) k) (npow A k)) (S n) = 0.
  Proof.
    pose proof (sum_range_powers_telescope A (adj_coeff A)
                  (fun k => scalar (pcoeff (charpoly A) k) (identity_matrix n))
                  (charpoly_coeff_zero_identity A) (charpoly_coeff_succ_identity A) (S n)) as t.
    rewrite adj_coeff_top, ring_mult_0_r in t.
    refine (_ @ t @ group_inv_unit (op := plus)). symmetry.
    change (sum_range (fun k => npow A k * scalar (pcoeff (charpoly A) k) (identity_matrix n)) (S n)
            + npow A (S n) * scalar (pcoeff (charpoly A) (S n)) (identity_matrix n)
            = sum_range (fun k => scalar (pcoeff (charpoly A) k) (npow A k)) (S n)).
    rewrite (deg_lt_pcoeff _ _ _ (snd (charpoly_monic A)) (leq_refl _)), scalar_zero_l,
      ring_mult_0_r, monoid_unit_r.
    exact (fold_range_ext _ _ _ _ _ (fun k _ => matrix_mult_scalar_identity _ _)).
  Qed.

End CayleyHamilton.
