(** Bounds on squared Euclidean norms in [R]ⁿ. Vectors are section 9's
    [fvec n] over the axiomatic reals and the squared norm of [v] is
    section 11's [dot v v], so no square root is needed. A finite sum is
    monotone in its terms; [|u + v|² ≤ 2 |u|² + 2 |v|²], from
    [|u + v|² + |u - v|² = 2 |u|² + 2 |v|²]; a coordinate is bounded by
    the norm, [(v j)² ≤ |v|²], by Cauchy-Schwarz against the basis
    vector [e j], and Cauchy-Schwarz is restated for coordinatewise
    sums; and a matrix [A] satisfies [|A h|² ≤ K |h|²] with [K]
    the sum of the squares of its entries, by Cauchy-Schwarz row by row.
    Through [matrix_of_hom], every linear map [Rⁿ → Rᵐ] has such a
    bound. Analysis/FrechetDerivative uses these for the remainder of a
    derivative.

    Original over section 11's DotProduct and EuclideanNorm; the bound
    by the sum of squared entries is the Frobenius bound, Mathlib's
    [Matrix.frobenius_norm_mulVec] for the shape.

    Contents:
    1. Sums and the parallelogram bound
    2. Coordinates
    3. Matrices and linear maps

    Layer: Analysis.
    Dependencies: Reals Axioms, Ring, Order, Inequalities; Algebra
    Module, ModuleHom, FreeModule, Matrix, MatrixRing, CRingTactic;
    Combinatorics ListSum, FiniteSumRing; LinearAlgebra DotProduct, EuclideanNorm;
    Hierarchy Operations, Notations, Orders, Monoid, Ring, Field,
    OrderedRing, OrderedField, OrderedSquares; Numbers Linarith;
    HoTT Basics, Types, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring Field OrderedRing
  OrderedField OrderedSquares.
From Quince.Reals Require Import Axioms Ring Order Inequalities.
From Quince.Combinatorics Require Import ListSum FiniteSumRing.
From Quince.Algebra Require Import Module ModuleHom FreeModule Matrix MatrixRing CRingTactic.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

(** * 1. Sums and the parallelogram bound *)

Lemma sum_fin_le (n : nat) (a b : Fin n -> R) (h : forall i, a i ≤ b i)
  : sum_fin n a ≤ sum_fin n b.
Proof.
  induction n as [| n IH].
  - exact (Rle_refl _).
  - change (sum_fin n (fun k => a (inl k)) + a (inr tt)
            ≤ sum_fin n (fun k => b (inl k)) + b (inr tt)).
    pose proof (IH (fun k => a (inl k)) (fun k => b (inl k)) (fun k => h (inl k))).
    pose proof (h (inr tt)). linarith.
Qed.

Lemma dot_neg_r {n : nat} (u v : fvec (R := R) n) : dot u (- v) = - dot u v.
Proof. rewrite (dot_comm u), dot_neg_l, dot_comm. reflexivity. Qed.

Lemma dot_plus_le {n : nat} (u v : fvec (R := R) n)
  : dot (u + v) (u + v) ≤ 2 * dot u u + 2 * dot v v.
Proof.
  pose proof (dot_self_nonneg (u + - v)) as h.
  rewrite !dot_plus_l, !dot_plus_r, !dot_neg_l, !dot_neg_r, (dot_comm v u) in h.
  rewrite !dot_plus_l, !dot_plus_r, (dot_comm v u). linarith.
Qed.

(** * 2. Coordinates *)

Lemma coord_sq_le `{Funext} {n : nat} (v : fvec (R := R) n) (j : Fin n)
  : v j * v j ≤ dot v v.
Proof.
  pose proof (cauchy_schwarz v (fbasis n j)) as h.
  rewrite !dot_fbasis_r in h. unfold fbasis in h. rewrite kronecker_refl in h.
  exact (Rle_rewrite_r (Rmult_1_r _) h).
Qed.

(** Cauchy-Schwarz for the coordinatewise sums, for the layers that do
    not import section 11. *)
Lemma sum_fin_cauchy_schwarz `{Funext} (n : nat) (a b : Fin n -> R)
  : sum_fin n (fun j => a j * b j) * sum_fin n (fun j => a j * b j)
    ≤ sum_fin n (fun j => a j * a j) * sum_fin n (fun j => b j * b j).
Proof. exact (cauchy_schwarz (n := n) a b). Qed.

(** * 3. Matrices and linear maps *)

Definition matrix_bound {m n : nat} (A : matrix (R := R) m n) : R
  := sum_fin m (fun i => dot (A i) (A i)).

Example matrix_bound_at {m n : nat} (A : matrix (R := R) m n)
  : matrix_bound A = sum_fin m (fun i => sum_fin n (fun j => A i j * A i j))
  := idpath.

Lemma matrix_bound_nonneg {m n : nat} (A : matrix (R := R) m n) : 0 ≤ matrix_bound A.
Proof. exact (sum_fin_nonneg m _ (fun i => dot_self_nonneg (A i))). Qed.

Theorem matrix_apply_bound `{Funext} {m n : nat} (A : matrix (R := R) m n) (h : fvec n)
  : dot (matrix_apply A h) (matrix_apply A h) ≤ matrix_bound A * dot h h.
Proof.
  refine (Rle_trans _ _ _ (sum_fin_le m _ (fun i => dot (A i) (A i) * dot h h)
                             (fun i => cauchy_schwarz (A i) h)) _).
  right. exact (sum_fin_mult_r (dot h h) m _)^.
Qed.

Corollary linear_bound `{Funext} {m n : nat} (L : fvec (R := R) n -> fvec (R := R) m)
  `{!IsModuleHom (R := R) L} (h : fvec n)
  : dot (L h) (L h) ≤ matrix_bound (matrix_of_hom L) * dot h h.
Proof. rewrite (matrix_of_hom_apply L h). exact (matrix_apply_bound _ h). Qed.
