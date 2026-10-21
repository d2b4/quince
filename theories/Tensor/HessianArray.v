(** The Hessian of a map [Rⁿ → R] as an array of shape [[n; n]], and
    second-order Taylor in array form. Where the gradient field [D] of
    [f] is differentiable at [x] and the rows [H x j] are the gradients
    of its coordinates, the Jacobian array of [D]'s derivative is the
    Hessian [H x] as an array (Tensor/JacobianArray). Under the
    hypotheses of Schwarz's theorem (Analysis/SecondPartials) that array
    is fixed by the transposition of its two indices. The pairing
    [u · v] of two arrays of shape [[n]] is the contraction of [u ⊗ v],
    and the quadratic form [hᵀ A h] is the pairing of [h] with the
    Jacobian-vector product [A h]: Einstein's [hᵢ Aᵢⱼ hⱼ]. So the
    second-order Taylor theorem of Analysis/Taylor2 reads
    [f (x + h) = f x + D x · h + ½ h · (H x h) + o(|h|²)] with every
    product a contraction of arrays.

    Original; Spivak, *Calculus on Manifolds*, chapter 2, for the
    statements.

    Contents:
    1. The pairing and the quadratic form as contractions
    2. The Hessian as the Jacobian of the gradient
    3. The Hessian array is symmetric
    4. Second-order Taylor in array form

    Layer: Tensor.
    Dependencies: JacobianArray, Contraction, TensorArray, Shape;
    Analysis Taylor2, SecondPartials, PartialIncrement, Gradient,
    DirectionalDerivative, FrechetDerivative, Derivatives; LinearAlgebra
    Symmetric, Semidefinite, DotProduct; Algebra MatrixTranspose,
    MatrixRing, Matrix, FreeModule; Combinatorics ListSum; Reals Axioms,
    Ring, Abs; Hierarchy Operations, Notations, Orders, Monoid, Ring,
    Field, OrderedRing, OrderedField; HoTT Basics, Types,
    Truncations, ExcludedMiddle, Spaces.List.Core, Spaces.Finite.Fin.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.List.Core
  Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring Field OrderedRing
  OrderedField.
From Quince.Reals Require Import Axioms Ring Abs.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import FreeModule Matrix MatrixRing MatrixTranspose.
From Quince.LinearAlgebra Require Import DotProduct Semidefinite Symmetric.
From Quince.Analysis Require Import Derivatives FrechetDerivative DirectionalDerivative
  Gradient PartialIncrement SecondPartials Taylor2.
From Quince.Tensor Require Import Shape TensorArray Contraction JacobianArray.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. The pairing and the quadratic form as contractions *)

(** [u · v = uₖ vₖ], contracting the two indices of [u ⊗ v]. *)
Definition array_pair {n : nat} (u v : tensor_array (R := R) (n :: nil)) : R
  := array_contract_at n nil nil (array_outer u v) tt.

Example array_pair_at {n : nat} (u v : tensor_array (R := R) (n :: nil))
  : array_pair u v = sum_fin n (fun k => u (k, tt) * v (k, tt))
  := idpath.

Example array_pair_dot {n : nat} (u v : fvec (R := R) n)
  : array_pair (array_of_fvec u) (array_of_fvec v) = dot u v
  := idpath.

(** [hᵀ A h = hᵢ Aᵢⱼ hⱼ]. *)
Theorem quad_form_contract `{Funext} {n : nat} (A : matrix (R := R) n n) (h : fvec (R := R) n)
  : quad_form A h = array_pair (array_of_fvec h) (array_jvp (array_of_matrix A) (array_of_fvec h)).
Proof. reflexivity. Qed.

(** * 2. The Hessian as the Jacobian of the gradient *)

Section Hessian.

  Context `{Funext}.

  (** If the coordinates of the gradient field [D] have the gradients
      [H x j] at [x], and [D] has the derivative [L] there, then the
      Jacobian array of [L] is [H x]. *)
  Theorem hessian_jacobian_array {n : nat} (D : fvec (R := R) n -> fvec n) (x : fvec n)
    (Hx : matrix (R := R) n n) (L : fvec n -> fvec n) (hL : HasDerivativeAt D x L)
    (hH : forall j, HasGradientAt (fun y => D y j) x (Hx j))
    : jacobian_array L = array_of_matrix Hx.
  Proof.
    symmetry. apply (jacobian_array_unique D x L hL). intros j i.
    exact (grad_partial (fun y => D y j) x (Hx j) (hH j) i).
  Qed.

End Hessian.

(** * 3. The Hessian array is symmetric *)

Section Symmetric.

  Context `{em : ExcludedMiddle} `{fe : Funext}.

  (** Schwarz's theorem: with continuous second partials near [x], the
      Hessian array is fixed by exchanging its two indices. *)
  Theorem hessian_array_symmetric {n : nat} (f : fvec (R := R) n -> R) (x : fvec n)
    (D : fvec n -> fvec n) (H : fvec n -> matrix (R := R) n n) (r : R) (pr : 0 < r)
    (hD : forall k, dot k k < r -> forall j, rpartial f (x + k) j (D (x + k) j))
    (hH : forall k, dot k k < r
          -> forall i j, rpartial (fun y => D y j) (x + k) i (H (x + k) j i))
    (hc : forall j, continuous_at_vec (fun y => H y j) x)
    : array_transpose_at n n nil nil (array_of_matrix (H x)) = array_of_matrix (H x).
  Proof. exact (ap array_of_matrix (hessian_symmetric f x D H r pr hD hH hc)). Qed.

  (** * 4. Second-order Taylor in array form *)

  (** [f (x + h) - f x - D x · h - ½ h · (H x h)] is small against
      [|h|²]. *)
  Theorem taylor2_array {n : nat} (f : fvec (R := R) n -> R) (x : fvec n)
    (D : fvec n -> fvec n) (H : fvec n -> matrix (R := R) n n) (r : R) (pr : 0 < r)
    (hD : forall k, dot k k < r -> HasGradientAt f (x + k) (D (x + k)))
    (hH : forall k, dot k k < r -> forall j, HasGradientAt (fun y => D y j) (x + k) (H (x + k) j))
    (hc : forall j, continuous_at_vec (fun y => H y j) x)
    : forall eps, 0 < eps
      -> merely {d : R & prod (0 < d)
           (forall h, dot h h < d
            -> Rabs (f (x + h) - f x - array_pair (array_of_fvec (D x)) (array_of_fvec h)
                     - array_pair (array_of_fvec h)
                         (array_jvp (array_of_matrix (H x)) (array_of_fvec h)) / 2)
               ≤ eps * dot h h)}.
  Proof. exact (taylor2 f x D H r pr hD hH hc). Qed.

End Symmetric.
