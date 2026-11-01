(** Cauchy-Schwarz and the Euclidean norm over an ordered field. A sum
    of non-negative elements is non-negative and vanishes only when
    every term does (Combinatorics/FiniteSumRing), so [dot v v] is non-negative and vanishes only at
    [v = 0]; so two vectors with the same products with every vector
    are equal ([eq_of_dot_all]). The dot product is an inner product (InnerProduct's
    [IsInnerProduct]). Cauchy-Schwarz in squared form,
    [dot u v · dot u v ≤ dot u u · dot v v], is InnerProduct's
    [inner_cauchy_schwarz] at the dot product. Given a
    square root on the non-negative elements, the Euclidean norm is
    [norm v = sqrt (dot v v)]: it is non-negative, vanishes only at
    zero, is homogeneous for non-negative scalars, bounds the dot
    product, [dot u v ≤ norm u · norm v], and satisfies the triangle
    inequality: it is InnerProductNorm's [ip_norm] at the dot product,
    whose facts these are. The square root is a section hypothesis, not
    an axiom: the axiomatic reals get one from Analysis/Sqrt.v, a layer
    this one does not import. Until 2026-10-22 this section proved them
    itself, as Topology/InnerNorm did over the reals.

    Original over section 11's DotProduct, with Mathlib's
    [Matrix.dotProduct_self_eq_zero], [real_inner_mul_inner_self_le],
    [real_inner_le_norm], [norm_smul] and [norm_add_le] as the
    statement list only.

    Contents:
    1. Positivity of the dot product
    2. The dot product as an inner product; Cauchy-Schwarz
    3. The Euclidean norm

    Layer: LinearAlgebra.
    Dependencies: DotProduct, InnerProduct, InnerProductNorm; Algebra
    Module, FreeModule, CRingTactic; Combinatorics ListSum,
    FiniteSumRing; Hierarchy Operations, Notations, Orders, Monoid,
    Ring, Field, OrderedRing, OrderedField, OrderedSquares, FinSets;
    HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets Operations Notations Orders
  Monoid Ring Field OrderedRing OrderedField OrderedSquares.
From Quince.Combinatorics Require Import ListSum FiniteSumRing.
From Quince.Algebra Require Import Module FreeModule CRingTactic.
From Quince.LinearAlgebra Require Import DotProduct InnerProduct InnerProductNorm.

Local Open Scope hierarchy_scope.

Section Positivity.

  Context {F : Type} `{IsOrderedField F}.

  (** * 1. Positivity of the dot product *)

  Lemma dot_self_nonneg {n : nat} (v : fvec (R := F) n) : 0 ≤ dot v v.
  Proof. exact (sum_fin_nonneg n _ (fun i => square_nonneg (v i))). Qed.

  Lemma dot_self_zero `{Funext} {n : nat} (v : fvec (R := F) n) (e : dot v v = 0) : v = 0.
  Proof.
    apply path_forall; intro i.
    exact (square_zero _ (sum_fin_nonneg_zero n _ (fun i => square_nonneg (v i)) e i)).
  Qed.

  (** Two vectors with the same products with every vector are equal. *)
  Lemma eq_of_dot_all `{Funext} {n : nat} (u v : fvec (R := F) n)
    (h : forall z, dot u z = dot v z)
    : u = v.
  Proof.
    assert (e : dot (u - v) (u - v) = 0).
    { refine (dot_plus_l _ _ _ @ _). rewrite (dot_neg_l v), (h (u - v)).
      exact (group_inv_r (op := plus) _). }
    pose proof (dot_self_zero _ e) as z. apply path_forall; intro j.
    refine (_ @ ap (fun w => w + v j) (ap (fun f => f j) z) @ monoid_unit_l (op := plus) _).
    change (u j = (u j - v j) + v j). cring_paths.
  Qed.

  (** * 2. The dot product as an inner product; Cauchy-Schwarz *)

  Definition isinnerproduct_dot `{Funext} {n : nat} : IsInnerProduct (fvec (R := F) n) dot
    := Build_IsInnerProduct _ _ _ _ _ _ _ _ _ _ _ dot (isleftmodule_fvec n) dot_comm dot_plus_l
         dot_scalar_l dot_self_nonneg dot_self_zero.

  Lemma dot_combination_self `{Funext} {n : nat} (a c : F) (u v : fvec (R := F) n)
    : dot (scalar a u + scalar c v) (scalar a u + scalar c v)
      = a * a * dot u u + (a * c + a * c) * dot u v + c * c * dot v v.
  Proof. pose proof (isinnerproduct_dot (n := n)). exact (inner_combination_self dot a c u v). Qed.

  Theorem cauchy_schwarz `{Funext} {n : nat} (u v : fvec (R := F) n)
    : dot u v * dot u v ≤ dot u u * dot v v.
  Proof. pose proof (isinnerproduct_dot (n := n)). exact (inner_cauchy_schwarz dot u v). Qed.

End Positivity.

(** * 3. The Euclidean norm

    The norm of InnerProductNorm at the dot product. *)

Section Norm.

  Context `{Funext} {F : Type} `{IsOrderedField F} (sqrt : F -> F)
    (sqrt_nonneg : forall x, 0 ≤ sqrt x) (sqrt_square : forall x, 0 ≤ x -> sqrt x * sqrt x = x)
    {n : nat}.

  #[local] Existing Instance isinnerproduct_dot.

  Definition norm (v : fvec (R := F) n) : F := ip_norm sqrt dot v.

  Example norm_at (v : fvec n) : norm v = sqrt (dot v v) := idpath.

  Lemma norm_nonneg (v : fvec n) : 0 ≤ norm v.
  Proof. exact (ip_norm_nonneg sqrt sqrt_nonneg dot v). Qed.

  Lemma norm_square (v : fvec n) : norm v * norm v = dot v v.
  Proof. exact (ip_norm_square sqrt sqrt_square dot v). Qed.

  (** The norm of [v] is the one non-negative [r] with [r r = dot v v]. *)
  Lemma norm_unique (v : fvec n) (r : F) (hr : 0 ≤ r) (e : r * r = dot v v) : norm v = r.
  Proof. exact (ip_norm_unique sqrt sqrt_nonneg sqrt_square dot v r hr e). Qed.

  Lemma norm_zero : norm (0 : fvec n) = 0.
  Proof. exact (ip_norm_zero sqrt sqrt_nonneg sqrt_square dot). Qed.

  Lemma norm_zero_eq (v : fvec n) (e : norm v = 0) : v = 0.
  Proof. exact (ip_norm_zero_eq sqrt sqrt_square dot v e). Qed.

  (** The standard basis vectors are unit vectors. *)
  Example norm_fbasis (j : Fin n) : norm (fbasis n j) = 1.
  Proof.
    apply norm_unique; [exact ordered_ring_zero_le_one |].
    exact (monoid_unit_l (op := mult) (one : F) @ (kronecker_refl n j)^
             @ (dot_fbasis_r (fbasis n j) j)^).
  Qed.

  Lemma norm_scalar_nonneg (c : F) (hc : 0 ≤ c) (v : fvec n)
    : norm (scalar c v) = c * norm v.
  Proof. exact (ip_norm_scalar_nonneg sqrt sqrt_nonneg sqrt_square dot c hc v). Qed.

  Theorem dot_le_norm (u v : fvec n) : dot u v ≤ norm u * norm v.
  Proof. exact (inner_le_ip_norm sqrt sqrt_nonneg sqrt_square dot u v). Qed.

  Theorem norm_triangle (u v : fvec n) : norm (u + v) ≤ norm u + norm v.
  Proof. exact (ip_norm_triangle sqrt sqrt_nonneg sqrt_square dot u v). Qed.

End Norm.
