(** Cauchy-Schwarz and the Euclidean norm over an ordered field. A sum
    of non-negative elements is non-negative and vanishes only when
    every term does, so [dot v v] is non-negative and vanishes only at
    [v = 0]. Cauchy-Schwarz in squared form,
    [dot u v · dot u v ≤ dot u u · dot v v], follows from the
    non-negativity of [dot w w] at [w = (dot v v) u - (dot u v) v],
    which is [dot v v] times the difference of the two sides. Given a
    square root on the non-negative elements, the Euclidean norm is
    [norm v = sqrt (dot v v)]: it is non-negative, vanishes only at
    zero, is homogeneous for non-negative scalars, bounds the dot
    product, [dot u v ≤ norm u · norm v], and satisfies the triangle
    inequality. The square root is a section hypothesis, not an axiom:
    the axiomatic reals get one from Analysis/Sqrt.v, a layer this one
    does not import.

    Original over section 11's DotProduct, with Mathlib's
    [Matrix.dotProduct_self_eq_zero], [real_inner_mul_inner_self_le],
    [real_inner_le_norm], [norm_smul] and [norm_add_le] as the
    statement list only.

    Contents:
    1. Sums of non-negative elements
    2. Positivity of the dot product
    3. Cauchy-Schwarz
    4. The Euclidean norm

    Layer: LinearAlgebra.
    Dependencies: DotProduct; Algebra Module, FreeModule, CRingTactic;
    Combinatorics ListSum; Hierarchy Operations, Notations, Orders,
    Monoid, Ring, Field, OrderedRing, OrderedField, OrderedSquares;
    HoTT Basics, Types, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring Field OrderedRing
  OrderedField OrderedSquares.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import Module FreeModule CRingTactic.
From Quince.LinearAlgebra Require Import DotProduct.

Local Open Scope hierarchy_scope.

Section Positivity.

  Context {F : Type} `{IsOrderedField F}.

  (** * 1. Sums of non-negative elements *)

  Lemma sum_fin_nonneg (n : nat) (f : Fin n -> F) (h : forall i, 0 ≤ f i) : 0 ≤ sum_fin n f.
  Proof.
    induction n as [| n IH].
    - exact (reflexivity 0).
    - exact (ordered_ring_plus_nonneg _ _ (IH _ (fun i => h (inl i))) (h (inr tt))).
  Qed.

  Lemma sum_fin_nonneg_zero (n : nat) (f : Fin n -> F) (h : forall i, 0 ≤ f i)
    (e : sum_fin n f = 0) (i : Fin n) : f i = 0.
  Proof.
    induction n as [| n IH]; [destruct i |].
    pose proof (sum_fin_nonneg n _ (fun j => h (inl j))) as hs.
    destruct i as [j | []].
    - exact (IH _ (fun j => h (inl j)) (nonneg_plus_zero_l _ _ hs (h (inr tt)) e) j).
    - exact (nonneg_plus_zero_r _ _ hs (h (inr tt)) e).
  Qed.

  (** * 2. Positivity of the dot product *)

  Lemma dot_self_nonneg {n : nat} (v : fvec (R := F) n) : 0 ≤ dot v v.
  Proof. exact (sum_fin_nonneg n _ (fun i => square_nonneg (v i))). Qed.

  Lemma dot_self_zero `{Funext} {n : nat} (v : fvec (R := F) n) (e : dot v v = 0) : v = 0.
  Proof.
    apply path_forall; intro i.
    exact (square_zero _ (sum_fin_nonneg_zero n _ (fun i => square_nonneg (v i)) e i)).
  Qed.

  (** * 3. Cauchy-Schwarz *)

  Lemma dot_combination_self {n : nat} (a c : F) (u v : fvec (R := F) n)
    : dot (scalar a u + scalar c v) (scalar a u + scalar c v)
      = a * a * dot u u + (a * c + a * c) * dot u v + c * c * dot v v.
  Proof.
    rewrite !dot_plus_l, !dot_plus_r, !dot_scalar_l, !dot_scalar_r, (dot_comm v u).
    cring_paths.
  Qed.

  Theorem cauchy_schwarz `{Funext} {n : nat} (u v : fvec (R := F) n)
    : dot u v * dot u v ≤ dot u u * dot v v.
  Proof.
    pose proof (dot_self_nonneg (scalar (dot v v) u + scalar (- dot u v) v)) as h.
    rewrite dot_combination_self in h.
    destruct (ordered_field_trichotomy 0 (dot v v)) as [[l | e] | g].
    - refine (transport (fun w => _ ≤ w) (cring_mult_comm _ _) (le_of_sub_nonneg _ _ _)).
      refine (nonneg_of_mult_pos_l (dot v v) _ l (transport (fun w => 0 ≤ w) _ h)).
      cring_paths.
    - rewrite (dot_self_zero v e^), (dot_zero_r u), (dot_zero_r (0 : fvec n)).
      rewrite (ring_mult_0_r (A := F) 0), (ring_mult_0_r (A := F) (dot u u)).
      exact (reflexivity 0).
    - elim (strict_ordered_ring_lt_not_le _ _ g (dot_self_nonneg v)).
  Qed.

End Positivity.

(** * 4. The Euclidean norm *)

Section Norm.

  Context {F : Type} `{IsOrderedField F} (sqrt : F -> F)
    (sqrt_nonneg : forall x, 0 ≤ sqrt x) (sqrt_square : forall x, 0 ≤ x -> sqrt x * sqrt x = x).

  Definition norm {n : nat} (v : fvec (R := F) n) : F := sqrt (dot v v).

  Example norm_at {n : nat} (v : fvec n) : norm v = sqrt (dot v v) := idpath.

  Lemma norm_nonneg {n : nat} (v : fvec n) : 0 ≤ norm v.
  Proof. exact (sqrt_nonneg _). Qed.

  Lemma norm_square {n : nat} (v : fvec n) : norm v * norm v = dot v v.
  Proof. exact (sqrt_square _ (dot_self_nonneg v)). Qed.

  (** The norm of [v] is the one non-negative [r] with [r r = dot v v]. *)
  Lemma norm_unique {n : nat} (v : fvec n) (r : F) (hr : 0 ≤ r) (e : r * r = dot v v)
    : norm v = r.
  Proof. exact (square_inj_nonneg _ _ (norm_nonneg v) hr (norm_square v @ e^)). Qed.

  Lemma norm_zero {n : nat} : norm (0 : fvec n) = 0.
  Proof.
    apply norm_unique; [exact (reflexivity 0) |].
    exact (ring_mult_0_l 0 @ (dot_zero_l 0)^).
  Qed.

  Lemma norm_zero_eq `{Funext} {n : nat} (v : fvec n) (e : norm v = 0) : v = 0.
  Proof.
    apply dot_self_zero. exact ((norm_square v)^ @ ap (fun w => w * w) e @ ring_mult_0_l 0).
  Qed.

  (** The standard basis vectors are unit vectors. *)
  Example norm_fbasis {n : nat} (j : Fin n) : norm (fbasis n j) = 1.
  Proof.
    apply norm_unique; [exact ordered_ring_zero_le_one |].
    exact (monoid_unit_l (op := mult) (one : F) @ (kronecker_refl n j)^
             @ (dot_fbasis_r (fbasis n j) j)^).
  Qed.

  Lemma norm_scalar_nonneg {n : nat} (c : F) (hc : 0 ≤ c) (v : fvec n)
    : norm (scalar c v) = c * norm v.
  Proof.
    apply norm_unique; [exact (ordered_ring_mult_nonneg _ _ hc (norm_nonneg v)) |].
    rewrite dot_scalar_l, dot_scalar_r, <- (norm_square v). cring_paths.
  Qed.

  Theorem dot_le_norm `{Funext} {n : nat} (u v : fvec n) : dot u v ≤ norm u * norm v.
  Proof.
    apply le_of_square_le; [exact (ordered_ring_mult_nonneg _ _ (norm_nonneg u) (norm_nonneg v)) |].
    refine (transport (fun w => _ ≤ w) _ (cauchy_schwarz u v)).
    rewrite <- (norm_square u), <- (norm_square v). cring_paths.
  Qed.

  Theorem norm_triangle `{Funext} {n : nat} (u v : fvec n) : norm (u + v) ≤ norm u + norm v.
  Proof.
    apply le_of_square_le; [exact (ordered_ring_plus_nonneg _ _ (norm_nonneg u) (norm_nonneg v)) |].
    rewrite norm_square, dot_plus_l, !dot_plus_r, (dot_comm v u).
    pose proof (dot_le_norm u v) as h.
    refine (transport (fun w => _ ≤ w) (_ : (norm u * norm u + norm u * norm v)
                                             + (norm u * norm v + norm v * norm v) = _) _).
    - cring_paths.
    - rewrite (norm_square u), (norm_square v).
      exact (ordered_ring_plus_le _ _ _ _ (ordered_ring_plus_le_l _ _ _ h)
               (ordered_ring_plus_le_r _ _ _ h)).
  Qed.

End Norm.
