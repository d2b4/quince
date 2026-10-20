(** Convex sets and convex functions on [Rⁿ], and their gradients. A
    function supported by a field [g] on a convex set,
    [f x + ⟨g x, y - x⟩ ≤ f y], is convex: at a convex combination [z]
    of [x] and [y] the two supporting inequalities, weighted, cancel
    their gradient terms. Conversely a convex function with gradient
    [g x] at each point is supported by [g]: its restriction to the
    segment from [x] to [y] is a convex function of one variable with
    derivative [⟨g x, y - x⟩] at [0], so the tangent inequality of
    Optimization/ConvexTangent applies between [0] and [1]. At a
    stationary point a convex function has its minimum.

    Original; Boyd and Vandenberghe, *Convex Optimization*, sections
    2.1.4, 3.1.1, 3.1.3 and 4.2.3, for the statements.

    Contents:
    1. Convex sets and convex functions
    2. Supported functions are convex
    3. Convex functions are supported by their gradients
    4. Stationary points

    Layer: Optimization.
    Dependencies: ConvexSet, ConvexFunction, ConvexTangent; Analysis
    Derivatives, FrechetDerivative, DirectionalDerivative, Gradient,
    LineDerivative; LinearAlgebra DotProduct; Algebra Module,
    FreeModule; Reals Axioms, Ring, Order, Inequalities; Hierarchy
    Operations, Notations, Orders, Monoid, Ring, Field, OrderedRing,
    HPropLattice, Subsets; HoTT Basics, Types,
    Spaces.Finite.Fin.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring Field OrderedRing
  HPropLattice Subsets OrderedSquares.
From Quince.Reals Require Import Axioms Ring Order Inequalities.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import Derivatives FrechetDerivative DirectionalDerivative Gradient
  LineDerivative.
From Quince.Optimization Require Import ConvexSet ConvexFunction ConvexTangent.

Local Open Scope hierarchy_scope.

(** * 1. Convex sets and convex functions *)

Definition IsConvexSetVec {n : nat} (C : fvec (R := R) n -> HProp) : Type
  := forall x y t, C x -> C y -> 0 ≤ t -> t ≤ 1 -> C (scalar t x + scalar (1 - t) y).

Example isconvexsetvec_at {n : nat} (C : fvec (R := R) n -> HProp)
  : IsConvexSetVec C
    = forall x y t, C x -> C y -> 0 ≤ t -> t ≤ 1 -> C (scalar t x + scalar (1 - t) y)
  := idpath.

Definition IsConvexOnVec {n : nat} (C : fvec (R := R) n -> HProp) (f : fvec n -> R) : Type
  := forall x y t, C x -> C y -> 0 ≤ t -> t ≤ 1
     -> f (scalar t x + scalar (1 - t) y) ≤ t * f x + (1 - t) * f y.

Example isconvexonvec_at {n : nat} (C : fvec (R := R) n -> HProp) (f : fvec n -> R)
  : IsConvexOnVec C f
    = forall x y t, C x -> C y -> 0 ≤ t -> t ≤ 1
      -> f (scalar t x + scalar (1 - t) y) ≤ t * f x + (1 - t) * f y
  := idpath.

(** [f] lies above its tangent planes [f x + ⟨g x, y - x⟩] on [C]. *)
Definition IsSupportedOnVec {n : nat} (C : fvec (R := R) n -> HProp) (f : fvec n -> R)
  (g : fvec n -> fvec n) : Type
  := forall x y, C x -> C y -> f x + dot (g x) (y - x) ≤ f y.

Example issupportedonvec_at {n : nat} (C : fvec (R := R) n -> HProp) (f : fvec n -> R)
  (g : fvec n -> fvec n)
  : IsSupportedOnVec C f g = forall x y, C x -> C y -> f x + dot (g x) (y - x) ≤ f y
  := idpath.

Definition convex_vec_top {n : nat} : IsConvexSetVec (n := n) ⊤ := fun _ _ _ _ _ _ _ => tt.

Section ConvexVec.

  Context `{Funext}.

  (** * 2. Supported functions are convex *)

  Lemma combination_offsets {n : nat} (x y : fvec (R := R) n) (t : R)
    : scalar t (x - (scalar t x + scalar (1 - t) y))
      + scalar (1 - t) (y - (scalar t x + scalar (1 - t) y)) = 0.
  Proof.
    apply path_forall. intros k.
    change (t * (x k + - (t * x k + (1 - t) * y k))
            + (1 - t) * (y k + - (t * x k + (1 - t) * y k)) = 0).
    ring_paths.
  Qed.

  Theorem convex_of_supported_vec {n : nat} (C : fvec (R := R) n -> HProp)
    (hC : IsConvexSetVec C) (f : fvec n -> R) (g : fvec n -> fvec n)
    (hs : IsSupportedOnVec C f g)
    : IsConvexOnVec C f.
  Proof.
    intros x y t cx cy p q.
    pose (z := scalar t x + scalar (1 - t) y).
    pose proof (hC x y t cx cy p q : C z) as cz.
    assert (e : t * dot (g z) (x - z) + (1 - t) * dot (g z) (y - z) = 0).
    { rewrite <- (dot_scalar_r t), <- (dot_scalar_r (1 - t)), <- dot_plus_r. unfold z.
      rewrite combination_offsets.
      exact (dot_zero_r _). }
    refine (Rle_rewrite_l _ (Rplus_le_compat _ _ _ _
              (Rmult_le_compat_l _ _ _ p (hs z x cz cx))
              (Rmult_le_compat_l _ _ _ (sub_nonneg_of_le _ _ q) (hs z y cz cy)))).
    refine (_ @ ap (fun s => f z + s) e @ _); unfold z; ring_paths.
  Qed.

  (** * 3. Convex functions are supported by their gradients *)

  Lemma line_point_combination {n : nat} (x h : fvec (R := R) n) (s1 s2 t : R)
    : line_point x h (t * s1 + (1 - t) * s2)
      = scalar t (line_point x h s1) + scalar (1 - t) (line_point x h s2).
  Proof.
    apply path_forall. intros k.
    change (x k + (t * s1 + (1 - t) * s2) * h k
            = t * (x k + s1 * h k) + (1 - t) * (x k + s2 * h k)).
    ring_paths.
  Qed.

  Lemma line_point_segment {n : nat} (x y : fvec (R := R) n) (s : R)
    : line_point x (y - x) s = scalar s y + scalar (1 - s) x.
  Proof.
    apply path_forall. intros k.
    change (x k + s * (y k + - x k) = s * y k + (1 - s) * x k). ring_paths.
  Qed.

  Lemma line_point_one {n : nat} (x y : fvec (R := R) n) : line_point x (y - x) 1 = y.
  Proof.
    apply path_forall. intros k. change (x k + 1 * (y k + - x k) = y k). ring_paths.
  Qed.

  (** The segment from [x] to [y], parametrised by [[0, 1]]. *)
  Definition unit_interval : R -> HProp := fun s => Build_HProp ((0 ≤ s) * (s ≤ 1)).

  Example unit_interval_at (s : R) : unit_interval s = Build_HProp ((0 ≤ s) * (s ≤ 1))
    := idpath.

  Lemma convex_on_segment {n : nat} (C : fvec (R := R) n -> HProp) (hC : IsConvexSetVec C)
    (f : fvec n -> R) (hf : IsConvexOnVec C f) (x y : fvec n) (cx : C x) (cy : C y)
    : IsConvexOn unit_interval (fun s => f (line_point x (y - x) s)).
  Proof.
    intros s1 s2 t c1 c2 p q.
    rewrite line_point_combination.
    refine (hf _ _ t _ _ p q).
    - rewrite line_point_segment. exact (hC y x s1 cy cx (fst c1) (snd c1)).
    - rewrite line_point_segment. exact (hC y x s2 cy cx (fst c2) (snd c2)).
  Qed.

  Theorem tangent_of_convex_vec {n : nat} (C : fvec (R := R) n -> HProp)
    (hC : IsConvexSetVec C) (f : fvec n -> R) (hf : IsConvexOnVec C f) (x y g : fvec n)
    (cx : C x) (cy : C y) (hg : HasGradientAt f x g)
    : f x + dot g (y - x) ≤ f y.
  Proof.
    pose proof (transport (fun p => HasGradientAt f p g) (add_scalar_zero x (y - x))^ hg) as hg0.
    pose proof (line_deriv f x (y - x) g 0 hg0) as hd.
    pose proof (tangent_of_convex unit_interval _ (convex_on_segment C hC f hf x y cx cy)
                  0 1 _ (Rle_refl 0, Rlt_le_incl _ _ Rlt_0_1)
                  (Rlt_le_incl _ _ Rlt_0_1, Rle_refl 1) hd) as h.
    change (f (x + scalar 0 (y - x)) + dot g (y - x) * (1 - 0) ≤ f (line_point x (y - x) 1))
      in h.
    rewrite add_scalar_zero, line_point_one in h.
    exact (Rle_rewrite_l (ap (fun s => f x + s) (ltac:(ring_paths) : dot g (y - x) * (1 - 0)
                                                                  = dot g (y - x))) h).
  Qed.

  Corollary supported_of_convex_vec {n : nat} (C : fvec (R := R) n -> HProp)
    (hC : IsConvexSetVec C) (f : fvec n -> R) (hf : IsConvexOnVec C f) (g : fvec n -> fvec n)
    (hg : forall x, C x -> HasGradientAt f x (g x))
    : IsSupportedOnVec C f g.
  Proof.
    intros x y cx cy. exact (tangent_of_convex_vec C hC f hf x y (g x) cx cy (hg x cx)).
  Qed.

  (** * 4. Stationary points *)

  Corollary convex_stationary_min_vec {n : nat} (C : fvec (R := R) n -> HProp)
    (hC : IsConvexSetVec C) (f : fvec n -> R) (hf : IsConvexOnVec C f) (x : fvec n)
    (cx : C x) (hg : HasGradientAt f x 0)
    : forall y, C y -> f x ≤ f y.
  Proof.
    intros y cy. pose proof (tangent_of_convex_vec C hC f hf x y 0 cx cy hg) as h.
    rewrite dot_zero_l in h. exact (Rle_rewrite_l (ltac:(ring_paths) : f x + 0 = f x) h).
  Qed.

End ConvexVec.
