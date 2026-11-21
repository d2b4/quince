(** Convex subsets of a module. For a left module [V] over a ring [K]
    with an order, a subset [C] of [V] is convex ([IsConvex K C]) when
    it contains [t x + (1 - t) y] for [x] and [y] in [C] and
    [0 ≤ t ≤ 1]. The definition needs only the operations; no law of
    the module or the order is used. The whole module and intersections
    of convex subsets are convex, and so is every submodule, since it is
    closed under scalar multiples and sums. Convex subsets of the reals
    (Optimization/ConvexSet), of [Rⁿ] (Optimization/ConvexVec) and of a
    real inner product space (Topology/NearestPoint) are this
    definition at [K := R].

    A function [f : V -> K] is convex on [C] ([IsConvexFun K C f]) when
    [f (t x + (1 - t) y) ≤ t * f x + (1 - t) * f y] for [x] and [y] in
    [C] and [0 ≤ t ≤ 1]. Convex functions on the reals
    (Analysis/ConvexFunction), on [Rⁿ] (Optimization/ConvexVec) and on a
    real Hilbert space (Differential/ConvexWeakLSC) are this definition
    at [K := R].

    Original; Boyd and Vandenberghe, *Convex Optimization*, 2.1.4,
    p. 23, for convex sets and 3.1.1, p. 67, for convex functions, with
    Mathlib's [Convex] read for its shape (the scalars explicit, the
    space implicit). The book and Mathlib's [ConvexOn] also ask the
    domain [C] of a convex function to be convex; [IsConvexFun] does
    not, and [f] is defined on all of [V].

    Contents:
    1. Convex subsets
    2. Convex functions
    3. Examples

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring HPropLattice Subsets.
From Quince.Algebra Require Import Subgroup Module Submodule.

Local Open Scope hierarchy_scope.

(** * 1. Convex subsets *)

Section Convex.

  Context (K : Type) {V : Type} `{Plus K, Zero K, One K, Neg K, Le K} `{Plus V, Scalar K V}.

  Definition IsConvex (C : V -> HProp) : Type
    := forall (x y : V) (t : K), C x -> C y -> 0 ≤ t -> t ≤ 1
       -> C (scalar t x + scalar (1 - t) y).

  Definition convex_top : IsConvex ⊤ := fun _ _ _ _ _ _ _ => tt.

  Definition convex_meet (C D : V -> HProp) (hC : IsConvex C) (hD : IsConvex D)
    : IsConvex (C ⊓ D)
    := fun x y t cx cy p q => (hC x y t (fst cx) (fst cy) p q, hD x y t (snd cx) (snd cy) p q).

End Convex.

Arguments convex_top K {V _ _ _ _ _ _ _}.
Arguments convex_meet K {V _ _ _ _ _ _ _} C D hC hD.

Section Submodule.

  Context (K : Type) {V : Type} `{Plus K, Zero K, One K, Neg K, Le K}
    `{Plus V, Zero V, Neg V, Scalar K V} (M : V -> HProp) `{!IsSubmodule (R := K) M}.

  (** A submodule is closed under the two scalar multiples and their
      sum, whatever [t] is. *)
  Lemma submodule_convex : IsConvex K M.
  Proof.
    intros x y t hx hy _ _.
    exact (subgroup_op M _ _ (submodule_scalar (R := K) M t x hx)
             (submodule_scalar (R := K) M (1 - t) y hy)).
  Qed.

End Submodule.

(** * 2. Convex functions *)

Section ConvexFun.

  Context (K : Type) {V : Type} `{Plus K, Mult K, Zero K, One K, Neg K, Le K} `{Plus V, Scalar K V}.

  Definition IsConvexFun (C : V -> HProp) (f : V -> K) : Type
    := forall (x y : V) (t : K), C x -> C y -> 0 ≤ t -> t ≤ 1
       -> f (scalar t x + scalar (1 - t) y) ≤ t * f x + (1 - t) * f y.

End ConvexFun.

(** * 3. Examples

    Convexity of a set and of a function unfold to their defining
    inequalities, and in any ring, as a module over itself, the zero
    submodule [{0}] is convex. *)

Example isconvex_at (K : Type) {V : Type} `{Plus K, Zero K, One K, Neg K, Le K} `{Plus V, Scalar K V}
  (C : V -> HProp)
  : IsConvex K C
    = forall (x y : V) (t : K), C x -> C y -> 0 ≤ t -> t ≤ 1 -> C (scalar t x + scalar (1 - t) y)
  := idpath.

Example isconvexfun_at (K : Type) {V : Type} `{Plus K, Mult K, Zero K, One K, Neg K, Le K}
  `{Plus V, Scalar K V} (C : V -> HProp) (f : V -> K)
  : IsConvexFun K C f
    = forall (x y : V) (t : K), C x -> C y -> 0 ≤ t -> t ≤ 1
      -> f (scalar t x + scalar (1 - t) y) ≤ t * f x + (1 - t) * f y
  := idpath.

Example convex_zero (K : Type) `{IsRing K, Le K}
  : IsConvex K (fun x : K => Build_HProp (x = 0))
  := submodule_convex K (fun x : K => Build_HProp (x = 0)).
