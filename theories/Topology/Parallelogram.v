(** Convex subsets, subspaces and the parallelogram law. In a left
    module [V] over the reals a subset [C] is convex ([IsConvex C]) when
    it contains [t y + (1 - t) z] for [y], [z] in [C] and [0 ≤ t ≤ 1],
    so in particular the midpoint of [y] and [z]; a subspace is a
    submodule ([IsSubmodule] of Algebra/Submodule) and is convex. In
    a real inner product space the parallelogram law
    [‖u + v‖² + ‖u - v‖² = 2‖u‖² + 2‖v‖²] holds, and its form at a
    midpoint, [‖y - z‖² + 4‖x - m‖² = 2‖x - y‖² + 2‖x - z‖²] for
    [m] the midpoint of [y] and [z], is the estimate behind the nearest
    point of a convex set ([NearestPoint]). The tactic [inner_expand]
    expands an inner product of sums, negatives and scalar multiples.

    Original; the statements are the textbook ones (Kreyszig,
    Introductory Functional Analysis with Applications, sections 3.1
    and 3.3), with Mathlib's [Convex] and [Submodule] and
    [parallelogram_law] read for the shapes.

    Contents:
    1. Convex subsets and subspaces
    2. The parallelogram law
    3. Examples

    Layer: Topology.
    Dependencies: InnerProduct; Analysis Sequences; Algebra Subgroup,
    Module, Submodule;
    Numbers Linarith; Reals Axioms, Ring, Order, Inequalities;
    Hierarchy Operations, Notations, Orders, Monoid, Ring, Field,
    OrderedRing, OrderedField, OrderedSquares; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring Field OrderedRing
  OrderedField OrderedSquares.
From Quince.Reals Require Import Axioms Ring Order Inequalities.
From Quince.Algebra Require Import Subgroup Module Submodule.
From Quince.Analysis Require Import Sequences.
From Quince.Numbers Require Import Linarith.
From Quince.Topology Require Import InnerProduct.

Local Open Scope hierarchy_scope.

Ltac inner_expand ip :=
  rewrite ?(inner_plus_l ip), ?(inner_plus_r ip), ?(inner_neg_l ip), ?(inner_neg_r ip),
    ?(inner_scalar_l ip), ?(inner_scalar_r ip).

(** * 1. Convex subsets and subspaces *)

Section Convex.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} `{!IsLeftModule R V}.

  Definition midpoint (y z : V) : V := scalar (1 / 2) y + scalar (1 / 2) z.

  Definition IsConvex (C : V -> HProp) : Type
    := forall (t : R) (y z : V), 0 ≤ t -> t ≤ 1 -> C y -> C z -> C (scalar t y + scalar (1 - t) z).

  Lemma convex_midpoint (C : V -> HProp) (cC : IsConvex C) (y z : V) (hy : C y) (hz : C z)
    : C (midpoint y z).
  Proof.
    pose proof (cC (1 / 2) y z (Rlt_le_incl _ _ (Rhalf_pos 1 Rlt_0_1))
                (ltac:(linarith) : 1 / 2 ≤ 1) hy hz) as h.
    refine (transport (fun t => C (scalar (1 / 2) y + scalar t z)) _ h).
    field_paths. exact (Rlt_Req_neq' _ Rlt_0_2).
  Qed.

  Context (M : V -> HProp) `{!IsSubmodule (R := R) M}.

  Lemma subspace_convex : IsConvex M.
  Proof.
    intros t y z _ _ hy hz.
    exact (subgroup_op M _ _ (submodule_scalar (R := R) M t y hy)
             (submodule_scalar (R := R) M (1 - t) z hz)).
  Qed.

End Convex.

(** * 2. The parallelogram law *)

Section Parallelogram.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsInnerProduct V ip}.

  Lemma inner_minus_self (u v : V)
    : ip (u - v) (u - v) = ip u u - 2 * ip u v + ip v v.
  Proof. inner_expand ip. rewrite (inner_sym ip v u). ring_paths. Qed.

  Theorem parallelogram (u v : V)
    : ip (u + v) (u + v) + ip (u - v) (u - v) = 2 * ip u u + 2 * ip v v.
  Proof. inner_expand ip. rewrite (inner_sym ip v u). ring_paths. Qed.

  Lemma midpoint_identity (x y z : V)
    : ip (y - z) (y - z) + 2 * 2 * ip (x - midpoint y z) (x - midpoint y z)
      = 2 * ip (x - y) (x - y) + 2 * ip (x - z) (x - z).
  Proof.
    unfold midpoint. inner_expand ip. inner_expand ip.
    rewrite (inner_sym ip y x), (inner_sym ip z x), (inner_sym ip z y).
    field_paths. exact (Rlt_Req_neq' _ Rlt_0_2).
  Qed.

End Parallelogram.

(** * 3. Examples

    On the reals as a module over themselves, the midpoint of [0] and
    [2] is [1]; every module is convex and a subspace of itself. *)

Example midpoint_R : midpoint (V := R) 0 2 = 1.
Proof.
  unfold midpoint. change (1 / 2 * 0 + 1 / 2 * 2 = (1 : R)).
  field_paths. exact (Rlt_Req_neq' _ Rlt_0_2).
Qed.

Example issubmodule_full {V : Type} `{Plus V, Zero V, Neg V, Scalar R V}
  : IsSubmodule (R := R) (fun _ : V => Build_HProp Unit)
  := Build_IsSubmodule _ _ _ _ _ _ _
       (Build_IsSubgroup _ _ _ _ _ _ tt (fun _ _ _ _ => tt) (fun _ _ => tt)) (fun _ _ _ => tt).

Example isconvex_full {V : Type} `{Plus V, Zero V, Neg V, Scalar R V}
  : IsConvex (fun _ : V => Build_HProp Unit)
  := fun _ _ _ _ _ _ _ => tt.
