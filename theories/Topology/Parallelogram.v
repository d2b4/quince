(** Midpoints and the parallelogram law. In a left module [V] over
    the reals a convex subset ([IsConvex R C] of Algebra/Convex)
    contains the midpoint of any two of its points. In
    a real inner product space the parallelogram law
    [‖u + v‖² + ‖u - v‖² = 2‖u‖² + 2‖v‖²] holds, and its form at a
    midpoint, [‖y - z‖² + 4‖x - m‖² = 2‖x - y‖² + 2‖x - z‖²] for
    [m] the midpoint of [y] and [z], is the estimate behind the nearest
    point of a convex set ([NearestPoint]). The tactic [inner_expand]
    expands an inner product of sums, negatives and scalar multiples.

    Original; the statements are the textbook ones (Kreyszig,
    Introductory Functional Analysis with Applications, sections 3.1
    and 3.3), with Mathlib's [midpoint] and
    [parallelogram_law] read for the shapes.

    Contents:
    1. Midpoints
    2. The parallelogram law
    3. Examples

    Layer: Topology.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Algebra Require Import Module Convex.
From Quince.Analysis Require Import Sequences.
From Quince.Numbers Require Import Linarith.
From Quince.LinearAlgebra Require Import InnerProduct.

Local Open Scope hierarchy_scope.

Ltac inner_expand ip :=
  rewrite ?(inner_plus_l ip), ?(inner_plus_r ip), ?(inner_neg_l ip), ?(inner_neg_r ip),
    ?(inner_scalar_l ip), ?(inner_scalar_r ip).

(** * 1. Midpoints *)

Section Midpoint.

  Definition midpoint `{lem : ExcludedMiddle} `{ua : Univalence}
      {V : Type} `{H : Plus V} `{H2 : Scalar R V}
      (y z : V) : V := scalar (1 / 2) y + scalar (1 / 2) z.

  Lemma convex_midpoint `{lem : ExcludedMiddle} `{ua : Univalence}
      {V : Type} `{H : Plus V} `{H2 : Scalar R V}
      (C : V -> HProp) (cC : IsConvex R C) (y z : V) (hy : C y) (hz : C z)
    : C (midpoint y z).
  Proof.
    pose proof (cC y z (1 / 2) hy hz (Rlt_le_incl _ _ (Rhalf_pos 1 Rlt_0_1))
                (ltac:(linarith) : 1 / 2 ≤ 1)) as h.
    refine (transport (fun t => C (scalar (1 / 2) y + scalar t z)) _ h).
    cfield_paths. exact (Rlt_neq _ Rlt_0_2).
  Qed.

End Midpoint.

(** * 2. The parallelogram law *)

(** [midpoint_identity] over its six inner products, with [h] for
    [1 / 2]: a ring identity once [2 * h = 1], proved without
    [cfield_paths], which does not finish on the expanded goal. *)
Local Lemma midpoint_identity_scalars `{ua : Univalence} (h a b c d e f : R) (hh : 2 * h = 1)
  : d - e + (- e - - f)
    + 2 * 2 * (a - (h * b + h * c)
               + (- (h * b + h * c)
                  - - (h * (h * d) + h * (h * e) + (h * (h * e) + h * (h * f)))))
    = 2 * (a - b + (- b - - d)) + 2 * (a - c + (- c - - f)).
Proof.
  transitivity (2 * (a - b + (- b - - d)) + 2 * (a - c + (- c - - f))
                + (2 * h - 1) * (- (2 * 2) * b - 2 * 2 * c + (2 * h + 1) * (d + 2 * e + f))).
  - cring_paths.
  - rewrite hh. cring_paths.
Qed.

Section Parallelogram.

  Lemma inner_minus_self `{lem : ExcludedMiddle} `{ua : Univalence}
      {V : Type} `{H : Plus V} `{H0 : Zero V} `{H1 : Neg V} `{H2 : Scalar R V} (ip : V -> V -> R)
      `{IsInnerProduct0 : !IsInnerProduct V ip} (u v : V)
    : ip (u - v) (u - v) = ip u u - 2 * ip u v + ip v v.
  Proof. inner_expand ip. rewrite (inner_sym ip v u). cring_paths. Qed.

  Theorem parallelogram `{lem : ExcludedMiddle} `{ua : Univalence}
      {V : Type} `{H : Plus V} `{H0 : Zero V} `{H1 : Neg V} `{H2 : Scalar R V} (ip : V -> V -> R)
      `{IsInnerProduct0 : !IsInnerProduct V ip} (u v : V)
    : ip (u + v) (u + v) + ip (u - v) (u - v) = 2 * ip u u + 2 * ip v v.
  Proof. inner_expand ip. rewrite (inner_sym ip v u). cring_paths. Qed.

  Lemma midpoint_identity `{lem : ExcludedMiddle} `{ua : Univalence}
      {V : Type} `{H : Plus V} `{H0 : Zero V} `{H1 : Neg V} `{H2 : Scalar R V} (ip : V -> V -> R)
      `{IsInnerProduct0 : !IsInnerProduct V ip} (x y z : V)
    : ip (y - z) (y - z) + 2 * 2 * ip (x - midpoint y z) (x - midpoint y z)
      = 2 * ip (x - y) (x - y) + 2 * ip (x - z) (x - z).
  Proof.
    unfold midpoint. inner_expand ip. inner_expand ip.
    rewrite (inner_sym ip y x), (inner_sym ip z x), (inner_sym ip z y).
    refine (midpoint_identity_scalars (1 / 2) _ _ _ _ _ _ _).
    cfield_paths. exact (Rlt_neq _ Rlt_0_2).
  Qed.

End Parallelogram.

(** * 3. Examples

    On the reals as a module over themselves, the midpoint of [0] and
    [2] is [1]. *)

Example midpoint_R `{lem : ExcludedMiddle} `{ua : Univalence} : midpoint (V := R) 0 2 = 1.
Proof.
  unfold midpoint. change (1 / 2 * 0 + 1 / 2 * 2 = (1 : R)).
  cfield_paths. exact (Rlt_neq _ Rlt_0_2).
Qed.
