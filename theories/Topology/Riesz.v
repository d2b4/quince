(** The Riesz representation theorem. Every bounded linear functional
    [f] on a Hilbert space is [ip z] for exactly one vector [z]
    ([riesz]). If [f] vanishes everywhere, [z] is [0]. Otherwise some
    [f x₀] is non-zero, and the orthogonal projection of
    [OrthoProjection] onto the kernel of [f], which is closed, gives
    [w = x₀ - P x₀], orthogonal to the kernel with [f w = f x₀]; for
    each [x], [x - (f x / f w) w] lies in the kernel, so
    [ip w x = (f x / f w) ‖w‖²], and [z = (f w / ‖w‖²) w] represents
    [f]. Uniqueness is [inner_ext]. The representing vector attains
    the bound: [f z = ‖z‖²] and [|f x| ≤ ‖z‖ ‖x‖].

    Like the projection, the theorem takes [ExcludedMiddle] and
    countable choice for families of sets ([HasTrChoice 0 nat]) as
    section hypotheses; [ExcludedMiddle] also decides whether [f]
    vanishes everywhere.

    Original; the statement is the textbook one (Kreyszig,
    Introductory Functional Analysis with Applications, section 3.8,
    theorem 3.8-1), with Mathlib's [InnerProductSpace.toDual] read for
    the shape. FormalML's CertRL/LM/continuous_linear_map covers it but
    is LGPL-3 and was not used.

    Contents:
    1. Representing vectors are unique
    2. The representation theorem
    3. The norm of the representing vector

    Layer: Topology.
    Dependencies: Metric, Compact, CompleteMetric,
    InnerNorm, Hilbert, Parallelogram, NearestPoint, NearestExists,
    OrthoProjection, LinearFunctional; LinearAlgebra InnerProduct; Algebra Module, ModuleHom; Numbers
    Linarith; Reals Axioms, Ring, Order, Inequalities, Abs; Hierarchy
    Operations, Notations, Orders, Monoid, Ring, Field, OrderedRing,
    OrderedField, OrderedSquares, HPropLattice, Subsets; HoTT Basics,
    Types, Truncations, ExcludedMiddle, Projective.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Projective.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring Field OrderedRing
  OrderedField OrderedSquares HPropLattice Subsets.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs.
From Quince.Algebra Require Import Module ModuleHom.
From Quince.Numbers Require Import Linarith.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import Metric Compact CompleteMetric InnerNorm Hilbert
  Parallelogram NearestPoint NearestExists OrthoProjection LinearFunctional.

Local Open Scope hierarchy_scope.

(** * 1. Representing vectors are unique *)

Section Unique.

  Context `{Funext} {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsInnerProduct V ip}.

  Global Instance ishprop_representing (f : V -> R)
    : IsHProp {z : V & forall x : V, f x = ip z x}.
  Proof.
    apply hprop_allpath. intros [z h] [z' h'].
    pose proof (ishset_metric (inner_dist ip)).
    refine (path_sigma_hprop (z; h) (z'; h') (inner_ext ip z z' (fun y => (h y)^ @ h' y))).
  Defined.

End Unique.

(** * 2. The representation theorem *)

Section Riesz.

  Context `{Funext} `{ExcludedMiddle} `{HasTrChoice 0 nat} {V : Type}
    `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R) `{!IsHilbert V ip}.

  Theorem riesz (f : V -> R) `{!IsModuleHom (R := R) f} (bf : IsBounded ip f)
    : {z : V & forall x : V, f x = ip z x}.
  Proof.
    pose (kK := closed_kernel ip f bf).
    destruct (LEM (merely {x0 : V & f x0 <> 0}) _) as [n | n].
    2: { refine (0; fun x => _). rewrite (inner_zero_l ip).
         destruct (ordered_field_trichotomy (f x) 0) as [[l | e] | g]; [| exact e |].
         - elim (n (tr (x; fun e => Rlt_irrefl 0 (transport (fun t => t < 0) e l)))).
         - elim (n (tr (x; fun e => Rlt_irrefl 0 (transport (fun t => 0 < t) e g)))). }
    strip_truncations. destruct n as [x0 n0].
    pose (w := x0 - ortho_proj ip (kernel_hprop f) kK x0).
    assert (fw : f w = f x0).
    { unfold w. rewrite (modulehom_minus f).
      rewrite (ortho_proj_mem ip (kernel_hprop f) kK x0 : f _ = 0). ring_paths. }
    pose proof (ortho_proj_perp ip (kernel_hprop f) kK x0 : orthogonal_complement ip (kernel_hprop f) w)
      as pw.
    assert (nw : f w <> 0) by (rewrite fw; exact n0).
    assert (hq : 0 < ip w w).
    { destruct (inner_self_nonneg ip w) as [l | e]; [exact l |].
      elim (nw (ap f (inner_self_zero ip w e^) @ modulehom_zero f)). }
    refine (scalar (f w / ip w w) w; fun x => _).
    rewrite (inner_scalar_l ip).
    pose (t := f x / f w).
    assert (kv : f (x - scalar t w) = 0).
    { rewrite (modulehom_minus f), (modulehom_scalar f). unfold t, scalar, scalar_self. field_paths.
      exact (fun r => match nw (Req_paths _ _ r) with end). }
    pose proof (pw _ kv) as e.
    rewrite (inner_plus_r ip), (inner_neg_r ip), (inner_scalar_r ip) in e.
    assert (e2 : ip w x = t * ip w w).
    { pose proof (Rle_of_eq _ _ e). pose proof (Rle_of_eq _ _ e^).
      apply Rle_antisym; linarith. }
    rewrite e2. unfold t. field_paths.
    split; [exact (fun r => match nw (Req_paths _ _ r) with end) | exact (Rlt_Req_neq' _ hq)].
  Qed.

  Example riesz_inner (z : V) : (riesz (ip z) (isbounded_inner ip z)).1 = z.
  Proof.
    exact (inner_ext ip _ _ (fun y => ((riesz (ip z) (isbounded_inner ip z)).2 y)^)).
  Qed.

  (** * 3. The norm of the representing vector *)

  Context (f : V -> R) `{!IsModuleHom (R := R) f} (bf : IsBounded ip f).

  Lemma riesz_self : f (riesz f bf).1 = ip (riesz f bf).1 (riesz f bf).1.
  Proof. exact ((riesz f bf).2 _). Qed.

  Lemma riesz_bound (x : V) : Rabs (f x) ≤ inner_norm ip (riesz f bf).1 * inner_norm ip x.
  Proof. rewrite ((riesz f bf).2 x). exact (inner_abs_le_norm ip _ _). Qed.

End Riesz.
