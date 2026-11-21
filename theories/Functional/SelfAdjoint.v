(** Self-adjoint operators on a real inner product space
    ([IsSelfAdjoint]), and the operator norm of a self-adjoint operator
    as the least bound of its quadratic form: [|⟨T v, v⟩| ≤ ‖T‖ ‖v‖²]
    for every bounded [T] ([quadratic_le_op_norm]), and a bound
    [|⟨T v, v⟩| ≤ c ‖v‖²] gives [‖T‖ ≤ c] when [T] is self-adjoint
    ([op_norm_le_quadratic]).

    Written here, for the statement van Neerven, *Functional Analysis*
    (arXiv 2112.11166v8), Problem 9.7, p. 336, poses for normal
    operators on a nonzero complex Hilbert space,
    [‖T‖ = sup {|(T x | x)| : ‖x‖ = 1}]. Here the space is a real inner
    product space, not assumed complete, and the operator self-adjoint;
    the supremum is stated as the two inequalities above, which need no
    nonzero vector. The proof is not van Neerven's spectral hint but
    polarisation: [⟨T(u + w), u + w⟩ − ⟨T(u − w), u − w⟩ = 4 ⟨T u, w⟩]
    ([polarisation_selfadjoint]), with the parallelogram law, at
    [w = s T u] for [s = 1 / c].

    Contents:
    1. Self-adjoint operators
    2. The quadratic form and the operator norm
    3. Examples

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import OrderedRing.
From Quince.Hierarchy Require Import OrderedSquares.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Positivity.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import ModuleHom.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import InnerNorm.
From Quince.Topology Require Import Parallelogram.
From Quince.Functional Require Import NormedInstances.
From Quince.Functional Require Import BoundedLinear.
From Quince.Functional Require Import OperatorNorm.

Local Open Scope hierarchy_scope.

Section SelfAdjoint.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsInnerProduct V ip}.

  (** * 1. Self-adjoint operators *)

  Definition IsSelfAdjoint (T : V -> V) : Type := forall u v, ip (T u) v = ip u (T v).

  Lemma polarisation_selfadjoint `{lem : ExcludedMiddle} `{ua : Univalence} (T : V -> V)
      `{!IsModuleHom (R := R) T} (sT : IsSelfAdjoint T) (u w : V)
    : ip (T (u + w)) (u + w) - ip (T (u - w)) (u - w) = 4 * ip (T u) w.
  Proof.
    rewrite (modulehom_plus (R := R) T), (modulehom_minus (R := R) T).
    inner_expand ip. rewrite (sT w u), (inner_sym ip w (T u)). cring_paths.
  Qed.

  (** * 2. The quadratic form and the operator norm *)

  Lemma quadratic_le_op_norm `{lem : ExcludedMiddle} `{ua : Univalence} (T : V -> V)
      `{!IsBoundedLinear (K := R) (inner_norm ip) (inner_norm ip) T} (v : V)
    : Rabs (ip (T v) v)
      ≤ op_norm (inner_norm ip) (inner_norm ip) T * (inner_norm ip v * inner_norm ip v).
  Proof.
    pose proof (inner_abs_le_norm ip (T v) v) as a.
    pose proof (Rmult_le_compat_r _ _ _ (inner_norm_nonneg ip v)
                  (op_norm_le Rabs (inner_norm ip) (inner_norm ip) T v)) as b.
    refine (Rle_trans _ _ _ a (Rle_rewrite_r _ b)). cring_paths.
  Qed.

  (** Polarisation at [w = s T u], with the parallelogram law. *)
  Lemma selfadjoint_square_bound `{lem : ExcludedMiddle} `{ua : Univalence} (T : V -> V)
      `{!IsModuleHom (R := R) T} (sT : IsSelfAdjoint T) (c : R)
      (h : forall v, Rabs (ip (T v) v) ≤ c * ip v v) (u : V) (s : R)
    : 4 * s * ip (T u) (T u) ≤ 2 * c * ip u u + 2 * c * (s * s) * ip (T u) (T u).
  Proof.
    pose (w := scalar s (T u)).
    pose proof (polarisation_selfadjoint T sT u w) as p.
    pose proof (h (u + w)) as h1. pose proof (h (u - w)) as h2.
    pose proof (Rle_abs (ip (T (u + w)) (u + w))) as a1.
    pose proof (Rle_abs (- ip (T (u - w)) (u - w))) as a2. rewrite Rabs_Ropp in a2.
    assert (e : c * ip (u + w) (u + w) + c * ip (u - w) (u - w)
                = 2 * c * ip u u + 2 * c * (s * s) * ip (T u) (T u)).
    { refine (_ @ ap (mult c) (parallelogram ip u w) @ _); [cring_paths |].
      unfold w. rewrite (inner_scalar_l ip), (inner_scalar_r ip). cring_paths. }
    assert (e' : ip (T u) w = s * ip (T u) (T u)) by exact (inner_scalar_r ip _ _ _).
    rewrite e' in p. linarith.
  Qed.

  (** [s = 1 / c] in the bound above, or [s = 1] when [c = 0]. *)
  Lemma selfadjoint_square_le `{lem : ExcludedMiddle} `{ua : Univalence} (T : V -> V)
      `{!IsModuleHom (R := R) T} (sT : IsSelfAdjoint T) (c : R) (hc : 0 ≤ c)
      (h : forall v, Rabs (ip (T v) v) ≤ c * ip v v) (u : V)
    : ip (T u) (T u) ≤ c * c * ip u u.
  Proof.
    pose proof (inner_self_nonneg ip (T u)) as hX0. pose proof (inner_self_nonneg ip u) as hU0.
    destruct (ordered_field_trichotomy 0 c) as [[l | e] | g].
    - pose proof (Rmult_le_compat_l _ _ _ hc (selfadjoint_square_bound T sT c h u (/ c))) as b.
      assert (e1 : c * (4 * / c * ip (T u) (T u)) = 4 * ip (T u) (T u)).
      { cfield_paths. positivity. }
      assert (e2 : c * (2 * c * ip u u + 2 * c * (/ c * / c) * ip (T u) (T u))
                   = 2 * (c * c * ip u u) + 2 * ip (T u) (T u)).
      { cfield_paths. positivity. }
      rewrite e1, e2 in b. linarith.
    - pose proof (selfadjoint_square_bound T sT c h u 1) as b. rewrite <- e in b. rewrite <- e.
      assert (z : 4 * 1 * ip (T u) (T u) = 4 * ip (T u) (T u)) by cring_paths.
      assert (z' : 2 * 0 * ip u u + 2 * 0 * (1 * 1) * ip (T u) (T u) = 0) by cring_paths.
      assert (z'' : 0 * 0 * ip u u = 0) by cring_paths.
      rewrite z, z' in b. rewrite z''. linarith.
    - elim (Rlt_not_le _ _ g hc).
  Qed.

  (** van Neerven's Problem 9.7, the inequality [‖T‖ ≤ sup], for a
      self-adjoint [T]. *)
  Theorem op_norm_le_quadratic `{lem : ExcludedMiddle} `{ua : Univalence} (T : V -> V)
      `{!IsBoundedLinear (K := R) (inner_norm ip) (inner_norm ip) T} (sT : IsSelfAdjoint T)
      (c : R) (hc : 0 ≤ c) (h : forall v, Rabs (ip (T v) v) ≤ c * (inner_norm ip v * inner_norm ip v))
    : op_norm (inner_norm ip) (inner_norm ip) T ≤ c.
  Proof.
    apply (op_norm_least (inner_norm ip) (inner_norm ip) T c hc). intro u.
    assert (h' : forall v, Rabs (ip (T v) v) ≤ c * ip v v).
    { intro v. rewrite <- (inner_norm_square ip v). exact (h v). }
    assert (hX : ip (T u) (T u) ≤ c * c * ip u u).
    { exact (selfadjoint_square_le T sT c hc h' u). }
    apply le_of_square_le; [exact (Rmult_le_pos _ _ hc (inner_norm_nonneg ip u)) |].
    rewrite (inner_norm_square ip (T u)).
    refine (Rle_rewrite_r _ hX). rewrite <- (inner_norm_square ip u). cring_paths.
  Qed.

  (** * 3. Examples *)

  (** The identity is self-adjoint. *)
  Example isselfadjoint_idmap : IsSelfAdjoint idmap := fun u v => idpath.

End SelfAdjoint.
