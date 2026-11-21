(** The Fredholm alternative for a compact self-adjoint [T] on a real
    Hilbert space and real [α ≠ 0]: [w] is in the range of [T − α]
    exactly when [w] is orthogonal to every eigenvector of [T] for [α]
    ([fredholm_selfadjoint]), that is [Range(T − α) = Null(T − α)^⊥].
    With [FredholmSurjective.fredholm_surjective] and
    [FredholmInjective.fredholm_injective] this completes row (c).

    Written here, following Axler, *Measure, Integration & Real
    Analysis* (2020), the remark after 10.77, p. 317: [Tg − αg = f] has
    a solution exactly when [⟨f, h⟩ = 0] for every [h] with
    [T* h = ᾱ h]; here [T* = T] and the scalars are real, so [ᾱ = α].
    Axler derives it from 10.77 and 10.13(d): a map [S] of closed range
    has as range the orthogonal complement of [null S*]. Here one inclusion is self-adjointness. For
    the other, the range is closed
    ([FredholmClosedRange.compact_closed_range]); the component [q] of
    [w] orthogonal to it has [⟨(T − α) q, x⟩ = ⟨q, (T − α) x⟩ = 0] for
    all [x], so [q] is an eigenvector, orthogonal to [w] and to the
    projection of [w], hence [0]. [T] is bounded as an argument.

    Contents:
    1. [T − α] is self-adjoint
    2. The theorem

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Monoid.
From Quince.Hierarchy Require Import Group.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import Projective.
From Quince.Reals Require Import Axioms.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import KernelImage.
From Quince.Algebra Require Import Submodule.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import InnerNorm.
From Quince.Topology Require Import Hilbert.
From Quince.Topology Require Import OrthoProjection.
From Quince.Functional Require Import BoundedLinear.
From Quince.Functional Require Import CompactOperator.
From Quince.Functional Require Import SelfAdjoint.
From Quince.Functional Require Import FredholmClosedRange.

Local Open Scope hierarchy_scope.

Section SelfAdjointFredholm.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsHilbert V ip}.

  Context (T : V -> V) `{!IsBoundedLinear (K := R) (inner_norm ip) (inner_norm ip) T} (a : R)
    (sT : IsSelfAdjoint ip T).

  Local Notation A := (fun v => T v - scalar a v).

  (** * 1. [T − α] is self-adjoint *)

  Lemma selfadjoint_shift (u v : V) : ip (A u) v = ip u (A v).
  Proof.
    rewrite (inner_plus_l ip), (inner_neg_l ip), (inner_scalar_l ip), (inner_plus_r ip),
      (inner_neg_r ip), (inner_scalar_r ip), (sT u v).
    reflexivity.
  Qed.

  (** * 2. The theorem *)

  (** Axler's remark after 10.77 for self-adjoint [T]:
      [range(T − α) = (null(T − α))^⊥]. *)
  Theorem fredholm_selfadjoint (ha : a <> 0)
      (cT : IsCompactOperator (inner_norm ip) (inner_norm ip) T) (w : V)
    : image A w <-> (forall v, T v = scalar a v -> ip w v = 0).
  Proof.
    pose proof (isboundedlinear_shift ip T a).
    split.
    - intros r v hv. strip_truncations. destruct r as [x p]. destruct p.
      rewrite selfadjoint_shift, hv, (group_inv_r (op := plus)). exact (inner_zero_r ip x).
    - intro hw.
      pose (Rg := fun u => Build_HProp (image A u)).
      pose proof (compact_closed_range ip T a ha cT) as kR.
      pose proof (issubmodule_image (R := R) A : IsSubmodule (R := R) Rg).
      pose (p := ortho_proj ip Rg kR w).
      pose proof (ortho_proj_mem ip Rg kR w) as hp.
      pose proof (ortho_proj_perp ip Rg kR w) as hq.
      (* [q = w − p] is an eigenvector *)
      assert (eq : T (w - p) = scalar a (w - p)).
      { apply (group_eq_of_op_inv (op := plus) (unit := zero)). apply (inner_self_zero ip).
        rewrite selfadjoint_shift. exact (hq _ (tr (_; idpath))). }
      assert (qq : ip (w - p) (w - p) = 0).
      { rewrite (inner_plus_l ip), (inner_neg_l ip), (hw _ eq),
          (inner_sym ip p), (hq p hp).
        cring_paths. }
      refine (transport Rg _ hp).
      exact (group_eq_of_op_inv (op := plus) (unit := zero) _ _ (inner_self_zero ip _ qq))^.
  Qed.

End SelfAdjointFredholm.
