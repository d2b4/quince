(** Conditional expectation in [L²]. For a σ-algebra [G] inside the
    ambient one, the conditional expectation [cond_exp u] of a class
    [u] of [L²] is its orthogonal projection onto the closed subspace
    [l2_sub] of classes with a [G]-measurable representative (L2Sub).
    So it has a [G]-measurable representative, and [u - cond_exp u] is
    orthogonal to every such class: [∫ u w = ∫ (cond_exp u) w] for
    [G]-measurable [w] in [L²], the defining property; it is the one
    class with both properties. It is linear, fixes the [G]-measurable
    classes, is idempotent, and does not increase the [L²] norm.

    Re-proved from FormalML ProbTheory/ConditionalExpectation
    ([conditional_expectation_L2q], [conditional_expectation_L2]; the
    module names no author; IBM's FormalML project).
    Changes: over any [[0, ∞]]-valued measure; the projection of
    section 12's OrthoProjection, under its hypotheses [ExcludedMiddle]
    and countable choice for sets ([HasTrChoice 0 nat]); the
    characterisation stated on the quotient.

    Contents:
    1. The conditional expectation
    2. Its characterisation
    3. Linearity, idempotence and the norm

    Layer: Measure.
    Dependencies: L2Sub, L2Hilbert, LpSpace, SubSigma, Measure, Borel,
    MeasurableMap, SigmaAlgebra, ExtendedReal; LinearAlgebra
    InnerProduct; Topology InnerNorm, Hilbert, Parallelogram,
    OrthoProjection; Numbers Linarith; Reals Axioms, Derived, Order,
    Inequalities; Algebra Module; Hierarchy Operations, Notations,
  Orders; HoTT Basics, Types, ExcludedMiddle, Hierarchy/Projective.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders Projective.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import InnerNorm Hilbert Parallelogram OrthoProjection.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure LpSpace
  L2Hilbert L2Sub.

Local Open Scope hierarchy_scope.

Section CondExp.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X : Type} `{Measurable X}
    `{!IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu}
    (G : (X -> HProp) -> Type) (sG : @IsSigmaAlgebra X G) (sub : forall U, G U -> is_measurable U).

  #[local] Instance ishilbert_l2' : IsHilbert (Lp mu 2) (l2_qinner mu) := ishilbert_l2 mu.

  (** * 1. The conditional expectation *)

  (** Given by [refine], which resolves the instances of [ortho_proj] before its
      closedness argument: elaborated as one term, [zero_l2] is sought over [G]. *)
  Definition cond_exp (u : Lp mu 2) : Lp mu 2.
  Proof. refine (ortho_proj (l2_qinner mu) (l2_sub mu G) _ u). exact (closed_l2_sub mu G sG sub). Defined. (* data: its value is computed with *)

  Example cond_exp_at (u : Lp mu 2) : cond_exp u = ortho_proj (l2_qinner mu) (l2_sub mu G) (closed_l2_sub mu G sG sub) u := idpath.

  (** * 2. Its characterisation *)

  Theorem cond_exp_mem (u : Lp mu 2) : l2_sub mu G (cond_exp u).
  Proof. exact (ortho_proj_mem (l2_qinner mu) (l2_sub mu G) _ u). Qed.

  Theorem cond_exp_perp (u w : Lp mu 2) (hw : l2_sub mu G w)
    : l2_qinner mu (u - cond_exp u) w = 0.
  Proof. exact (ortho_proj_perp (l2_qinner mu) (l2_sub mu G) _ u w hw). Qed.

  Theorem cond_exp_inner (u w : Lp mu 2) (hw : l2_sub mu G w)
    : l2_qinner mu u w = l2_qinner mu (cond_exp u) w.
  Proof.
    pose proof (cond_exp_perp u w hw) as e.
    rewrite (inner_plus_l (l2_qinner mu)), (inner_neg_l (l2_qinner mu)) in e.
    assert (le_eq : forall a b : R, a = b -> prod (a ≤ b) (b ≤ a))
      by (intros a b []; exact (Rle_refl a, Rle_refl a)).
    destruct (le_eq _ _ e).
    apply Rle_antisym; linarith.
  Qed.

  Theorem cond_exp_unique (u v : Lp mu 2) (hv : l2_sub mu G v)
    (p : forall w, l2_sub mu G w -> l2_qinner mu (u - v) w = 0)
    : cond_exp u = v.
  Proof. exact (ortho_proj_unique (l2_qinner mu) (l2_sub mu G) _ u v hv p). Qed.

  (** * 3. Linearity, idempotence and the norm *)

  Theorem cond_exp_of_mem (u : Lp mu 2) (hu : l2_sub mu G u) : cond_exp u = u.
  Proof. exact (ortho_proj_of_mem (l2_qinner mu) (l2_sub mu G) _ u hu). Qed.

  Theorem cond_exp_idem (u : Lp mu 2) : cond_exp (cond_exp u) = cond_exp u.
  Proof. exact (ortho_proj_idem (l2_qinner mu) (l2_sub mu G) _ u). Qed.

  Theorem cond_exp_plus (u v : Lp mu 2) : cond_exp (u + v) = cond_exp u + cond_exp v.
  Proof. exact (ortho_proj_plus (l2_qinner mu) (l2_sub mu G) _ u v). Qed.

  Theorem cond_exp_scalar (c : R) (u : Lp mu 2) : cond_exp (scalar c u) = scalar c (cond_exp u).
  Proof. exact (ortho_proj_scalar (l2_qinner mu) (l2_sub mu G) _ c u). Qed.

  Theorem cond_exp_norm_le (u : Lp mu 2)
    : inner_norm (l2_qinner mu) (cond_exp u) ≤ inner_norm (l2_qinner mu) u.
  Proof. exact (ortho_proj_norm_le (l2_qinner mu) (l2_sub mu G) _ u). Qed.

End CondExp.
