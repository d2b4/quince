(** [L²] is a Hilbert space. For a measure [mu], the inner product
    [∫ f g] of L2Inner respects almost-everywhere equality, so it
    descends to the quotient [Lp mu 2], a module by LpModule. There it
    is an inner product in the sense of section 12: symmetric, additive
    and homogeneous in the first argument, non-negative, and zero on
    the diagonal only at zero, since then the [L²] norm is zero. The
    norm it induces is the [L²] norm, so its distance is LpSpace's
    [lp_dist], complete by LpSpaceComplete under countable choice.

    Re-proved from FormalML ProbTheory/RandomVariableL2
    ([L2RRVq_inner], [L2RRVq_inner_comm], [L2RRVq_inner_pos],
    [L2RRVq_inner_zero_inv], [L2RRVq_inner_scal], [L2RRVq_inner_plus],
    [L2RRVq_PreHilbert_mixin], [L2RRVq_norm_norm],
    [L2RRVq_Hilbert_mixin]; the module names no author; IBM's FormalML
    project).
    Changes: over any [[0, ∞]]-valued measure; section 12's
    [IsInnerProduct] and [IsHilbert] in place of Coquelicot's
    [PreHilbert] and [Hilbert]; completeness for sequences, with
    countable choice for sets ([HasTrChoice 0 nat]) as a hypothesis.

    Contents:
    1. The operations of [L²]
    2. The inner product on the quotient
    3. Its distance is the [L²] distance
    4. [L²] is a Hilbert space

    Layer: Measure.

    Provenance: FormalML; module ProbTheory/RandomVariableL2 (`L2RRVq_inner`
    and its laws, `L2RRVq_PreHilbert_mixin`, `L2RRVq_norm_norm`,
    `L2RRVq_Hilbert_mixin`, lines 700-890 read); commit
    8ee433dc802fca35f6bceb6dacb69d3c1315e886; 890 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types ExcludedMiddle Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Orders Projective.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import RealPower.
From Quince.Algebra Require Import Module.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import CompleteMetric InnerNorm Hilbert.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  AlmostEverywhere LpIntegrable LpSpace L2Inner LpModule LpSpaceComplete.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Lemma one_le_two `{lem : ExcludedMiddle} `{ua : Univalence} : (1 : R) ≤ 2.
Proof. pose proof Rlt_0_1. linarith. Qed.

Section L2Space.

  (** * 1. The operations of [L²] *)

  Global Instance plus_l2 `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      : Plus (Lp mu 2) := plus_lp mu 2 one_le_two.
  Global Instance zero_l2 `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} : Zero (Lp mu 2) := zero_lp mu 2.
  Global Instance neg_l2 `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) : Neg (Lp mu 2) := neg_lp mu 2.
  Global Instance scalar_l2 `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      : Scalar R (Lp mu 2) := scalar_lp mu 2.

  Global Instance isleftmodule_l2 `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      : IsLeftModule R (Lp mu 2) := isleftmodule_lp mu 2 one_le_two.

  (** * 2. The inner product on the quotient *)

  Definition l2_qinner `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} : Lp mu 2 -> Lp mu 2 -> R
    := Quotient_rec2 (lp_rel mu 2) R (fun f g => l2_inner mu f g)
         (fun f f' g e => l2_inner_ae_eq mu f f' g g e (ae_eq_refl mu g))
         (fun f g g' e => l2_inner_ae_eq mu f f g g' (ae_eq_refl mu f) e).

  Example l2_qinner_class `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (f g : LpFun mu 2)
    : l2_qinner mu (lp_class mu 2 f) (lp_class mu 2 g) = l2_inner mu f g := idpath.

  Global Instance isinnerproduct_l2 `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      : IsInnerProduct (Lp mu 2) (l2_qinner mu).
  Proof.
    split.
    - exact _.
    - srapply Quotient_ind2_hprop. intros f g. exact (l2_inner_sym mu f g).
    - srapply Quotient_ind3_hprop. intros f g h. exact (l2_inner_plus_l mu f g h).
    - intros r. srapply Quotient_ind2_hprop. intros f g. exact (l2_inner_scal_l mu r f g).
    - srapply Quotient_ind_hprop. intros f. exact (l2_inner_self_nonneg mu f).
    - srapply Quotient_ind_hprop. intros f z. change (l2_inner mu f f = 0) in z.
      apply (lp_qnorm_eq_zero mu 2 one_le_two). change (lp_norm mu 2 f = 0). unfold lp_norm.
      rewrite <- l2_inner_self, z. exact (power_nonpos_base 0 _ (Rle_refl 0)).
  Qed.

  (** Stated here for the layers that may not import [Topology/InnerProduct]. *)
  Lemma l2_qinner_zero_l `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (v : Lp mu 2) : l2_qinner mu 0 v = 0.
  Proof. exact (inner_zero_l (IsInnerProduct0 := isinnerproduct_l2 mu) _ v). Qed.

  (** * 3. Its distance is the [L²] distance *)

  Theorem l2_inner_dist `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (u v : Lp mu 2) : inner_dist (l2_qinner mu) u v = lp_dist mu 2 one_le_two u v.
  Proof.
    revert u v. srapply Quotient_ind2_hprop. intros f g.
    refine (inner_norm_unique (l2_qinner mu) _ _ (lp_norm_nonneg mu 2 _) _).
    change (lp_norm mu 2 (fun x => f x - g x) * lp_norm mu 2 (fun x => f x - g x)
            = l2_inner mu (fun x => f x - g x) (fun x => f x - g x)).
    rewrite <- (power_two _ (lp_norm_nonneg mu 2 _)), l2_inner_self. unfold lp_norm.
    pose proof Rlt_0_1. exact (power_cancel_inv _ 2 (lp_integral_nonneg mu 2 _) ltac:(linarith)).
  Qed.

  (** * 4. [L²] is a Hilbert space *)


  Theorem ishilbert_l2 `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      `{HasTrChoice 0 nat} : IsHilbert (Lp mu 2) (l2_qinner mu).
  Proof.
    split; [exact _ |].
    assert (e : inner_dist (l2_qinner mu) = lp_dist mu 2 one_le_two).
    { apply path_forall. intros u. apply path_forall. intros v. exact (l2_inner_dist mu u v). }
    rewrite e. exact (lp_complete mu 2 one_le_two).
  Qed.

End L2Space.
