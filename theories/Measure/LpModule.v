(** [Lᵖ] is a real vector space. For a measure [mu] and [1 ≤ p], the
    zero, sum, negation and scaling of LpSpace make the quotient [Lp] a
    left module over [R], section 9's [IsLeftModule]. Each law holds
    for the representatives at every point, so for their classes.

    Re-proved from FormalML ProbTheory/RandomVariableLpR
    ([LpRRVq_AbelianGroup], [LpRRVq_ModuleSpace]; the module names no
    author; IBM's FormalML project).
    Changes: section 9's [IsLeftModule] in place of Coquelicot's
    [ModuleSpace]; the operations named for the given [1 ≤ p] rather
    than found by instance search, since that proof is not a class;
    for [1 ≤ p] only, where upstream's [LpRRVq_ModuleSpace] takes every
    [p ≥ 0].

    Contents:
    1. The operations
    2. The module laws

    Layer: Measure.

    Provenance: FormalML; module ProbTheory/RandomVariableLpR
    (`LpRRVq_AbelianGroup`, `LpRRVq_ModuleSpace`, lines 860-950 read); commit
    8ee433dc802fca35f6bceb6dacb69d3c1315e886; 4680 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types ExcludedMiddle Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Monoid Orders CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Algebra Require Import Module.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  AlmostEverywhere LpIntegrable LpSpace.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section LpModule.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal) (p : R) (hp : 1 ≤ p).

  (** * 1. The operations *)

  Definition plus_lp `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    : Plus (Lp mu p) := lp_plus mu p hp.
  Definition zero_lp `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    : Zero (Lp mu p) := lp_zero mu p.
  Definition neg_lp `{lem : ExcludedMiddle} `{ua : Univalence} : Neg (Lp mu p) := lp_neg mu p.
  Definition scalar_lp `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    : Scalar R (Lp mu p) := lp_scal mu p.

  #[local] Existing Instances plus_lp zero_lp neg_lp scalar_lp.

  Example plus_lp_class `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    (f g : LpFun mu p)
    : lp_class mu p f + lp_class mu p g = lp_class mu p (lpf_plus mu p hp f g)
    := idpath.

  Example scalar_lp_class `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    (c : R) (f : LpFun mu p)
    : scalar c (lp_class mu p f) = lp_class mu p (lpf_scal mu p c f)
    := idpath.

  (** * 2. The module laws *)

  Local Ltac pointwise := apply lp_class_eq, (ae_of_all mu); intros x; cbn; cring_paths.

  Theorem isleftmodule_lp `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    : IsLeftModule R (Lp mu p).
  Proof.
    snrefine (Build_IsLeftModule _ _ _ _ _ _ _ _ _ (Build_IsAbGroup _ _ _ _
      (Build_IsGroup _ _ _ _ (Build_IsMonoid _ _ _ (Build_IsSemiGroup _ _ _ _) _ _) _ _) _) _ _ _ _).
    1: exact _.
    all: intros; repeat match goal with x : Lp mu p |- _ => revert x end.
    - srapply Quotient_ind_hprop; intros f. srapply Quotient_ind_hprop; intros g.
      srapply Quotient_ind_hprop; intros h. pointwise.
    - srapply Quotient_ind_hprop; intros f. pointwise.
    - srapply Quotient_ind_hprop; intros f. pointwise.
    - srapply Quotient_ind_hprop; intros f. pointwise.
    - srapply Quotient_ind_hprop; intros f. pointwise.
    - srapply Quotient_ind_hprop; intros f. srapply Quotient_ind_hprop; intros g. pointwise.
    - srapply Quotient_ind_hprop; intros f. pointwise.
    - srapply Quotient_ind_hprop; intros f. srapply Quotient_ind_hprop; intros g. pointwise.
    - srapply Quotient_ind_hprop; intros f. pointwise.
    - srapply Quotient_ind_hprop; intros f. pointwise.
  Qed.

End LpModule.
