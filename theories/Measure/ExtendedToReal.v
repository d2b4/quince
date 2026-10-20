(** Reading [[0, ∞]]-valued objects as reals. The product of the
    readings of two reals, the first non-negative, is the reading of
    their product. The value of a representation (SimpleIntegral) is the
    reading of a real-valued sum [Σ cᵢ 1_Aᵢ], measurable when the
    representation is. A measure whose values are finite, read through
    [to_real], is a finite measure: the partial sums of its values on a
    disjoint sequence are increasing reals whose readings have the value
    on the union as supremum, so they converge to it (ExtendedIncreasing).

    Original; Folland, *Real Analysis*, sections 1.3 and 2.1, for the
    statements.

    Contents:
    1. Products and values of representations
    2. Finite measures from measures with finite values

    Layer: Measure.
    Dependencies: ExtendedIncreasing, IndicatorReal, IntegralScaling,
    SimpleIntegral, MeasurableReal, Measure, FiniteMeasure, Borel,
    SigmaAlgebra, MeasurableMap, ExtendedReal, ExtendedSup,
    ExtendedSeries; Analysis Sequences; Numbers Linarith; Reals Axioms,
    Order, Inequalities; Hierarchy Operations, Notations, Orders,
    OrderedRing, RangeSum, Subsets; HoTT Basics, Types, ExcludedMiddle,
    Spaces.List.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Spaces.List.Core.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing RangeSum Subsets.
From Quince.Reals Require Import Axioms Order Inequalities.
From Quince.Analysis Require Import Sequences.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel FiniteMeasure ExtendedReal
  ExtendedSup ExtendedSeries Measure MeasurableReal SimpleIntegral IntegralScaling
  ExtendedIncreasing IndicatorReal.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

#[local] Existing Instance measurable_R.

(** * 1. Products and values of representations *)

Lemma of_real_mult_nonneg (c y : R) (hc : 0 ≤ c) : of_real c * of_real y = of_real (c * y).
Proof. rewrite (of_real_fin c hc). exact (of_real_scale (c; hc) y)^. Qed.

Fixpoint srep_rvalue `{ExcludedMiddle} {X : Type} (l : srep X) (x : X) : R
  := match l with
     | nil => 0
     | (c, A) :: l => c.1 * rind A x + srep_rvalue l x
     end.

Example srep_rvalue_nil `{ExcludedMiddle} {X : Type} (x : X)
  : srep_rvalue (nil : srep X) x = 0 := idpath.

Section RealValue.

  Context `{Univalence} `{ExcludedMiddle} {X : Type}.

  Lemma srep_rvalue_nonneg (l : srep X) (x : X) : 0 ≤ srep_rvalue l x.
  Proof.
    induction l as [| [c A] l IH]; [exact (Rle_refl 0) |].
    exact (Rplus_le_0_compat _ _ (Rmult_le_pos _ _ c.2 (rind_nonneg A x)) IH).
  Qed.

  Lemma srep_value_real (l : srep X) (x : X) : srep_value l x = of_real (srep_rvalue l x).
  Proof.
    induction l as [| [c A] l IH]; [exact (of_real_fin 0 (Rle_refl 0))^ |].
    cbn [srep_value srep_rvalue]. rewrite IH, <- (of_real_rind A x), <- (of_real_scale c).
    exact (of_real_plus _ _ (Rmult_le_pos _ _ c.2 (rind_nonneg A x)) (srep_rvalue_nonneg l x))^.
  Qed.

  Lemma measurable_srep_rvalue `{Measurable X} `{!IsSigmaAlgebra X} (l : srep X)
    (ml : srep_measurable l)
    : IsMeasurableMap (srep_rvalue l).
  Proof.
    induction l as [| [c A] l IH]; [exact (measurable_real_const 0) |].
    pose proof (measurable_rind A (fst ml)). pose proof (IH (snd ml)).
    exact (measurable_real_plus (fun x => c.1 * rind A x) (srep_rvalue l)).
  Qed.

End RealValue.

(** * 2. Finite measures from measures with finite values *)

Lemma isfinitemeasure_to_real_measurable `{Funext} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}
  (nu : (X -> HProp) -> ennreal) `{!IsMeasure nu} (hfin : forall U, is_measurable U -> nu U <> infty)
  : IsFiniteMeasure (fun U => to_real (nu U)).
Proof.
  snapply Build_IsFiniteMeasure.
  - intros U _. exact (to_real_nonneg _).
  - exact (ap to_real emeasure_bot @ to_real_zero).
  - intros U mU dU.
    pose (a := fun n => to_real (nu (U n))).
    assert (ha : forall n, 0 ≤ a n) by (intros n; exact (to_real_nonneg _)).
    assert (s : is_sup (fun N => of_real (sum_range a N)) (of_real (to_real (nu (sup U))))).
    { rewrite (of_real_to_real _ (hfin _ (measurable_sup U mU))).
      refine (transport (fun v => is_sup v _) _ (emeasure_sigma_additive U mU dU)).
      apply path_forall. intros N. refine (_ @ sum_range_of_real a ha N).
      apply fold_range_ext. intros n _. exact (of_real_to_real _ (hfin _ (mU n)))^. }
    assert (inc : forall N, sum_range a N ≤ sum_range a (S N)).
    { intros N. change (sum_range a N ≤ sum_range a N + a N). pose proof (ha N). linarith. }
    refine (Un_cv_shift_S (sum_range a) _ _).
    exact (cv_of_is_sup_of_real _ (fun N => sum_range_nonneg a N (fun i _ => ha i)) inc
             _ (to_real_nonneg _) s).
Qed.

Lemma isfinitemeasure_to_real `{Funext} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}
  (nu : (X -> HProp) -> ennreal) `{!IsMeasure nu} (hfin : forall U, nu U <> infty)
  : IsFiniteMeasure (fun U => to_real (nu U)).
Proof. exact (isfinitemeasure_to_real_measurable nu (fun U _ => hfin U)). Qed.
