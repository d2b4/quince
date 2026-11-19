(** A [G]-measurable factor against a real function whose integral over
    every set of [G] is zero, as the noise of a stochastic gradient is
    given the past: for [D] integrable with [∫ D 1_A = 0] for each [A]
    in [G], and any [G]-measurable [W : X → R], [∫ D W = 0]. Neither [W]
    nor [D W] need be bounded or integrable. The positive and negative
    parts [D⁺] and [D⁻] have the same integral over every set of [G], so
    by [Measure/CondExpPosFactor] the same integral against [W⁺] and
    against [W⁻]; the positive part of [D W] is [D⁺ W⁺ + D⁻ W⁻] and its
    negative part [D⁺ W⁻ + D⁻ W⁺], which then have the same integral.

    Original. The [L²] and bounded case is
    [Probability/MartingaleDifference]'s [orthogonal_of_sets].

    Contents:
    1. Parts of a product
    2. The factor

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import ExtendedArith SigmaAlgebra MeasurableMap Borel
  MeasurableReal ExtendedReal ExtendedSeries Measure MeasurableExtended SimpleIntegral
  IntegralScaling SimpleRep ExtendedToReal Integral IntegralAdditive Integrable
  IndicatorReal IntegrableSets CondExpPos CondExpPosExists CondExpPosFactor.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance measurable_ennreal.

(** * 1. Parts of a product *)

(** The positive part of a product. *)
Lemma of_real_mult_parts `{lem : ExcludedMiddle} `{ua : Univalence} (a b : R)
  : of_real (a * b) = of_real a * of_real b + of_real (- a) * of_real (- b).
Proof.
  destruct (Rle_lt_dec 0 a) as [ha | ha], (Rle_lt_dec 0 b) as [hb | hb].
  - rewrite (of_real_nonpos (- a)) by linarith.
    rewrite ennreal_mult_zero_l, ennreal_plus_zero_r. exact (of_real_mult_nonneg a b ha)^.
  - pose proof (Rmult_le_pos a (- b) ha ltac:(linarith)) as p.
    assert (e : a * - b = - (a * b)) by cring_paths. rewrite e in p.
    rewrite (of_real_nonpos (a * b)), (of_real_nonpos b), (of_real_nonpos (- a)) by linarith.
    rewrite ennreal_mult_zero_r, ennreal_mult_zero_l. exact (ennreal_plus_zero_r 0)^.
  - pose proof (Rmult_le_pos (- a) b ltac:(linarith) hb) as p.
    assert (e : - a * b = - (a * b)) by cring_paths. rewrite e in p.
    rewrite (of_real_nonpos (a * b)), (of_real_nonpos a), (of_real_nonpos (- b)) by linarith.
    rewrite ennreal_mult_zero_r, ennreal_mult_zero_l. exact (ennreal_plus_zero_r 0)^.
  - rewrite (of_real_nonpos a) by linarith.
    rewrite ennreal_mult_zero_l, ennreal_plus_zero_l.
    rewrite (of_real_mult_nonneg (- a) (- b) ltac:(linarith)).
    apply ap. cring_paths.
Qed.

(** The negative part of a product. *)
Lemma of_real_opp_mult_parts `{lem : ExcludedMiddle} `{ua : Univalence} (a b : R)
  : of_real (- (a * b)) = of_real a * of_real (- b) + of_real (- a) * of_real b.
Proof.
  assert (e : - (a * b) = a * - b) by cring_paths. rewrite e, (of_real_mult_parts a (- b)).
  assert (e' : - - b = b) by cring_paths. rewrite e'. reflexivity.
Qed.

Example of_real_square_parts `{lem : ExcludedMiddle} `{ua : Univalence} (a : R)
  : of_real (a * a) = of_real a * of_real a + of_real (- a) * of_real (- a)
  := of_real_mult_parts a a.

(** * 2. The factor *)

Section Factor.

  Local Notation Dp D := (fun x => of_real (D x)).
  Local Notation Dn D := (fun x => of_real (- D x)).

  (** The parts of [D] have the same integral over every set of [G]. *)
  Lemma lintegral_parts_of_sets `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (G : (X -> HProp) -> Type)
      (sub : forall U, G U -> is_measurable U) (D : X -> R) `{!IsIntegrable mu D}
    (hD : forall A, G A -> integral mu (fun x => D x * rind A x) = 0)
    (A : X -> HProp) (gA : G A)
    : lintegral mu (fun x => Dn D x * indicator A x) = lintegral mu (fun x => Dp D x * indicator A x).
  Proof.
    pose proof (sub A gA) as mA.
    pose proof (integrable_mult_rind mu D A mA) as iA.
    assert (en : forall x, Dn D x * indicator A x = of_real (- (D x * rind A x))).
    { intros x. refine (of_real_mult_indicator _ A x @ _). apply ap. cring_paths. }
    rewrite (lintegral_ext mu _ _ en), (lintegral_ext mu _ _ (fun x => of_real_mult_indicator (D x) A x)).
    pose proof (integrable_pos mu _ (IsIntegrable0 := iA)) as fp.
    pose proof (integrable_neg mu _ (IsIntegrable0 := iA)) as fn.
    pose proof (hD A gA) as h. unfold integral in h.
    refine ((of_real_to_real _ fn)^ @ ap of_real _ @ of_real_to_real _ fp).
    revert h. generalize (to_real (lintegral mu (fun x => of_real (D x * rind A x)))) as a.
    generalize (to_real (lintegral mu (fun x => of_real (- (D x * rind A x))))) as b.
    intros b a h. assert (e : a = a - b + b) by cring_paths. rewrite e, h. cring_paths.
  Qed.

  Theorem integral_factor_of_sets `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (G : (X -> HProp) -> Type)
      (sG : @IsSigmaAlgebra X G) (sub : forall U, G U -> is_measurable U)
      (D : X -> R) `{!IsIntegrable mu D}
    (hD : forall A, G A -> integral mu (fun x => D x * rind A x) = 0)
    (W : X -> R) (mW : @IsMeasurableMap X R G _ W)
    : integral mu (fun x => D x * W x) = 0.
  Proof.
    pose proof (measurable_of_sub G sub W mW).
    pose proof (@measurable_of_real X G sG _ _ W mW) as mp.
    pose proof (@measurable_of_real X G sG _ _ _ (@measurable_real_opp _ _ X G sG W mW)) as mn.
    pose proof (lintegral_factor_of_sets mu G sG sub (Dp D) (Dn D) (lintegral_parts_of_sets mu G sub D hD) _ mp)
      as ep.
    pose proof (lintegral_factor_of_sets mu G sG sub (Dp D) (Dn D) (lintegral_parts_of_sets mu G sub D hD) _ mn)
      as en.
    unfold integral.
    rewrite (lintegral_ext mu _ _ (fun x => of_real_mult_parts (D x) (W x))),
      (lintegral_ext mu _ _ (fun x => of_real_opp_mult_parts (D x) (W x))).
    rewrite (lintegral_plus mu (fun x => Dp D x * of_real (W x))),
      (lintegral_plus mu (fun x => Dp D x * of_real (- W x))).
    2-5: exact (measurable_ennreal_mult _ _).
    rewrite <- ep, en, ennreal_plus_comm. cring_paths.
  Qed.

End Factor.
