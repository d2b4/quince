(** Integrals over [R]ⁿ⁺¹ as iterated integrals. [lebesgue_vec n.+1] is
    the image of [lebesgue_vec n × λ] under [vec_snoc], so an integral
    over it is ChangeOfVariables' integral over the product of the map
    composed with [vec_snoc], and Tonelli's theorem, for a non-negative
    measurable map, or Fubini's, for an integrable one, makes that the
    integral over [R]ⁿ of the integral over the last coordinate. Both
    integrate the last coordinate inside, the order that takes no
    choice ([tonelli_l], [fubini_l]). Examples: a box in [R]² and the
    integral of a constant over [R]¹.

    Original; Tao, *An Introduction to Measure Theory* (2011),
    Example 1.7.13, for the statement: Lebesgue measure on [R^(d+d')]
    is the product of those on [R^d] and [R^d'], so Tonelli's and
    Fubini's theorems apply to it.

    Contents:
    1. Non-negative maps
    2. Integrable maps
    3. Examples

    Layer: Measure.
    Dependencies: LebesgueVec, VecSigma, ChangeOfVariables, Tonelli,
    Fubini, ProductMeasure, ProductSigmaFinite, LebesgueBorel,
    Integrable, Integral, Measure, ProductSigma, MeasurableMap, Borel,
    SigmaAlgebra, ExtendedReal, ExtendedSeries, MeasurableExtended;
    Topology CompactInterval, CompactBox; LinearAlgebra PermSum; Reals
    Axioms, Derived, Ring, Inequalities; Hierarchy Fin, Operations, Notations,
    Projective; HoTT Basics, Types, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Fin Operations Notations Projective.
From Quince.Reals Require Import Axioms Derived Ring Inequalities.
From Quince.LinearAlgebra Require Import PermSum.
From Quince.Topology Require Import CompactInterval CompactBox.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ProductSigma ExtendedReal
  ExtendedSeries MeasurableExtended Measure Integral Integrable ProductMeasure
  ProductSigmaFinite Tonelli Fubini ChangeOfVariables LebesgueBorel VecSigma LebesgueVec.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_ennreal.
#[local] Existing Instance measurable_prod.
#[local] Existing Instance issigmaalgebra_prod.

Section IteratedVec.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  Local Instance ismeasure_prod_vec (n : nat)
    : IsMeasure (prod_measure (lebesgue_vec n) lebesgue)
    := ismeasure_prod_measure_sf (lebesgue_vec n) lebesgue exhaustion_lebesgue.

  (** * 1. Non-negative maps *)

  Theorem lintegral_lebesgue_vec_S (n : nat) (f : (Fin n.+1 -> R) -> ennreal)
    `{!IsMeasurableMap f}
    : lintegral (lebesgue_vec n.+1) f
      = lintegral (lebesgue_vec n) (fun y => lintegral lebesgue (fun t => f (vec_snoc (y, t)))).
  Proof.
    refine (lintegral_pushforward (H1 := measurable_prod) vec_snoc
              (prod_measure (lebesgue_vec n) lebesgue) f @ _).
    pose proof (measurable_compose vec_snoc f).
    exact (tonelli_l (lebesgue_vec n) lebesgue exhaustion_lebesgue
             (fun p => f (vec_snoc p)))^.
  Qed.

  (** * 2. Integrable maps *)

  Theorem integral_lebesgue_vec_S (n : nat) (f : (Fin n.+1 -> R) -> R)
    `{!IsIntegrable (lebesgue_vec n.+1) f}
    : integral (lebesgue_vec n.+1) f
      = integral (lebesgue_vec n) (fun y => integral lebesgue (fun t => f (vec_snoc (y, t)))).
  Proof.
    pose proof (@integrable_measurable _ _ _ _ _ _ IsIntegrable0) as mf.
    pose proof (integrable_of_pushforward (H1 := measurable_prod) vec_snoc
                  (prod_measure (lebesgue_vec n) lebesgue) f).
    refine (integral_pushforward (H1 := measurable_prod) vec_snoc
              (prod_measure (lebesgue_vec n) lebesgue) f @ _).
    exact (fubini_l (lebesgue_vec n) lebesgue exhaustion_lebesgue (fun p => f (vec_snoc p)))^.
  Qed.

End IteratedVec.

(** * 3. Examples *)

Example lebesgue_vec_unit_square `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}
  : lebesgue_vec 2 (vec_box (fun _ => 0) (fun _ => 1)) = 1.
Proof.
  rewrite (lebesgue_vec_box 2 _ _ (fun _ => Rlt_le_incl _ _ Rlt_0_1)).
  refine (ap of_real (_ : prod_fin 2 (fun _ => 1 - 0) = (1 : R)) @ _).
  - change ((1 * (1 - 0)) * (1 - 0) = (1 : R)). ring_paths.
  - rewrite (of_real_fin _ (Rlt_le_incl _ _ Rlt_0_1)). apply path_fin. reflexivity.
Qed.
