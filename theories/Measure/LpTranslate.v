(** Translates in [Lᵖ] of Lebesgue measure on [R]. For [f] in [Lᵖ], the
    translate [f_t = f(· - t)] is in [Lᵖ] ([islp_translate]) with the
    same norm ([lp_norm_translate]), by Measure/IntegralTranslate's
    [∫ g(x - t) dx = ∫ g]; so [‖f_s - f_t‖ₚ = ‖f - f_(t - s)‖ₚ]
    ([lp_norm_translate_diff]), and for [1 ≤ p] Minkowski's inequality
    gives [‖f - f_t‖ₚ ≤ 2 ‖f‖ₚ] ([lp_norm_translate_le]).

    Original, following Axler, *Measure, Integration & Real Analysis*
    (Springer GTM 282, 2020; author's PDF dated 12 June 2026), Exercise
    7A.23(a) (p. 201), read in the extracted text of that page.

    Contents:
    1. Translates

    Layer: Measure.
    Dependencies: IntegralTranslate, Minkowski, LpIntegrable, Integrable,
    LebesgueBorel, MeasurableReal, MeasurableMap, Measure, Borel,
    SigmaAlgebra, ExtendedReal; Analysis RealPower; Numbers Linarith;
    Reals Axioms, Derived, Ring, Order, Inequalities, Abs; Hierarchy Operations, Notations,
    Projective; HoTT Basics, Types, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import RealPower.
From Quince.Measure Require Import ExtendedReal SigmaAlgebra MeasurableMap Borel MeasurableReal
  Measure Integrable LebesgueBorel IntegralTranslate LpIntegrable Minkowski.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. Translates *)

Section LpTranslate.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  Lemma islp_translate (p t : R) (f : R -> R) `{!IsLp lebesgue p f}
    : IsLp lebesgue p (fun x => f (x - t)).
  Proof.
    pose proof (@lp_measurable _ _ _ _ lebesgue p f _).
    pose proof (@lp_integrable _ _ _ _ lebesgue p f _).
    split.
    - exact (measurable_compose (fun x => x - t) f).
    - exact (integrable_translate t (fun y => power (Rabs (f y)) p)).
  Qed.

  Lemma lp_integral_translate (p : R) (hp : 0 < p) (t : R) (f : R -> R) `{!IsMeasurableMap f}
    : lp_integral lebesgue p (fun x => f (x - t)) = lp_integral lebesgue p f.
  Proof.
    pose proof (measurable_power p hp f).
    exact (integral_translate t (fun y => power (Rabs (f y)) p)).
  Qed.

  Lemma lp_norm_translate (p : R) (hp : 0 < p) (t : R) (f : R -> R) `{!IsMeasurableMap f}
    : lp_norm lebesgue p (fun x => f (x - t)) = lp_norm lebesgue p f.
  Proof. unfold lp_norm. rewrite (lp_integral_translate p hp t f). reflexivity. Qed.

  (** [‖f_s - f_t‖ₚ = ‖f - f_(t - s)‖ₚ]: the first is the translate by
      [s] of the second. *)
  Lemma lp_norm_translate_diff (p : R) (hp : 0 < p) (s t : R) (f : R -> R) `{!IsMeasurableMap f}
    : lp_norm lebesgue p (fun x => f (x - s) - f (x - t))
      = lp_norm lebesgue p (fun x => f x - f (x - (t - s))).
  Proof.
    pose (k := fun y => f y - f (y - (t - s))).
    assert (e : (fun x => f (x - s) - f (x - t)) = (fun x => k (x - s))).
    { apply path_forall. intro x. unfold k.
      apply (ap (fun y => f (x - s) - f y)). ring_paths. }
    rewrite e. pose proof (measurable_compose (fun y => y - (t - s)) f).
    assert (IsMeasurableMap k) by (unfold k; exact _).
    exact (lp_norm_translate p hp s k).
  Qed.

  (** [‖f - f_t‖ₚ ≤ 2 ‖f‖ₚ] for [1 ≤ p]. *)
  Lemma lp_norm_translate_le (p : R) (hp : 1 ≤ p) (f : R -> R) `{!IsLp lebesgue p f} (t : R)
    : lp_norm lebesgue p (fun x => f x - f (x - t)) ≤ (1 + 1) * lp_norm lebesgue p f.
  Proof.
    assert (hp0 : 0 < p) by (pose proof Rlt_0_1; linarith).
    pose proof (islp_translate p t f).
    pose proof (@lp_measurable _ _ _ _ lebesgue p f _).
    pose proof (minkowski_minus lebesgue p hp f (fun x => f (x - t))) as m.
    rewrite (lp_norm_translate p hp0 t f) in m. linarith.
  Qed.

End LpTranslate.
