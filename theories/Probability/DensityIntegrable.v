(** Integrability from an improper integral. A non-negative Borel
    measurable [h] on the line with improper integral [l] has Lebesgue
    integral [l] ([lintegral_improper]): [h] times the indicator of
    [[-n, n)] increases to [h], so by monotone convergence the integral
    of [h] is the limit of the integrals over [[-n, n)], which tend to
    the improper integral (DensityMeasure's [integral_piece_cv]). So [h]
    is Lebesgue integrable ([integrable_improper]), and a non-negative
    [g] with a density expectation [m] is integrable under [dprob]
    ([integrable_dprob]), whose expectation is then [m] by
    DensityMeasure's [expectation_density].

    Original; Folland, *Real Analysis*, section 2.4 (Theorem 2.28), for
    the statement on a bounded interval; the passage to the line is the
    monotone convergence argument of DensityMeasure's [dmeasure_top].

    Contents:
    1. The Lebesgue integral of an improper integral
    2. Integrability under a density
    3. Examples

    Layer: Probability.
    Dependencies: DensityMeasure, LebesgueExpectation, Density;
    Measure WithDensity, LebesgueRiemann, LebesgueIntervals,
    IndicatorReal, ExtendedIncreasing, IntegralLinear, Integrable, Integral,
    IntegralAdditive, MeasurableExtended, MeasurableReal, ExtendedSup, ExtendedSeries,
    ExtendedReal, LebesgueBorel, Borel, MeasurableMap, SigmaAlgebra;
    Analysis Sequences, ImproperLine; Reals Axioms, Derived, Order, Inequalities, Abs;
    Hierarchy Operations, Notations, Projective; HoTT Basics, Types,
    Truncations.Core, ExcludedMiddle, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Projective.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs.
From Quince.Analysis Require Import Sequences ImproperLine.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal ExtendedSup
  ExtendedSeries LebesgueBorel MeasurableReal MeasurableExtended Integral IntegralAdditive
  Integrable IntegralLinear ExtendedIncreasing IndicatorReal LebesgueIntervals LebesgueRiemann
  WithDensity.
From Quince.Probability Require Import Density LebesgueExpectation DensityMeasure.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section DensityIntegrable.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  (** * 1. The Lebesgue integral of an improper integral *)

  Lemma lintegral_improper (h : R -> R) `{!IsMeasurableMap h} (hn : forall x, 0 ≤ h x)
    (l : R) (hl : is_improper h l)
    : lintegral lebesgue (fun x => of_real (h x)) = of_real l.
  Proof.
    pose (u := fun n x => of_real (piece h (- INR n) (INR n) x)).
    pose proof (fun n => measurable_rind (ico (- INR n) (INR n)) (measurable_ico _ _)).
    pose proof (fun n => integrable_piece h (locally_bounded_riemann _ (fst hl)) (- INR n) (INR n)).
    assert (hp : forall n x, 0 ≤ piece h (- INR n) (INR n) x).
    { intros n x. exact (Rmult_le_pos _ _ (rind_nonneg _ x) (hn x)). }
    assert (e : forall x, of_real (h x) = sup_seq (fun n => u n x)).
    { intros x. symmetry. apply sup_seq_of_is_sup.
      exact (is_sup_of_real_cv _ (fun n => hp n x) (fun n => piece_sym_inc _ hn n x) _
               (piece_sym_cv _ x)). }
    rewrite (lintegral_ext lebesgue _ _ e).
    rewrite (lintegral_sup_seq lebesgue u (fun n => _)
               (fun n x => of_real_le _ _ (piece_sym_inc _ hn n x))).
    unfold u.
    rewrite (path_forall _ _ (fun n => lintegral_integral lebesgue _ (hp n))).
    apply sup_seq_of_is_sup.
    refine (is_sup_of_real_cv _ (fun n => integral_nonneg lebesgue _ (hp n)) _ l
              (integral_piece_cv _ l hl)).
    intros n. exact (integral_mono lebesgue _ _ (piece_sym_inc _ hn n)).
  Qed.

  Lemma integrable_improper (h : R -> R) `{!IsMeasurableMap h} (hn : forall x, 0 ≤ h x)
    (l : R) (hl : is_improper h l)
    : IsIntegrable lebesgue h.
  Proof.
    split; [exact _ |].
    rewrite (lintegral_ext lebesgue _ (fun x => of_real (h x))
               (fun x => ap of_real (Rabs_pos_eq _ (hn x)))).
    rewrite (lintegral_improper h hn l hl). exact (of_real_ne_infty l).
  Qed.

  (** * 2. Integrability under a density *)

  Context (dd : Density) `{!IsMeasurableMap (dens dd)}.

  Theorem integrable_dprob (g : R -> R) `{!IsMeasurableMap g} (hn : forall x, 0 ≤ g x)
    (m : R) (hm : is_expectation dd g m)
    : IsIntegrable (pmeasure (dprob dd)) g.
  Proof.
    refine (transport (fun nu => IsIntegrable nu g) (pmeasure_dprob dd)^ _). unfold dmeasure.
    pose proof (integrable_improper (fun x => g x * dens dd x)
                  (fun x => Rmult_le_pos _ _ (hn x) (dens_nonneg dd x)) m hm).
    exact (integrable_with_density lebesgue (dens dd) (dens_nonneg dd) g).
  Qed.

End DensityIntegrable.

(** * 3. Examples *)

(** The density itself is integrable under its own law. *)
Example integrable_dprob_one `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}
  (dd : Density) `{!IsMeasurableMap (dens dd)}
  : IsIntegrable (pmeasure (dprob dd)) (fun _ => 1).
Proof.
  refine (integrable_dprob dd (fun _ => 1) (fun _ => Rlt_le_incl _ _ Rlt_0_1) 1 _).
  refine (transport (fun f => is_improper f 1) _ (dens_total dd)).
  apply path_forall. intros x. exact (Rmult_1_l _)^.
Qed.
