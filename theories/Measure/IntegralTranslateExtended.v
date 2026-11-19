(** Translation invariance of the integral for functions into
    [[0, ∞]] and [[-∞, ∞]]. The image of Lebesgue measure under
    [x ↦ x - t] is Lebesgue measure ([epushforward_translate]), so by
    Measure/ChangeOfVariables [∫ g(x - t) dx = ∫ g] for Borel
    [g : R → [0, ∞]], both sides possibly infinite
    (Measure/IntegralTranslate's [lintegral_translate]). Applied to the positive and negative parts
    of a Borel [f : R → [-∞, ∞]], it says that [f(· - t)] has an
    integral when [f] has one ([has_eintegral_translate]) and that the
    two integrals are equal ([eintegral_translate],
    [integral_translate_extended]).

    Original, following Axler, *Measure, Integration & Real Analysis*
    (Springer GTM 282, 2020; author's PDF dated 12 June 2026),
    Exercise 3A.15(a) (p. 86), read on the rendered page:
    [∫ f_t dλ = ∫ f dλ] for Borel [f : R → [-∞, ∞]] with [∫ f dλ]
    defined, where [f_t(x) = f(x - t)]. Its integral is
    Measure/ExtendedRealLine's [eintegral].

    Contents:
    1. Functions into [[-∞, ∞]]
    2. Examples

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Notations Projective.
From Quince.Reals Require Import Axioms.
From Quince.Measure Require Import MeasurableMap Borel MeasurableExtended Integral
  LebesgueBorel IntegralTranslate ExtendedRealLine.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_ennreal.
#[local] Existing Instance measurable_ereal.

Section TranslateExtended.

  Context `{HasTrChoice 0 nat}.

  (** * 1. Functions into [[-∞, ∞]] *)

  Lemma lintegral_epos_translate `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : R) (f : R -> ereal) `{!IsMeasurableMap f}
    : lintegral lebesgue (fun x => epos (f (x - t))) = lintegral lebesgue (fun x => epos (f x)).
  Proof. exact (lintegral_translate t (fun x => epos (f x))). Qed.

  Lemma lintegral_eneg_translate `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : R) (f : R -> ereal) `{!IsMeasurableMap f}
    : lintegral lebesgue (fun x => eneg (f (x - t))) = lintegral lebesgue (fun x => eneg (f x)).
  Proof. exact (lintegral_translate t (fun x => eneg (f x))). Qed.

  Lemma has_eintegral_translate `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : R) (f : R -> ereal) `{!IsMeasurableMap f}
    (h : has_eintegral lebesgue f)
    : has_eintegral lebesgue (fun x => f (x - t)).
  Proof.
    unfold has_eintegral.
    rewrite (lintegral_epos_translate t f), (lintegral_eneg_translate t f). exact h.
  Qed.

  Theorem eintegral_translate `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : R) (f : R -> ereal) `{!IsMeasurableMap f}
    : eintegral lebesgue (fun x => f (x - t)) = eintegral lebesgue f.
  Proof.
    unfold eintegral.
    rewrite (lintegral_epos_translate t f), (lintegral_eneg_translate t f). reflexivity.
  Qed.

  (** Axler's Exercise 3A.15(a) as stated: when [∫ f] is defined, so is
      [∫ f(· - t)], and they are equal. *)
  Theorem integral_translate_extended `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : R) (f : R -> ereal) `{!IsMeasurableMap f}
    (h : has_eintegral lebesgue f)
    : { _ : has_eintegral lebesgue (fun x => f (x - t))
      & eintegral lebesgue (fun x => f (x - t)) = eintegral lebesgue f }.
  Proof. exact (has_eintegral_translate t f h; eintegral_translate t f). Qed.

End TranslateExtended.

(** * 2. Examples *)

(** At [t = 0]. *)
Example eintegral_translate_zero `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
  (f : R -> ereal) `{!IsMeasurableMap f}
  : eintegral lebesgue (fun x => f (x - 0)) = eintegral lebesgue f
  := eintegral_translate 0 f.
