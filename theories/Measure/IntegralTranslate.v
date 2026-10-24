(** Translations of Lebesgue measure on [R] and of the integral.
    Lebesgue measure is the Lebesgue outer measure on the Borel subsets,
    so Measure/LebesgueTranslate's [|t + A| = |A|] and [|cA| = |c| |A|]
    hold for it ([lebesgue_translate], [lebesgue_dilate]). A translate
    of a Borel subset is Borel, a preimage under the continuous
    [x ↦ x - t] ([measurable_R_translate]). The image of
    Lebesgue measure under [x ↦ x - t] gives a subset [V] the measure of
    [t + V], so it is Lebesgue measure itself ([epushforward_translate]),
    and by Measure/ChangeOfVariables [∫ g(x - t) dx = ∫ g]
    ([integral_translate]); [x ↦ g(x - t)] is integrable when [g] is
    ([integrable_translate]).

    Original, following Axler, *Measure, Integration & Real Analysis*
    (Springer GTM 282, 2020; author's PDF dated 12 June 2026), 2.7
    (p. 16), Exercise 2A.2 (p. 23), and Exercises 2B.7 (p. 38) and
    3A.15(a) (p. 86), these two read in the extracted text.

    Contents:
    1. Lebesgue measure and the integral
    2. Examples

    Layer: Measure.
    Dependencies: LebesgueTranslate, ExtendedReal, SigmaAlgebra,
    MeasurableMap, Borel, MeasurableReal, Measure, Integrable,
    ChangeOfVariables, LebesgueBorel; Analysis Continuity; Reals Axioms,
    Abs; Hierarchy Operations, Notations, Subsets, Projective; HoTT
    Basics, Types, Truncations, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Subsets Projective.
From Quince.Reals Require Import Axioms Abs.
From Quince.Analysis Require Import Continuity.
From Quince.Measure Require Import ExtendedReal SigmaAlgebra MeasurableMap Borel MeasurableReal
  Measure Integrable ChangeOfVariables LebesgueBorel LebesgueTranslate.

Local Open Scope hierarchy_scope.

(** * 1. Lebesgue measure and the integral *)

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section TranslateIntegral.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  Corollary lebesgue_translate (t : R) (A : R -> HProp)
    : lebesgue (translate t A) = lebesgue A.
  Proof. exact (lebesgue_outer_translate t A). Qed.

  Corollary lebesgue_dilate (c : R) (A : R -> HProp)
    : lebesgue (dilate c A) = fin (Rabs c) (Rabs_pos c) * lebesgue A.
  Proof. exact (lebesgue_outer_dilate c A). Qed.

  Global Instance measurable_translate (t : R) : IsMeasurableMap (fun x : R => x - t)
    := borel_continuous_R _ (IsContinuous0 := iscontinuous_of_pt _
         (fun x => continuity_pt_minus _ _ x (continuity_pt_id x) (continuity_pt_const t x))).

  (** Axler's Exercise 2B.7: a translate of a Borel subset is Borel. *)
  Lemma measurable_R_translate (t : R) (B : R -> HProp) (b : is_measurable B)
    : is_measurable (translate t B).
  Proof. exact (measurable_preimage (f := fun x : R => x - t) B b). Qed.

  (** The image of Lebesgue measure under a translation is itself. *)
  Lemma epushforward_translate (t : R) : epushforward (fun x => x - t) lebesgue = lebesgue.
  Proof. apply path_forall. intro V. exact (lebesgue_outer_translate t V). Qed.

  Theorem integral_translate (t : R) (g : R -> R) `{!IsMeasurableMap g}
    : integral lebesgue (fun x => g (x - t)) = integral lebesgue g.
  Proof.
    refine ((integral_pushforward (fun x => x - t) lebesgue g)^ @ _).
    exact (ap (fun mu => integral mu g) (epushforward_translate t)).
  Qed.

  Lemma integrable_translate (t : R) (g : R -> R) `{!IsIntegrable lebesgue g}
    : IsIntegrable lebesgue (fun x => g (x - t)).
  Proof.
    pose proof (transport (fun mu => IsIntegrable mu g) (epushforward_translate t)^ IsIntegrable0)
      as i.
    cbv beta in i. exact (integrable_of_pushforward (fun x => x - t) lebesgue g).
  Qed.

End TranslateIntegral.

(** * 2. Examples *)

Example epushforward_translate_at (t : R) (mu : (R -> HProp) -> ennreal)
  (V : R -> HProp)
  : epushforward (fun x : R => x - t) mu V = mu (translate t V)
  := idpath.
