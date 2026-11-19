(** Translations of Lebesgue measure on [R] and of the integral.
    Lebesgue measure is the Lebesgue outer measure on the Borel subsets,
    so Measure/LebesgueTranslate's [|t + A| = |A|] and [|cA| = |c| |A|]
    hold for it ([lebesgue_translate], [lebesgue_dilate]). A translate
    of a Borel subset is Borel at its own universe, each σ-algebra
    containing the open sets pulled back along [x ↦ x - t]
    ([measurable_R_translate]), so [f] and [f(· - t)] are measurable
    at the same universes. The image of
    Lebesgue measure under [x ↦ x - t] gives a subset [V] the measure of
    [t + V], so it is Lebesgue measure itself ([epushforward_translate]),
    and by Measure/ChangeOfVariables [∫ g(x - t) dx = ∫ g], for [g]
    into [[0, ∞]] ([lintegral_translate]) and real [g]
    ([integral_translate]); [x ↦ g(x - t)] is integrable when [g] is
    ([integrable_translate]).

    Original, following Axler, *Measure, Integration & Real Analysis*
    (Springer GTM 282, 2020; author's PDF dated 12 June 2026), 2.7
    (p. 16), Exercise 2A.2 (p. 23), and Exercise 2B.7 (p. 38), read in
    the extracted text, and Exercise 3A.15(a) (p. 86), read on the
    rendered page, whose [f] takes values in [[-∞, ∞]] and has an
    integral, possibly infinite; here [g] is real and measurable.

    Contents:
    1. Lebesgue measure and the integral
    2. Examples

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Subsets Projective.
From Quince.Reals Require Import Axioms Abs.
From Quince.Analysis Require Import Continuity.
From Quince.Topology Require Import Space.
From Quince.Measure Require Import ExtendedReal SigmaAlgebra MeasurableMap Borel MeasurableReal
  MeasurableExtended Measure Integral Integrable ChangeOfVariables LebesgueBorel LebesgueTranslate.

Local Open Scope hierarchy_scope.

(** * 1. Lebesgue measure and the integral *)

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_ennreal.

Section TranslateIntegral.

  Context `{HasTrChoice 0 nat}.

  Corollary lebesgue_translate `{lem : ExcludedMiddle} `{ua : Univalence} (t : R) (A : R -> HProp)
    : lebesgue (translate t A) = lebesgue A.
  Proof. exact (lebesgue_outer_translate t A). Qed.

  Corollary lebesgue_dilate `{lem : ExcludedMiddle} `{ua : Univalence} (c : R) (A : R -> HProp)
    : lebesgue (dilate c A) = fin (Rabs c) (Rabs_pos c) * lebesgue A.
  Proof. exact (lebesgue_outer_dilate c A). Qed.

  (** Axler's Exercise 2B.7: a translate of a Borel subset is Borel, at
      its own universe. Each σ-algebra [M] containing the open sets
      pulls back along [x ↦ x - t] to one at [M]'s universe, as the
      open sets do; [borel_continuous_R] would put the source a universe
      above the target, and then [f] and [f(· - t)] could not meet. *)
  Lemma measurable_R_translate `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : R) (B : R -> HProp) (b : is_measurable B)
    : is_measurable (translate t B).
  Proof.
    intros M sM hM.
    pose proof (iscontinuous_of_pt (fun x : R => x - t)
                  (fun x => continuity_pt_minus _ _ x (continuity_pt_id x) (continuity_pt_const t x))).
    exact (b (@measurable_image R R (fun x => x - t) M)
             (@issigmaalgebra_image R R (fun x => x - t) M sM)
             (fun V oV => hM _ (continuous_preimage V oV))).
  Qed.

  Global Instance measurable_translate `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : R) : IsMeasurableMap (fun x : R => x - t)
    := fun V mV => measurable_R_translate t V mV.

  (** The image of Lebesgue measure under a translation is itself. *)
  Lemma epushforward_translate `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : R) : epushforward (fun x => x - t) lebesgue = lebesgue.
  Proof. apply path_forall. intro V. exact (lebesgue_outer_translate t V). Qed.

  Theorem lintegral_translate `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : R) (g : R -> ennreal) `{!IsMeasurableMap g}
    : lintegral lebesgue (fun x => g (x - t)) = lintegral lebesgue g.
  Proof.
    refine ((lintegral_pushforward (fun x => x - t) lebesgue g)^ @ _).
    exact (ap (fun mu => lintegral mu g) (epushforward_translate t)).
  Qed.

  Theorem integral_translate `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : R) (g : R -> R) `{!IsMeasurableMap g}
    : integral lebesgue (fun x => g (x - t)) = integral lebesgue g.
  Proof.
    refine ((integral_pushforward (fun x => x - t) lebesgue g)^ @ _).
    exact (ap (fun mu => integral mu g) (epushforward_translate t)).
  Qed.

  Lemma integrable_translate `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : R) (g : R -> R) `{!IsIntegrable lebesgue g}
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
