(** McDiarmid's bounded-differences inequality, with Azuma's constant.
    Let [f] be an independent sequence of variables in a measurable
    space [Z] (real random variables are the case [Z := R]), [z0] a
    point of [Z], and [g : (nat -> Z) -> R] a measurable function that reads only the
    coordinates below [n] and changes by at most [c i > 0] when
    coordinate [i] alone changes. Then
    [P (g (f ·) - E g (f ·) ≥ t) ≤ e^{-t² / (2 Σ_{i<n} c_i²)}]. The Doob
    martingale of [g] ([DoobProcess], [DoobMartingale]) starts at
    [E g (f ·)], ends at [g (f ·)], and has increments at most [c k],
    so Azuma's inequality ([Azuma.azuma]) applies to it. The theorem's
    constant [e^{-2t² / Σ c_i²}] needs the increments' predictable bounds
    (Concentration (b2b)); this is four times weaker in the exponent.

    Original, following van Handel, Probability in High Dimension (APC
    550 notes, Princeton, version of 2016-12-21), section 3.2,
    Theorem 3.11 (p. 52), whose proof applies the Azuma-Hoeffding
    inequality to the Doob martingale of [f (X_1, ..., X_n)]. Of that
    theorem this file proves only the tail, with Azuma's constant;
    the sub-Gaussian bound with proxy [Σ c_i² / 4] and the sharp tail
    are in Probability/McDiarmidSharp. It assumes [c i > 0] for every
    [i] and [Σ_{i<n} c_i² > 0], which the theorem does not.

    Contents:
    1. McDiarmid's inequality with Azuma's constant

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations RangeSum Projective.
From Quince.Reals Require Import Axioms Derived Abs.
From Quince.Analysis Require Import Exp.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel SigmaGenerated SequenceSigma.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation MarkovIntegral
  Independence IndependentSelection Filtration Martingale Azuma DoobProcess
  DoobMartingale.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance measurable_seq.

(** * 1. McDiarmid's inequality with Azuma's constant *)

Section McDiarmid.

  (** The deviation of [g] at the sample from its mean. *)
  Definition deviation `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} (P : (X -> HProp) -> R) {Z : Type} (f : nat -> X -> Z)
      (g : (nat -> Z) -> R) (x : X) : R := g (sample f x) - expectation P (fun w => g (sample f w)).

  Example deviation_sample `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} (P : (X -> HProp) -> R) {Z : Type} (f : nat -> X -> Z)
      (g : (nat -> Z) -> R) (x : X)
    : deviation P f g x = g (fun k => f k x) - expectation P (fun w => g (fun k => f k w)) := idpath.

  Lemma doob_deviation `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} {Z : Type} (f : nat -> X -> Z) (n : nat)
      (g : (nat -> Z) -> R) (gn : forall y y', (forall j, (j < n)%nat -> y j = y' j) -> g y = g y')
      (x : X) : doob P f g n x - doob P f g 0 x = (deviation P f g) x.
  Proof. unfold deviation. rewrite (doob_end P f n g gn x), (doob_zero P f g x). reflexivity. Qed.

  Theorem mcdiarmid_azuma `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : !HasTrChoice 0 nat} {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X}
      (P : (X -> HProp) -> R) `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} {Z : Type}
      {H1 : Measurable Z} `{H2 : !IsSigmaAlgebra Z} (f : nat -> X -> Z)
      (hm : forall k, IsMeasurableMap (f k)) (hi : IndependentSeq P f) (z0 : Z) (n : nat)
      (c : nat -> R) (g : (nat -> Z) -> R) (mg : IsMeasurableMap g)
      (gn : forall y y', (forall j, (j < n)%nat -> y j = y' j) -> g y = g y')
      (gc : forall i y y', (forall j, j <> i -> y j = y' j) -> Rabs (g y - g y') ≤ c i)
      (hc : forall k, 0 < c k) (hw : 0 < sum_range (fun k => c k * c k) n)
    (t : R) (ht : 0 ≤ t)
    : P (ge_event (deviation P f g) t) ≤ exp (- (t * t) / (2 * sum_range (fun k => c k * c k) n)).
  Proof.
    pose proof (azuma P (fun k => measurable_generated (select_event f (fun _ => true) k))
                  (doob P f g) (IsFiltration0 := isfiltration_doob f hm)
                  (IsMartingale0 := ismartingale_doob P f hm hi z0 n c g mg gn gc)
                  c hc (doob_increment P f hm z0 n c g gn mg gc) n hw t ht) as q.
    refine (transport (fun h => P (ge_event h t) ≤ _) _ q).
    exact (path_forall _ _ (doob_deviation P f n g gn)).
  Qed.

End McDiarmid.
