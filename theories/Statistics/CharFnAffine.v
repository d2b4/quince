(** The characteristic function of an affine image. For a random
    variable [f] and constants [a] and [b], [φ_{a f}(t) = φ_f(a t)]
    ([char_fn_scale]) and [φ_{b + f}(t) = e^{itb} φ_f(t)]
    ([char_fn_shift]), the product taken in Analysis/Complex's [C]: by
    Probability/LebesgueExpectation's [expectation_law] both sides are
    expectations over the space of [f], and the addition formulas split
    [cos (t (b + f))] and [sin (t (b + f))] into bounded terms.

    Original; following Gentle, *Theory of Statistics* (the author's PDF
    ©2000–2025), (1.133), p. 60, [φ_Y(t) = e^{i bᵀ t} φ_X(A t)] for
    [Y = Aᵀ X + b], here in one dimension; the case of [R^d] is map
    row (d1b).

    Contents:
    1. Scaling
    2. Shifting
    3. Examples

    Layer: Statistics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived .
From Quince.Analysis Require Import Complex TrigSeries TrigIdentities TrigBounds.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal MeasurableTrig
  Integrable.
From Quince.Probability Require Import ProbabilityMeasure RandomVariable LebesgueExpectation.
From Quince.Statistics Require Import CharacteristicFunction.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section Affine.

  (** * 1. Scaling *)

  (** [φ_{a f}(t) = φ_f(t a)]. *)
  Theorem char_fn_scale `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (f : X -> R)
      `{IsMeasurableMap0 : !IsMeasurableMap f} (a t : R)
    : char_fn (law P (fun x => a * f x)) t = char_fn (law P f) (t * a).
  Proof.
    assert (e : forall x, t * (a * f x) = t * a * f x) by (intro x; cring_paths).
    unfold char_fn.
    rewrite (expectation_law P (fun x => a * f x) (fun y => cos (t * y))
               (IsMeasurableMap1 := measurable_cos_scale t)),
      (expectation_law P (fun x => a * f x) (fun y => sin (t * y))
         (IsMeasurableMap1 := measurable_sin_scale t)),
      (expectation_law P f (fun y => cos (t * a * y))
         (IsMeasurableMap1 := measurable_cos_scale (t * a))),
      (expectation_law P f (fun y => sin (t * a * y))
         (IsMeasurableMap1 := measurable_sin_scale (t * a))).
    apply path_C; cbn [Re Im]; apply ap; apply path_forall; intro x; rewrite e; reflexivity.
  Qed.

  (** * 2. Shifting *)

  (** [e^{itb}] as an element of [C]. *)
  Definition phase `{lem : ExcludedMiddle} `{ua : Univalence}
      (u : R) : C := Build_C (cos u) (sin u).

  Example phase_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (u : R) : phase u = Build_C (cos u) (sin u) := idpath.

  (** [φ_{b + f}(t) = e^{itb} φ_f(t)]. *)
  Theorem char_fn_shift `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (f : X -> R)
      `{IsMeasurableMap0 : !IsMeasurableMap f} (b t : R)
    : char_fn (law P (fun x => b + f x)) t = phase (t * b) * char_fn (law P f) t.
  Proof.
    pose proof (measurable_cos_scale t) as mc. pose proof (measurable_sin_scale t) as ms.
    pose proof (measurable_compose f (fun y => cos (t * y))) as mc'.
    pose proof (measurable_compose f (fun y => sin (t * y))) as ms'.
    assert (bc : forall c, IsIntegrable (pmeasure P) (fun x => c * cos (t * f x)))
      by (intro c; exact (integrable_scal_bounded P c (fun x => cos (t * f x))
                            (fun x => cos_abs_le _))).
    assert (bs : forall c, IsIntegrable (pmeasure P) (fun x => c * sin (t * f x)))
      by (intro c; exact (integrable_scal_bounded P c (fun x => sin (t * f x))
                            (fun x => sin_abs_le _))).
    assert (z : forall x, t * (b + f x) = t * b + t * f x) by (intro x; cring_paths).
    unfold char_fn, phase.
    rewrite (expectation_law P (fun x => b + f x) (fun y => cos (t * y))),
      (expectation_law P (fun x => b + f x) (fun y => sin (t * y))),
      (expectation_law P f (fun y => cos (t * y))), (expectation_law P f (fun y => sin (t * y))).
    apply path_C; cbn [Re Im mult C_mult].
    - assert (e : (fun x => cos (t * (b + f x)))
                  = (fun x => cos (t * b) * cos (t * f x) + - sin (t * b) * sin (t * f x))).
      { apply path_forall; intro x. rewrite z, (snd (sin_cos_plus _ _)). cring_paths. }
      rewrite e, (expectation_plus P _ _ (IsIntegrable0 := bc _) (IsIntegrable1 := bs _)),
        (expectation_scal P (cos (t * b)) _ (IsMeasurableMap0 := mc')),
        (expectation_scal P (- sin (t * b)) _ (IsMeasurableMap0 := ms')).
      cring_paths.
    - assert (e : (fun x => sin (t * (b + f x)))
                  = (fun x => sin (t * b) * cos (t * f x) + cos (t * b) * sin (t * f x))).
      { apply path_forall; intro x. rewrite z. exact (fst (sin_cos_plus _ _)). }
      rewrite e, (expectation_plus P _ _ (IsIntegrable0 := bc _) (IsIntegrable1 := bs _)),
        (expectation_scal P (sin (t * b)) _ (IsMeasurableMap0 := mc')),
        (expectation_scal P (cos (t * b)) _ (IsMeasurableMap0 := ms')).
      cring_paths.
  Qed.

End Affine.

(** * 3. Examples *)

(** [e^{i0} = 1]. *)
Example phase_0 `{lem : ExcludedMiddle} `{ua : Univalence} : phase 0 = 1.
Proof. unfold phase. apply path_C; cbn [Re Im one C_one]; [exact cos_0 | exact sin_0]. Qed.
