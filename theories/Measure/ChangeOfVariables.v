(** The image of a [[0, ∞]]-valued measure, and the change of
    variables. For a measurable map [f : X -> Y] and a measure [mu] on
    [X], [epushforward f mu] gives a subset of [Y] the measure of its
    preimage; it is a measure, and for a finite measure it is the
    [[0, ∞]] reading of Pushforward's image measure. A representation on
    [Y] pulls back along [f] to one on [X] with value [l (f x)] and the
    same integral, so the integral of [g] against the image is at most
    that of [g ∘ f] against [mu]; conversely the increasing simple
    approximants of [g] pulled back are those of [g ∘ f], so by monotone
    convergence [∫ g d(f_* mu) = ∫ g ∘ f dmu]. Hence [g] is integrable
    against the image exactly when [g ∘ f] is against [mu], with the same
    integral.

    Original; Folland, *Real Analysis*, section 2.1 (the measure
    [mu ∘ f⁻¹]) and section 10.1 (the expectation of [g ∘ f] by the
    distribution of [f]), for the statements.

    Contents:
    1. The image of a measure
    2. Pulling back representations
    3. The change of variables

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import List Operations Notations Orders
  HPropLattice Subsets.
From Quince.Reals Require Import Axioms Abs.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel FiniteMeasure Pushforward
  ExtendedReal ExtendedSup ExtendedSeries Measure MeasurableReal MeasurableExtended SimpleFunction
  SimpleIntegral SimpleStandard Integral IntegralAdditive Integrable.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

#[local] Existing Instance measurable_ennreal.
#[local] Existing Instance measurable_R.

(** * 1. The image of a measure *)

Definition epushforward {X Y : Type} (f : X -> Y) (mu : (X -> HProp) -> ennreal)
  : (Y -> HProp) -> ennreal
  := fun V => mu (preimage f V).

Example epushforward_at {X Y : Type} (f : X -> Y) (mu : (X -> HProp) -> ennreal)
  (V : Y -> HProp)
  : epushforward f mu V = mu (fun x => V (f x)) := idpath.

Global Instance ismeasure_epushforward `{ua : Univalence} {X Y : Type} `{Measurable X, Measurable Y}
  (f : X -> Y) `{!IsMeasurableMap f} (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu}
  : IsMeasure (epushforward f mu).
Proof.
  snapply Build_IsMeasure.
  - exact (emeasure_bot (mu := mu)).
  - intros V mV dV.
    exact (emeasure_sigma_additive (mu := mu) (fun n => preimage f (V n))
             (fun n => measurable_preimage (f := f) (V n) (mV n)) (disjoint_preimage f V dV)).
Qed.

(** For a finite measure, the image of its [[0, ∞]] reading is the
    reading of its image. *)
Example epushforward_of_real `{lem : ExcludedMiddle} `{ua : Univalence}
    {X Y : Type} (f : X -> Y) (mu : (X -> HProp) -> R)
  : epushforward f (fun U => of_real (mu U)) = (fun V => of_real (pushforward f mu V))
  := idpath.

(** * 2. Pulling back representations *)

Fixpoint srep_pullback {X Y : Type} (f : X -> Y) (l : srep Y) : srep X
  := match l with
     | nil => nil
     | (c, A) :: l => (c, preimage f A) :: srep_pullback f l
     end.

Example srep_pullback_cons {X Y : Type} (f : X -> Y) (c : nonneg_real) (A : Y -> HProp)
  (l : srep Y)
  : srep_pullback f ((c, A) :: l) = (c, preimage f A) :: srep_pullback f l := idpath.

Section Pullback.

  Context {X Y : Type} (f : X -> Y).

  Lemma srep_value_pullback `{lem : ExcludedMiddle} `{ua : Univalence} (l : srep Y) (x : X)
    : srep_value (srep_pullback f l) x = srep_value l (f x).
  Proof.
    induction l as [| [c A] l IH]; [reflexivity |].
    cbn [srep_pullback srep_value]. rewrite IH. reflexivity.
  Qed.

  Lemma srep_measurable_pullback `{Measurable X, Measurable Y} `{!IsMeasurableMap f}
    (l : srep Y) (ml : srep_measurable l)
    : srep_measurable (srep_pullback f l).
  Proof.
    induction l as [| [c A] l IH]; [exact tt |].
    exact (measurable_preimage (f := f) A (fst ml), IH (snd ml)).
  Qed.

  Lemma srep_integral_pullback `{lem : ExcludedMiddle} `{ua : Univalence}
      (mu : (X -> HProp) -> ennreal) (l : srep Y)
    : srep_integral mu (srep_pullback f l) = srep_integral (epushforward f mu) l.
  Proof.
    induction l as [| [c A] l IH]; [reflexivity |].
    exact (ap (plus _) IH).
  Qed.

End Pullback.

(** * 3. The change of variables *)

Section ChangeOfVariables.

  Theorem lintegral_pushforward `{lem : ExcludedMiddle} `{ua : Univalence}
      {X Y : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X} `{H0 : Measurable Y}
      `{IsSigmaAlgebra1 : !IsSigmaAlgebra Y} (f : X -> Y) `{IsMeasurableMap0 : !IsMeasurableMap f}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (g : Y -> ennreal) `{!IsMeasurableMap g}
    : lintegral (epushforward f mu) g = lintegral mu (fun x => g (f x)).
  Proof.
    apply (antisymmetry (≤)).
    - apply lintegral_le. intros l ml hl. rewrite <- srep_integral_pullback.
      apply (le_lintegral mu _ _ (srep_measurable_pullback f l ml)). intros x.
      rewrite srep_value_pullback. exact (hl (f x)).
    - rewrite (lintegral_approx mu (fun x => g (f x))). apply sup_seq_le. intros n.
      pose proof (simple_srep (fun y => approx (g y) n)) as r. strip_truncations.
      destruct r as [l [ml el]].
      rewrite (lintegral_ext mu _ (srep_value (srep_pullback f l))).
      + rewrite (lintegral_srep mu _ (srep_measurable_pullback f l ml)), srep_integral_pullback.
        apply (le_lintegral _ g l ml). intros y. rewrite el. exact (approx_le (g y) n).
      + intros x. rewrite srep_value_pullback. exact (el (f x))^.
  Qed.

  Lemma integrable_of_pushforward `{lem : ExcludedMiddle} `{ua : Univalence}
      {X Y : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X} `{H0 : Measurable Y}
      `{IsSigmaAlgebra1 : !IsSigmaAlgebra Y} (f : X -> Y) `{IsMeasurableMap0 : !IsMeasurableMap f}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (g : Y -> R) `{!IsIntegrable (epushforward f mu) g}
    : IsIntegrable mu (fun x => g (f x)).
  Proof.
    split; [exact _ |].
    rewrite <- (lintegral_pushforward f mu (fun y => of_real (Rabs (g y)))).
    exact (integrable_finite _).
  Qed.

  Lemma integrable_pushforward `{lem : ExcludedMiddle} `{ua : Univalence}
      {X Y : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X} `{H0 : Measurable Y}
      `{IsSigmaAlgebra1 : !IsSigmaAlgebra Y} (f : X -> Y) `{IsMeasurableMap0 : !IsMeasurableMap f}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (g : Y -> R) `{!IsMeasurableMap g}
    `{!IsIntegrable mu (fun x => g (f x))}
    : IsIntegrable (epushforward f mu) g.
  Proof.
    split; [exact _ |].
    rewrite (lintegral_pushforward f mu (fun y => of_real (Rabs (g y)))).
    exact (integrable_finite _).
  Qed.

  Theorem integral_pushforward `{lem : ExcludedMiddle} `{ua : Univalence}
      {X Y : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X} `{H0 : Measurable Y}
      `{IsSigmaAlgebra1 : !IsSigmaAlgebra Y} (f : X -> Y) `{IsMeasurableMap0 : !IsMeasurableMap f}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (g : Y -> R) `{!IsMeasurableMap g}
    : integral (epushforward f mu) g = integral mu (fun x => g (f x)).
  Proof.
    unfold integral.
    rewrite (lintegral_pushforward f mu (fun y => of_real (g y))),
      (lintegral_pushforward f mu (fun y => of_real (- g y))).
    reflexivity.
  Qed.

End ChangeOfVariables.
