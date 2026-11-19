(** The extended real line [[-∞, ∞]] and the integral of a function
    into it. [ereal] is [R] with [+∞] and [-∞] adjoined. Its Borel
    subsets are those whose trace on [R] is Borel, the image σ-algebra
    of [R]'s along [efin] ([measurable_ereal]); a subset's membership of
    [±∞] is free. The positive and negative parts [epos], [eneg] of a
    value lie in [[0, ∞]] and are Borel measurable ([measurable_epos],
    [measurable_eneg]), so a Borel [f : X → [-∞, ∞]] has
    [∫ f⁺] and [∫ f⁻] in [[0, ∞]]. Its integral [∫ f = ∫ f⁺ - ∫ f⁻]
    ([eintegral]) is defined when one of them is finite
    ([has_eintegral]); when both are infinite [ediff] returns [0], a
    value no statement here reads. For a real integrable [f] it is
    [Measure/Integrable]'s [integral] ([eintegral_real]).

    Original, following Axler, *Measure, Integration & Real Analysis*
    (Springer GTM 282, 2020; author's PDF dated 12 June 2026),
    Definition 3.17 (p. 81) for [f⁺] and [f⁻] and Definition 3.18
    (p. 81) for [∫ f], read on the rendered pages. Axler's Borel subsets
    of [[-∞, ∞]] (Definition 2.50, p. 36) are those whose intersection
    with [R] is Borel, as here. Axler leaves [∫ f] undefined when
    [∫ f⁺ = ∫ f⁻ = ∞]; here [has_eintegral] says when it is defined.

    Contents:
    1. The extended real line
    2. Borel subsets and the parts
    3. The integral
    4. Examples

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Reals Require Import Axioms.
From Quince.Measure Require Import ExtendedReal ExtendedSeries SigmaAlgebra MeasurableMap Borel
  MeasurableReal MeasurableExtended Measure Integral Integrable IntegralScaling.

Local Open Scope hierarchy_scope.

(** * 1. The extended real line *)

Inductive ereal : Type :=
| efin : R -> ereal
| epinf : ereal
| eminf : ereal.

(** The positive part [max(x, 0)] and the negative part [max(-x, 0)]. *)
Definition epos `{lem : ExcludedMiddle} `{ua : Univalence} (x : ereal) : ennreal :=
  match x with efin y => of_real y | epinf => infty | eminf => 0 end.

Definition eneg `{lem : ExcludedMiddle} `{ua : Univalence} (x : ereal) : ennreal :=
  match x with efin y => of_real (- y) | epinf => 0 | eminf => infty end.

(** [a - b] for [a, b] in [[0, ∞]], with [∞ - ∞] read as [0]. *)
Definition ediff (a b : ennreal) : ereal :=
  match a, b with
  | inl x, inl y => efin (x.1 - y.1)
  | inr _, inl _ => epinf
  | inl _, inr _ => eminf
  | inr _, inr _ => efin 0
  end.

Lemma ediff_finite (a b : ennreal) (ha : a <> infty) (hb : b <> infty)
  : ediff a b = efin (to_real a - to_real b).
Proof.
  destruct a as [x | []]; [| destruct (ha idpath)].
  destruct b as [y | []]; [| destruct (hb idpath)].
  reflexivity.
Qed.

Lemma ediff_infty_l (b : ennreal) (hb : b <> infty) : ediff infty b = epinf.
Proof. destruct b as [y | []]; [reflexivity | destruct (hb idpath)]. Qed.

Lemma ediff_infty_r (a : ennreal) (ha : a <> infty) : ediff a infty = eminf.
Proof. destruct a as [x | []]; [reflexivity | destruct (ha idpath)]. Qed.

(** * 2. Borel subsets and the parts *)

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_ennreal.

(** A subset of [[-∞, ∞]] is Borel when its trace on [R] is. *)
Definition measurable_ereal `{lem : ExcludedMiddle} `{ua : Univalence}
    : Measurable ereal := measurable_image efin.

#[local] Existing Instance measurable_ereal.

Definition issigmaalgebra_ereal `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} : IsSigmaAlgebra ereal
  := issigmaalgebra_image efin.

Global Instance measurable_efin `{lem : ExcludedMiddle} `{ua : Univalence}
    : IsMeasurableMap efin := measurable_to_image efin.

Section Parts.


  Global Instance measurable_epos `{lem : ExcludedMiddle} `{ua : Univalence} : IsMeasurableMap epos.
  Proof.
    intros V mV. exact (measurable_of_real (fun x : R => x) V mV).
  Qed.

  Global Instance measurable_eneg `{lem : ExcludedMiddle} `{ua : Univalence} : IsMeasurableMap eneg.
  Proof.
    intros V mV. exact (measurable_of_real (fun x : R => - x) V mV).
  Qed.

End Parts.

(** * 3. The integral *)

Section EIntegral.

  (** [∫ f⁺] or [∫ f⁻] finite, Axler's condition for [∫ f]. *)
  Definition has_eintegral `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal) (f : X -> ereal) : Type
    := (lintegral mu (fun x => epos (f x)) <> infty)
       + (lintegral mu (fun x => eneg (f x)) <> infty).

  Definition eintegral `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal) (f : X -> ereal) : ereal
    := ediff (lintegral mu (fun x => epos (f x))) (lintegral mu (fun x => eneg (f x))).

  (** A real integrable function has an integral in [[-∞, ∞]], and it
      is the real one. *)
  Lemma has_eintegral_real `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (f : X -> R) `{!IsIntegrable mu f}
    : has_eintegral mu (fun x => efin (f x)).
  Proof. exact (inl (integrable_pos mu f)). Qed.

  Theorem eintegral_real `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (f : X -> R) `{!IsIntegrable mu f}
    : eintegral mu (fun x => efin (f x)) = efin (integral mu f).
  Proof. exact (ediff_finite _ _ (integrable_pos mu f) (integrable_neg mu f)). Qed.

End EIntegral.

(** * 4. Examples *)

Example epos_minf `{lem : ExcludedMiddle} `{ua : Univalence} : epos eminf = 0 := idpath.

Example eneg_fin `{lem : ExcludedMiddle} `{ua : Univalence}
    (y : R) : eneg (efin y) = of_real (- y) := idpath.

Example ediff_infty_fin (x : nonneg_real) : ediff infty (inl x) = epinf := idpath.

Example measurable_ereal_at `{lem : ExcludedMiddle} `{ua : Univalence} (V : ereal -> HProp)
  : measurable_ereal V = measurable_R (fun x => V (efin x)) := idpath.

Example has_eintegral_at `{lem : ExcludedMiddle} `{ua : Univalence} {X : Type} `{Measurable X}
  (mu : (X -> HProp) -> ennreal) (f : X -> ereal)
  : has_eintegral mu f
    = ((lintegral mu (fun x => epos (f x)) <> infty)
       + (lintegral mu (fun x => eneg (f x)) <> infty)) := idpath.

Example eintegral_at `{lem : ExcludedMiddle} `{ua : Univalence} {X : Type} `{Measurable X}
  (mu : (X -> HProp) -> ennreal) (f : X -> ereal)
  : eintegral mu f
    = ediff (lintegral mu (fun x => epos (f x))) (lintegral mu (fun x => eneg (f x))) := idpath.
