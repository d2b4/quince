(** The conditional expectation in [L²] of a non-negative function is
    its conditional expectation in [[0, ∞]]. If [g] is measurable over
    a sub-σ-algebra [G] and its class is the conditional expectation of
    the class of [f ≥ 0] in [L²] of a finite measure, then [g] and [f]
    have the same integral over each set of [G]
    ([Measure/CondExpSets]), so [g] is non-negative almost everywhere
    and [of_real ∘ g] is a conditional expectation of [of_real ∘ f] in
    the sense of [Measure/CondExpPos] ([Measure/CondExpPosExists]). So
    a conditional expectation computed in [L²] gives the one asked for
    by a conditional second-moment bound.

    Original; Williams, *Probability with Martingales*, section 9.5
    (the conditional expectation of a non-negative variable), for the
    statement.

    Contents:
    1. From [L²] to [[0, ∞]]
    2. Examples

    Layer: Measure.
    Dependencies: CondExpSets, CondExpPos, CondExpPosExists, CondExpL2,
    L2Sub, LpSpace, LpIntegrable, IndicatorReal, MeasurableReal, MeasurableExtended,
    AlmostEverywhere, ExtendedSeries, ExtendedReal, Measure, Borel, MeasurableMap,
    SigmaAlgebra; Reals Axioms; Hierarchy Operations, Notations; HoTT
  Basics, Types, Truncations, ExcludedMiddle, Hierarchy/Projective.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Projective.
From Quince.Reals Require Import Axioms.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal ExtendedSeries Measure MeasurableExtended
  MeasurableReal AlmostEverywhere IndicatorReal LpIntegrable LpSpace L2Sub CondExpL2 CondExpSets CondExpPos
  CondExpPosExists.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance measurable_ennreal.

(** * 1. From [L²] to [[0, ∞]] *)

Section CondExpPosL2.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X : Type} `{Measurable X}
    `{!IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu}
    (hfin : forall U, mu U <> infty)
    (G : (X -> HProp) -> Type) (sG : @IsSigmaAlgebra X G) (sub : forall U, G U -> is_measurable U).

  Local Notation E := (cond_exp mu G sG sub).

  Theorem cond_exp_pos_of_l2 (f g : LpFun mu 2) (hf : forall x, 0 ≤ f x)
    (mg : @IsMeasurableMap X R G _ g) (hg : lp_class mu 2 g = E (lp_class mu 2 f))
    : is_cond_exp_pos mu G (fun x => of_real (f x)) (fun x => of_real (g x)).
  Proof.
    split; [exact (@measurable_of_real _ _ X G sG g mg) |]. intros A gA.
    refine (@lset_of_real _ _ X _ _ mu _ G sG sub f g (integrable_l2 mu hfin f) (integrable_l2 mu hfin g)
              hf mg (fun B gB => _) A gA).
    pose proof (cond_exp_set mu hfin G sG sub (lp_class mu 2 f) B gB) as q. rewrite <- hg in q. exact q.
  Qed.
End CondExpPosL2.

(** * 2. Examples *)

Section Examples.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X : Type} `{Measurable X}
    `{!IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu}
    (hfin : forall U, mu U <> infty).

  (** Over the whole σ-algebra a non-negative function is its own conditional expectation. *)
  Example cond_exp_pos_of_l2_self (f : LpFun mu 2) (hf : forall x, 0 ≤ f x)
    : is_cond_exp_pos mu is_measurable (fun x => of_real (f x)) (fun x => of_real (f x)).
  Proof.
    refine (cond_exp_pos_of_l2 mu hfin is_measurable _ (fun U h => h) f f hf _ _).
    - eapply lp_measurable; exact (lp_fun_islp _ _ f).
    - exact (cond_exp_of_mem mu is_measurable _ (fun U h => h) _
               (snd (l2_sub_iff mu is_measurable _) (tr (f; (ltac:(eapply lp_measurable; exact (lp_fun_islp _ _ f)), idpath)))))^.
  Qed.
End Examples.
