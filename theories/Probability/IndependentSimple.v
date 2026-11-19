(** Simple functions of independent random variables. For independent
    [f] and [g], functions of [f] and of [g] are independent. For values
    [φ], [ψ] of representations on [R] (ExtendedToReal), bounded by the
    sum of their coefficients and so integrable, the expectation of
    [φ(f) ψ(g)] is [E φ(f) E ψ(g)], by induction on the two
    representations: on indicators it is the definition of independence.

    Original; Durrett, *Probability: Theory and Examples*, section 2.1
    (Theorem 2.1.12, for indicators and simple functions), for the
    statement.

    Contents:
    1. Functions of independent random variables
    2. Simple functions of independent random variables

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import List Operations Notations Orders Ring
  HPropLattice Subsets CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitAlgebra.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal ExtendedSup
  ExtendedSeries Measure MeasurableReal MeasurableExtended SimpleFunction
  SimpleApproximation
  SimpleIntegral SimpleStandard Integral IntegralAdditive IntegralScaling Integrable
  IntegralLinear IndicatorReal DominatedConvergence ExtendedLimits ExtendedToReal.
From Quince.Probability Require Import ProbabilityMeasure RandomVariable Independence
  LebesgueExpectation MarkovIntegral.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_ennreal.

Fixpoint srep_bound (l : srep R) : R
  := match l with
     | nil => 0
     | (c, _) :: l => c.1 + srep_bound l
     end.

Example srep_bound_nil : srep_bound nil = 0 := idpath.

Section Product.

  Context {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R).

  (** * 1. Functions of independent random variables *)

  Lemma independent_compose `{lem : ExcludedMiddle} `{ua : Univalence}
      (f g : X -> R) (hfg : IndependentRV P f g) (h k : R -> R)
    `{!IsMeasurableMap h} `{!IsMeasurableMap k}
    : IndependentRV P (fun x => h (f x)) (fun x => k (g x)).
  Proof.
    intros A B mA mB.
    exact (hfg (preimage h A) (preimage k B) (measurable_preimage (f := h) A mA)
             (measurable_preimage (f := k) B mB)).
  Qed.

  (** * 2. Simple functions of independent random variables *)

  Lemma srep_rvalue_le_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      (l : srep R) (y : R) : srep_rvalue l y ≤ srep_bound l.
  Proof.
    induction l as [| [c A] l IH]; [exact (Rle_refl _) |].
    cbn [srep_rvalue srep_bound]. refine (Rplus_le_compat _ _ _ _ _ IH).
    refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ c.2 (rind_le_one A y)) _).
    assert (e : c.1 * 1 = c.1) by cring_paths. rewrite e. exact (Rle_refl _).
  Qed.

  Lemma measurable_srep_comp `{lem : ExcludedMiddle} `{ua : Univalence}
      (h : X -> R) `{!IsMeasurableMap h} (l : srep R)
    (ml : srep_measurable l)
    : IsMeasurableMap (fun x => srep_rvalue l (h x)).
  Proof. pose proof (measurable_srep_rvalue l ml). exact (measurable_compose h (srep_rvalue l)). Qed.

  (** A product of non-negative measurable functions with bounds is
      integrable. *)
  Lemma integrable_bounded_product `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (u v : X -> R) `{!IsMeasurableMap u} `{!IsMeasurableMap v}
    (B C : R) (hu : forall x, 0 ≤ u x) (hv : forall x, 0 ≤ v x) (hB : forall x, u x ≤ B)
    (hC : forall x, v x ≤ C)
    : IsIntegrable (pmeasure P) (fun x => u x * v x).
  Proof.
    refine (integrable_bounded P _ (B * C) _). intros x.
    rewrite (Rabs_pos_eq _ (Rmult_le_pos _ _ (hu x) (hv x))).
    refine (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ (hv x) (hB x)) _).
    exact (Rmult_le_compat_l _ _ _ (Rle_trans _ _ _ (hu x) (hB x)) (hC x)).
  Qed.

  Context (f g : X -> R).

  Lemma integrable_srep_comp `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (h : X -> R) `{!IsMeasurableMap h} (l : srep R)
    (ml : srep_measurable l)
    : IsIntegrable (pmeasure P) (fun x => srep_rvalue l (h x)).
  Proof.
    pose proof (measurable_srep_comp h l ml).
    refine (integrable_bounded P _ (srep_bound l) _). intros x.
    rewrite (Rabs_pos_eq _ (srep_rvalue_nonneg l _)). exact (srep_rvalue_le_bound l _).
  Qed.

  Lemma integrable_rind_srep `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} `{IsMeasurableMap1 : !IsMeasurableMap g}
      (F : X -> HProp) (mF : is_measurable F) (l : srep R)
    (ml : srep_measurable l)
    : IsIntegrable (pmeasure P) (fun x => rind F x * srep_rvalue l (g x)).
  Proof.
    pose proof (measurable_srep_comp g l ml). pose proof (measurable_rind F mF).
    exact (integrable_bounded_product _ _ 1 (srep_bound l) (rind_nonneg F)
             (fun x => srep_rvalue_nonneg l _) (rind_le_one F) (fun x => srep_rvalue_le_bound l _)).
  Qed.

  Lemma integrable_srep_product `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} `{IsMeasurableMap0 : !IsMeasurableMap f}
      `{IsMeasurableMap1 : !IsMeasurableMap g} (l l' : srep R) (ml : srep_measurable l)
    (ml' : srep_measurable l')
    : IsIntegrable (pmeasure P) (fun x => srep_rvalue l (f x) * srep_rvalue l' (g x)).
  Proof.
    pose proof (measurable_srep_comp f l ml). pose proof (measurable_srep_comp g l' ml').
    exact (integrable_bounded_product _ _ (srep_bound l) (srep_bound l')
             (fun x => srep_rvalue_nonneg l _) (fun x => srep_rvalue_nonneg l' _)
             (fun x => srep_rvalue_le_bound l _) (fun x => srep_rvalue_le_bound l' _)).
  Qed.

  Lemma expectation_ext `{lem : ExcludedMiddle} `{ua : Univalence}
      (u v : X -> R) (e : forall x, u x = v x)
    : expectation P u = expectation P v.
  Proof. exact (ap (expectation P) (path_forall _ _ e)). Qed.

  Lemma expectation_rind_srep `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} `{IsMeasurableMap0 : !IsMeasurableMap f}
      `{IsMeasurableMap1 : !IsMeasurableMap g} (hfg : IndependentRV P f g)
      (A : R -> HProp) (mA : is_measurable A) (l : srep R)
    (ml : srep_measurable l)
    : expectation P (fun x => rind (preimage f A) x * srep_rvalue l (g x))
      = P (preimage f A) * expectation P (fun x => srep_rvalue l (g x)).
  Proof.
    pose proof (measurable_preimage (f := f) A mA) as mF.
    induction l as [| [d B] l IH].
    - rewrite (expectation_ext _ (fun _ => 0) (fun x => ring_mult_0_r _)), (expectation_const P 0),
        (expectation_ext (fun x => srep_rvalue nil (g x)) (fun _ => 0) (fun x => idpath)),
        (expectation_const P 0).
      cring_paths.
    - pose proof (measurable_preimage (f := g) B (fst ml)) as mG.
      pose proof (measurable_rind _ (measurable_meet _ _ mF mG)).
      pose proof (integrable_prind P _ (measurable_meet _ _ mF mG)).
      pose proof (integrable_prind P _ mG).
      pose proof (integrable_rind_srep _ mF l (snd ml)).
      pose proof (integrable_srep_comp g l (snd ml)).
      pose proof (measurable_rind _ mG).
      rewrite (expectation_ext _ (fun x => d.1 * rind (preimage f A ⊓ preimage g B) x
                                           + rind (preimage f A) x * srep_rvalue l (g x))).
      2: { intros x. cbn [srep_rvalue]. rewrite <- (rind_meet (preimage f A) (preimage g B) x).
           change (rind B (g x)) with (rind (preimage g B) x). cring_paths. }
      rewrite (expectation_ext (fun x => srep_rvalue ((d, B) :: l) (g x))
                 (fun x => d.1 * rind (preimage g B) x + srep_rvalue l (g x)) (fun x => idpath)).
      rewrite (expectation_plus P (fun x => d.1 * rind (preimage f A ⊓ preimage g B) x)
                 (fun x => rind (preimage f A) x * srep_rvalue l (g x))),
        (expectation_plus P (fun x => d.1 * rind (preimage g B) x) (fun x => srep_rvalue l (g x))),
        (expectation_scal P d.1 (rind (preimage f A ⊓ preimage g B))),
        (expectation_scal P d.1 (rind (preimage g B))),
        (expectation_rind P _ (measurable_meet _ _ mF mG)), (expectation_rind P _ mG),
        (hfg A B mA (fst ml)), (IH (snd ml)).
      cring_paths.
  Qed.

  Theorem expectation_srep_product `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} `{IsMeasurableMap0 : !IsMeasurableMap f}
      `{IsMeasurableMap1 : !IsMeasurableMap g} (hfg : IndependentRV P f g)
      (l l' : srep R) (ml : srep_measurable l)
    (ml' : srep_measurable l')
    : expectation P (fun x => srep_rvalue l (f x) * srep_rvalue l' (g x))
      = expectation P (fun x => srep_rvalue l (f x)) * expectation P (fun x => srep_rvalue l' (g x)).
  Proof.
    induction l as [| [c A] l IH].
    - rewrite (expectation_ext _ (fun _ => 0) (fun x => ring_mult_0_l _)),
        (expectation_const P 0),
        (expectation_ext (fun x => srep_rvalue nil (f x)) (fun _ => 0) (fun x => idpath)),
        (expectation_const P 0).
      cring_paths.
    - pose proof (measurable_preimage (f := f) A (fst ml)) as mF.
      pose proof (integrable_rind_srep _ mF l' ml').
      pose proof (integrable_srep_product l l' (snd ml) ml').
      pose proof (integrable_prind P _ mF). pose proof (measurable_rind _ mF).
      pose proof (integrable_srep_comp f l (snd ml)).
      pose proof (measurable_srep_comp g l' ml').
      rewrite (expectation_ext _ (fun x => c.1 * (rind (preimage f A) x * srep_rvalue l' (g x))
                                           + srep_rvalue l (f x) * srep_rvalue l' (g x))).
      2: { intros x. cbn [srep_rvalue]. change (rind A (f x)) with (rind (preimage f A) x).
           cring_paths. }
      rewrite (expectation_ext (fun x => srep_rvalue ((c, A) :: l) (f x))
                 (fun x => c.1 * rind (preimage f A) x + srep_rvalue l (f x)) (fun x => idpath)).
      rewrite (expectation_plus P (fun x => c.1 * (rind (preimage f A) x * srep_rvalue l' (g x)))
                 (fun x => srep_rvalue l (f x) * srep_rvalue l' (g x))),
        (expectation_plus P (fun x => c.1 * rind (preimage f A) x) (fun x => srep_rvalue l (f x))),
        (expectation_scal P c.1 (fun x => rind (preimage f A) x * srep_rvalue l' (g x))),
        (expectation_scal P c.1 (rind (preimage f A))),
        (expectation_rind_srep hfg A (fst ml) l' ml'), (expectation_rind P _ mF), (IH (snd ml)).
      cring_paths.
  Qed.

End Product.
