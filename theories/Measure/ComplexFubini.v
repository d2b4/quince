(** Fubini for complex functions. For [a] integrable on [X] and [b] on [Y], the product
    [a(x) b(y)] is integrable on [X × Y] ([integrable_prod_mult]), since by Tonelli its integral
    is the product of the two. The complex form follows by parts ([cintegrable_prod_mult]), and
    the iterated [Cintegral]s agree ([Cintegral_fubini]).

    Original over [Measure/Tonelli], [Measure/Fubini] and [Measure/ComplexIntegral].

    Contents:
    1. Products are integrable
    2. Complex products and Fubini

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Notations Projective.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
From Quince.Analysis Require Import Complex.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal ExtendedArith
  ExtendedSeries Measure MeasurableReal MeasurableExtended Integral IntegralAdditive IntegralScaling
  Integrable IntegralLinear
  ProductSigma ProductMeasure SigmaFinite ProductSigmaFinite Tonelli Fubini LinearChange
  ComplexIntegral.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_prod.
#[local] Existing Instance issigmaalgebra_prod.

Section ComplexFubini.

  Context {X Y : Type} `{IsSigmaAlgebra X} `{IsSigmaAlgebra Y} (mu : (X -> HProp) -> ennreal)
    (nu : (Y -> HProp) -> ennreal) (en : Exhaustion nu).

  Local Instance ismeasure_prod_complex `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasure1 : !IsMeasure nu} : IsMeasure (prod_measure mu nu)
    := ismeasure_prod_measure_sf mu nu en.

  (** * 1. Products are integrable *)

  Lemma measurable_prod_mult `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : X -> R) (b : Y -> R) `{!IsMeasurableMap a} `{!IsMeasurableMap b}
    : IsMeasurableMap (fun p : X * Y => a (fst p) * b (snd p)).
  Proof.
    pose proof (measurable_fst (X := X) (Y := Y)).
    pose proof (measurable_snd (X := X) (Y := Y)).
    pose proof (measurable_compose (@fst X Y) a).
    pose proof (measurable_compose (@snd X Y) b).
    exact (measurable_real_mult (a o fst) (b o snd)).
  Qed.

  Theorem integrable_prod_mult `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasure1 : !IsMeasure nu}
      (a : X -> R) (b : Y -> R) `{!IsIntegrable mu a}
    `{!IsIntegrable nu b}
    : IsIntegrable (prod_measure mu nu) (fun p => a (fst p) * b (snd p)).
  Proof.
    pose proof (integrable_measurable mu (f := a)) as ma.
    pose proof (integrable_measurable nu (f := b)) as mb.
    pose proof (measurable_prod_mult a b) as mp.
    refine (Build_IsIntegrable _ _ mp _).
    pose proof (integrable_abs mu a) as ia.
    pose proof (integrable_abs nu b) as ib.
    pose proof (integrable_measurable mu (f := fun x => Rabs (a x))) as mA.
    pose proof (integrable_measurable nu (f := fun y => Rabs (b y))) as mB.
    pose proof (measurable_of_real (fun x => Rabs (a x))) as oA.
    pose proof (measurable_of_real (fun y => Rabs (b y))) as oB.
    pose proof (measurable_prod_mult (fun x => Rabs (a x)) (fun y => Rabs (b y))) as mq.
    pose proof (measurable_of_real (fun p : X * Y => Rabs (a (fst p)) * Rabs (b (snd p)))) as oq.
    pose (r := to_real (lintegral nu (fun y => of_real (Rabs (b y))))).
    pose (q := to_real (lintegral mu (fun x => of_real (Rabs (a x))))).
    assert (nr : 0 ≤ r) by exact (to_real_nonneg _).
    assert (nq : 0 ≤ q) by exact (to_real_nonneg _).
    assert (eB : lintegral nu (fun y => of_real (Rabs (b y))) = of_real r)
      by exact (of_real_to_real _ (integrable_finite nu (f := b)))^.
    assert (eA : lintegral mu (fun x => of_real (Rabs (a x))) = of_real q)
      by exact (of_real_to_real _ (integrable_finite mu (f := a)))^.
    assert (inner : forall x, lintegral nu (fun y => of_real (Rabs (a x) * Rabs (b y)))
                              = of_real r * of_real (Rabs (a x))).
    { intros x.
      rewrite (lintegral_ext nu _ (fun y => of_real (Rabs (a x)) * of_real (Rabs (b y)))
                 (fun y => (of_real_mult_nonneg _ _ (Rabs_pos _))^)).
      rewrite (lintegral_scale_of_real nu _ (Rabs_pos (a x)) _), eB.
      rewrite (of_real_mult_nonneg _ _ (Rabs_pos _)), (of_real_mult_nonneg _ _ nr).
      apply ap. apply Rmult_comm. }
    assert (e : (fun p : X * Y => of_real (Rabs (a (fst p) * b (snd p))))
                = fun p => of_real (Rabs (a (fst p)) * Rabs (b (snd p)))).
    { apply path_forall. intros p. rewrite Rabs_mult. reflexivity. }
    rewrite e.
    rewrite <- (tonelli_l mu nu en _).
    cbn [fst snd].
    rewrite (lintegral_ext mu _ _ inner).
    rewrite (lintegral_scale_of_real mu _ nr _), eA, (of_real_mult_nonneg _ _ nr).
    exact (of_real_ne_infty _).
  Qed.

  (** * 2. Complex products and Fubini *)

  Global Instance cintegrable_prod_mult `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasure1 : !IsMeasure nu}
      (f : X -> C) (g : Y -> C) `{!IsCIntegrable mu f}
    `{!IsCIntegrable nu g}
    : IsCIntegrable (prod_measure mu nu) (fun p => f (fst p) * g (snd p)).
  Proof.
    pose proof (integrable_prod_mult (fun x => Re (f x)) (fun y => Re (g y))) as rr.
    pose proof (integrable_prod_mult (fun x => Im (f x)) (fun y => Im (g y))) as ii.
    pose proof (integrable_prod_mult (fun x => Re (f x)) (fun y => Im (g y))) as ri.
    pose proof (integrable_prod_mult (fun x => Im (f x)) (fun y => Re (g y))) as ir.
    split.
    - exact (integrable_plus (prod_measure mu nu) _ _ (IsIntegrable0 := rr)
               (IsIntegrable1 := integrable_opp (prod_measure mu nu) _ (IsIntegrable0 := ii))).
    - exact (integrable_plus (prod_measure mu nu) _ _ (IsIntegrable0 := ri)
               (IsIntegrable1 := ir)).
  Qed.

  Theorem Cintegral_fubini `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasure1 : !IsMeasure nu}
      `{HasTrChoice 0 nat} (em : Exhaustion mu) (F : X * Y -> C)
    `{!IsCIntegrable (prod_measure mu nu) F}
    : Cintegral mu (fun x => Cintegral nu (fun y => F (x, y)))
      = Cintegral nu (fun y => Cintegral mu (fun x => F (x, y))).
  Proof.
    apply path_C.
    - exact (fubini mu em nu en (fun p => Re (F p))).
    - exact (fubini mu em nu en (fun p => Im (F p))).
  Qed.

End ComplexFubini.
