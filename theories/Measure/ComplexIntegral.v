(** Integrals of complex functions, as a pair of real integrals. A function [g : X -> C] is
    integrable when its parts are ([IsCIntegrable]), and [Cintegral] integrates them apart. The
    modulus of the integral is at most the integral of the modulus ([Cmod_Cintegral_le]), by
    pairing with the conjugate of the integral. The integral is additive and [C]-linear.

    Original over [Measure/IntegralLinear] and [Analysis/ComplexModulus]. No text is followed.

    Contents:
    1. Integrable complex functions
    2. The integral
    3. The modulus
    4. Examples

    Layer: Measure.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sqrt Complex ComplexModulus.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  MeasurableReal MeasurableSqrt Integrable IntegralLinear DominatedConvergence.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section ComplexIntegral.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal).

  (** * 1. Integrable complex functions *)

  Class IsCIntegrable `{lem : ExcludedMiddle} `{ua : Univalence} (g : X -> C) : Type := {
    cintegrable_re :: IsIntegrable mu (fun x => Re (g x)) ;
    cintegrable_im :: IsIntegrable mu (fun x => Im (g x)) }.

  Global Instance cintegrable_plus `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsMeasure0 : !IsMeasure mu} (g h : X -> C) `{!IsCIntegrable g} `{!IsCIntegrable h}
    : IsCIntegrable (fun x => g x + h x).
  Proof.
    split.
    - exact (integrable_plus mu (fun x => Re (g x)) (fun x => Re (h x))).
    - exact (integrable_plus mu (fun x => Im (g x)) (fun x => Im (h x))).
  Qed.

  Global Instance cintegrable_scal `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsMeasure0 : !IsMeasure mu} (c : C) (g : X -> C) `{!IsCIntegrable g}
    : IsCIntegrable (fun x => c * g x).
  Proof.
    pose proof (integrable_scal mu (Re c) (fun x => Re (g x))) as a.
    pose proof (integrable_scal mu (Re c) (fun x => Im (g x))) as b.
    pose proof (integrable_scal mu (- Im c) (fun x => Im (g x))) as d.
    pose proof (integrable_scal mu (Im c) (fun x => Re (g x))) as e.
    split.
    - refine (transport (IsIntegrable mu) (path_forall _ _ _) (integrable_plus mu _ _
                (IsIntegrable0 := a) (IsIntegrable1 := d))).
      intros x. cbn. cring_paths.
    - exact (integrable_plus mu _ _ (IsIntegrable0 := b) (IsIntegrable1 := e)).
  Qed.

  Global Instance cintegrable_of_R `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsMeasure0 : !IsMeasure mu} (f : X -> R) `{!IsIntegrable mu f}
    : IsCIntegrable (fun x => C_of_R (f x)).
  Proof.
    split; [exact _ | exact (integrable_zero mu)].
  Qed.

  Global Instance cintegrable_neg `{lem : ExcludedMiddle} `{ua : Univalence}
    (g : X -> C) `{!IsCIntegrable g}
    : IsCIntegrable (fun x => - g x).
  Proof.
    split.
    - exact (integrable_opp mu (fun x => Re (g x))).
    - exact (integrable_opp mu (fun x => Im (g x))).
  Qed.

  (** * 2. The integral *)

  Definition Cintegral `{lem : ExcludedMiddle} `{ua : Univalence} (g : X -> C) : C
    := Build_C (integral mu (fun x => Re (g x))) (integral mu (fun x => Im (g x))).

  Lemma Cintegral_plus `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    (g h : X -> C) `{!IsCIntegrable g} `{!IsCIntegrable h}
    : Cintegral (fun x => g x + h x) = Cintegral g + Cintegral h.
  Proof.
    apply path_C.
    - exact (integral_plus mu (fun x => Re (g x)) (fun x => Re (h x))).
    - exact (integral_plus mu (fun x => Im (g x)) (fun x => Im (h x))).
  Qed.

  Lemma Cintegral_scal `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    (c : C) (g : X -> C) `{!IsCIntegrable g}
    : Cintegral (fun x => c * g x) = c * Cintegral g.
  Proof.
    pose proof (integrable_scal mu (Re c) (fun x => Re (g x))) as a.
    pose proof (integrable_scal mu (Re c) (fun x => Im (g x))) as b.
    pose proof (integrable_scal mu (- Im c) (fun x => Im (g x))) as d.
    pose proof (integrable_scal mu (Im c) (fun x => Re (g x))) as e.
    apply path_C; cbn.
    - assert (r : (fun x => Re c * Re (g x) - Im c * Im (g x))
                  = fun x => Re c * Re (g x) + - Im c * Im (g x)).
      { apply path_forall. intros x. cring_paths. }
      rewrite r, (integral_plus mu _ _ (IsIntegrable0 := a) (IsIntegrable1 := d)),
        (integral_scal mu (Re c) (fun x => Re (g x))),
        (integral_scal mu (- Im c) (fun x => Im (g x))).
      cring_paths.
    - rewrite (integral_plus mu _ _ (IsIntegrable0 := b) (IsIntegrable1 := e)),
        (integral_scal mu (Re c) (fun x => Im (g x))),
        (integral_scal mu (Im c) (fun x => Re (g x))).
      reflexivity.
  Qed.

  Lemma Cintegral_minus `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    (g h : X -> C) `{!IsCIntegrable g} `{!IsCIntegrable h}
    : Cintegral (fun x => g x - h x) = Cintegral g - Cintegral h.
  Proof.
    apply path_C.
    - exact (integral_minus mu (fun x => Re (g x)) (fun x => Re (h x))).
    - exact (integral_minus mu (fun x => Im (g x)) (fun x => Im (h x))).
  Qed.

  Lemma Cintegral_of_R `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    (f : X -> R) : Cintegral (fun x => C_of_R (f x)) = C_of_R (integral mu f).
  Proof.
    apply path_C; [reflexivity |].
    exact (integral_zero mu).
  Qed.

  (** * 3. The modulus *)

  (** The modulus of a function with measurable parts is measurable. *)
  Lemma measurable_Cmod_of_parts `{lem : ExcludedMiddle} `{ua : Univalence}
    (g : X -> C) `{mr : !IsMeasurableMap (fun x => Re (g x))}
    `{mi : !IsMeasurableMap (fun x => Im (g x))}
    : IsMeasurableMap (fun x => Cmod (g x)).
  Proof.
    pose proof (measurable_real_mult (fun x => Re (g x)) (fun x => Re (g x))) as a.
    pose proof (measurable_real_mult (fun x => Im (g x)) (fun x => Im (g x))) as b.
    pose proof (measurable_real_plus _ _ (IsMeasurableMap0 := a) (IsMeasurableMap1 := b)) as c.
    exact (measurable_sqrt _ (IsMeasurableMap0 := c)).
  Qed.

  Global Instance measurable_Cmod `{lem : ExcludedMiddle} `{ua : Univalence}
    (g : X -> C) `{!IsCIntegrable g}
    : IsMeasurableMap (fun x => Cmod (g x)).
  Proof.
    destruct IsCIntegrable0 as [[mr _] [mi _]].
    exact (measurable_Cmod_of_parts g).
  Qed.

  Global Instance integrable_Cmod `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsMeasure0 : !IsMeasure mu} (g : X -> C) `{!IsCIntegrable g}
    : IsIntegrable mu (fun x => Cmod (g x)).
  Proof.
    pose proof (integrable_abs mu (fun x => Re (g x))) as a.
    pose proof (integrable_abs mu (fun x => Im (g x))) as b.
    pose proof (integrable_plus mu _ _ (IsIntegrable0 := a) (IsIntegrable1 := b)) as c.
    refine (integrable_dominated mu _ _ _ (IsIntegrable0 := c)).
    intros x.
    rewrite (Rabs_pos_eq _ (Cmod_nonneg _)).
    exact (Rle_trans _ _ _ (Cmod_le_parts _) (Rle_abs _)).
  Qed.

  (** An integrable function times a measurable bounded one. *)
  Lemma cintegrable_mult_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsMeasure0 : !IsMeasure mu} (g k : X -> C) `{!IsCIntegrable g}
    `{!IsMeasurableMap (fun x => Re (k x))} `{!IsMeasurableMap (fun x => Im (k x))}
    (B : R) (hB : forall x, Cmod (k x) ≤ B)
    : IsCIntegrable (fun x => g x * k x).
  Proof.
    pose proof (integrable_scal mu B (fun x => Cmod (g x))) as ib.
    assert (key : forall x, Cmod (g x * k x) ≤ Rabs (B * Cmod (g x))).
    { intros x.
      rewrite Cmod_mult, (Rmult_comm (Cmod (g x))).
      exact (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ (Cmod_nonneg _) (hB x)) (Rle_abs _)). }
    pose proof (integrable_measurable mu (f := fun x => Re (g x))) as mr.
    pose proof (integrable_measurable mu (f := fun x => Im (g x))) as mi.
    pose proof (measurable_real_mult (fun x => Re (g x)) (fun x => Re (k x))) as a1.
    pose proof (measurable_real_mult (fun x => Im (g x)) (fun x => Im (k x))) as a2.
    pose proof (measurable_real_mult (fun x => Re (g x)) (fun x => Im (k x))) as a3.
    pose proof (measurable_real_mult (fun x => Im (g x)) (fun x => Re (k x))) as a4.
    pose proof (measurable_real_opp _ (IsMeasurableMap0 := a2)) as a5.
    split.
    - refine (integrable_dominated mu _ (fun x => B * Cmod (g x)) _
                (IsMeasurableMap0 := measurable_real_plus _ _
                   (IsMeasurableMap0 := a1) (IsMeasurableMap1 := a5))).
      intros x. exact (Rle_trans _ _ _ (Rabs_Re_le (g x * k x)) (key x)).
    - refine (integrable_dominated mu _ (fun x => B * Cmod (g x)) _
                (IsMeasurableMap0 := measurable_real_plus _ _
                   (IsMeasurableMap0 := a3) (IsMeasurableMap1 := a4))).
      intros x. exact (Rle_trans _ _ _ (Rabs_Im_le (g x * k x)) (key x)).
  Qed.

  (** Pair with the conjugate of the integral: its real part integrates to [|∫ g|²]. *)
  Theorem Cmod_Cintegral_le `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    (g : X -> C) `{!IsCIntegrable g}
    : Cmod (Cintegral g) ≤ integral mu (fun x => Cmod (g x)).
  Proof.
    pose proof (integral_nonneg mu (fun x => Cmod (g x)) (fun x => Cmod_nonneg _)) as nn.
    pose (I := Cintegral g).
    destruct (Rle_lt_dec (Cmod I) 0) as [z | pm].
    { exact (Rle_trans _ _ _ z nn). }
    assert (key : forall x, Re I * Re (g x) + Im I * Im (g x) ≤ Cmod I * Cmod (g x)).
    { intros x.
      pose proof (Rabs_Re_le (Cconj I * g x)) as r.
      assert (c : Cmod (Cconj I) = Cmod I).
      { unfold Cmod. rewrite C_norm_sq_conj. reflexivity. }
      assert (e : Re (Cconj I * g x) = Re I * Re (g x) + Im I * Im (g x)).
      { cbn. cring_paths. }
      rewrite Cmod_mult, c, e in r.
      exact (Rle_trans _ _ _ (Rle_abs _) r). }
    pose proof (integrable_scal mu (Re I) (fun x => Re (g x))) as a.
    pose proof (integrable_scal mu (Im I) (fun x => Im (g x))) as b.
    pose proof (integrable_plus mu _ _ (IsIntegrable0 := a) (IsIntegrable1 := b)) as c.
    pose proof (integrable_scal mu (Cmod I) (fun x => Cmod (g x))) as d.
    pose proof (integral_mono mu _ _ (IsIntegrable0 := c) (IsIntegrable1 := d) key) as km.
    rewrite (integral_plus mu _ _ (IsIntegrable0 := a) (IsIntegrable1 := b)),
      (integral_scal mu (Re I) (fun x => Re (g x))),
      (integral_scal mu (Im I) (fun x => Im (g x))),
      (integral_scal mu (Cmod I) (fun x => Cmod (g x))) in km.
    assert (e : Re I * integral mu (fun x => Re (g x)) + Im I * integral mu (fun x => Im (g x))
                = Cmod I * Cmod I).
    { rewrite Cmod_sq. reflexivity. }
    rewrite e in km.
    destruct (Rle_lt_dec (Cmod I) (integral mu (fun x => Cmod (g x)))) as [l | l]; [exact l |].
    pose proof (Rmult_lt_compat_l _ _ _ pm l) as q.
    destruct (Rlt_not_le _ _ q km).
  Qed.

End ComplexIntegral.

Arguments Build_IsCIntegrable {X H} mu {lem ua} g cintegrable_re cintegrable_im.

(** * 4. Examples *)

Section Examples.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal).

  Example Cintegral_re `{lem : ExcludedMiddle} `{ua : Univalence}
    (g : X -> C) : Re (Cintegral mu g) = integral mu (fun x => Re (g x))
    := idpath.

  Example iscintegrable_of_parts `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsMeasure0 : !IsMeasure mu} (f : X -> R) `{!IsIntegrable mu f}
    : IsIntegrable mu (fun x => Re (C_of_R (f x)))
    := cintegrable_re mu (g := fun x => C_of_R (f x)).

End Examples.
