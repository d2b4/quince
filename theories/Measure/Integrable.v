(** Integrable real functions and their integral. A measurable
    [f : X -> R] is integrable when the integral of [|f|] is finite; its
    integral is the integral of its positive part [of_real (f x)] less
    that of its negative part [of_real (- f x)], each read as a real by
    [to_real] (IntegralScaling). The integral of [|f|] is the sum of the
    two, so both are finite exactly when [f] is integrable. Sums,
    multiples, negatives and absolute values of integrable functions are
    integrable, and so is a measurable function dominated by one.
    Being integrable is a proposition. Scaling the measure by [c] keeps
    a function integrable and scales its integral by [c].
    Linearity and monotonicity are in IntegralLinear.

    Original; Folland, *Real Analysis*, section 2.3 (the definition of
    [L¹] and of the integral of a real function), for the statements.

    Contents:
    1. Positive and negative parts
    2. Integrable functions
    3. The integral

    Layer: Measure.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import ExtendedArith SigmaAlgebra MeasurableMap Borel
  ExtendedReal ExtendedSeries Measure MeasurableReal MeasurableExtended
  SimpleFunction SimpleIntegral SimpleRep Integral IntegralAdditive IntegralScaling.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_ennreal.
#[local] Existing Instance measurable_R.

(** * 1. Positive and negative parts *)

Lemma of_real_abs `{lem : ExcludedMiddle} `{ua : Univalence}
  (y : R) : of_real (Rabs y) = of_real y + of_real (- y).
Proof.
  destruct (Rle_lt_dec y 0) as [l | l].
  - assert (l' : 0 ≤ - y) by linarith.
    rewrite (Rabs_left1 y l), (of_real_nonpos y l), ennreal_plus_zero_l. reflexivity.
  - assert (l' : - y ≤ 0) by linarith.
    rewrite (Rabs_pos_eq y (Rlt_le_incl _ _ l)), (of_real_nonpos (- y) l').
    exact (ennreal_plus_zero_r _)^.
Qed.

Lemma Rabs_Rmax `{lem : ExcludedMiddle} `{ua : Univalence} (y : R) : Rabs y = Rmax y (- y).
Proof.
  destruct (Rle_lt_dec y 0) as [l | l].
  - rewrite (Rabs_left1 y l). symmetry. apply Rmax_right. linarith.
  - rewrite (Rabs_pos_eq y (Rlt_le_incl _ _ l)). symmetry. apply Rmax_left. linarith.
Qed.

Example of_real_abs_neg `{lem : ExcludedMiddle} `{ua : Univalence}
  : of_real (Rabs (- (1 : R))) = of_real (- (1 : R)) + of_real (- - (1 : R)).
Proof. exact (of_real_abs _). Qed.

Section Integrable.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal).

  Global Instance measurable_real_abs `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : X -> R) `{!IsMeasurableMap f}
    : IsMeasurableMap (fun x => Rabs (f x)).
  Proof.
    exact (transport IsMeasurableMap (path_forall _ _ (fun x => (Rabs_Rmax (f x))^)) _).
  Qed.

  Lemma lintegral_abs `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    (f : X -> R) `{!IsMeasurableMap f}
    : lintegral mu (fun x => of_real (Rabs (f x)))
      = lintegral mu (fun x => of_real (f x)) + lintegral mu (fun x => of_real (- f x)).
  Proof.
    rewrite (lintegral_ext mu _ _ (fun x => of_real_abs (f x))). exact (lintegral_plus mu _ _).
  Qed.

  (** * 2. Integrable functions *)

  Class IsIntegrable `{lem : ExcludedMiddle} `{ua : Univalence} (f : X -> R) := {
    integrable_measurable :: IsMeasurableMap f ;
    integrable_finite : lintegral mu (fun x => of_real (Rabs (f x))) <> infty }.

  Global Instance ishprop_isintegrable `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : X -> R) : IsHProp (IsIntegrable f).
  Proof. exact (istrunc_equiv_istrunc _ (ltac:(issig) : _ <~> IsIntegrable f)). Qed.

  Lemma integrable_pos `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    (f : X -> R) `{!IsIntegrable f}
    : lintegral mu (fun x => of_real (f x)) <> infty.
  Proof.
    exact (finite_plus_l _ _ (transport (fun t => t <> infty) (lintegral_abs f)
                                integrable_finite)).
  Qed.

  Lemma integrable_neg `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    (f : X -> R) `{!IsIntegrable f}
    : lintegral mu (fun x => of_real (- f x)) <> infty.
  Proof.
    exact (finite_plus_l _ _ (transport (fun t => t <> infty)
                                (lintegral_abs f @ ennreal_plus_comm _ _) integrable_finite)).
  Qed.

  Lemma integrable_of_parts `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    (f : X -> R) `{!IsMeasurableMap f}
    (p : lintegral mu (fun x => of_real (f x)) <> infty)
    (n : lintegral mu (fun x => of_real (- f x)) <> infty)
    : IsIntegrable f.
  Proof. split; [exact _ |]. rewrite (lintegral_abs f). exact (finite_plus _ _ p n). Qed.

  (** A measurable function dominated by an integrable one. *)
  Lemma integrable_dominated `{lem : ExcludedMiddle} `{ua : Univalence}
    (f g : X -> R) `{!IsMeasurableMap f} `{!IsIntegrable g}
    (h : forall x, Rabs (f x) ≤ Rabs (g x))
    : IsIntegrable f.
  Proof.
    split; [exact _ |].
    refine (finite_le _ _ (lintegral_mono mu _ _ (fun x => of_real_le _ _ (h x))) _).
    exact integrable_finite.
  Qed.

  Global Instance integrable_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsMeasure0 : !IsMeasure mu} : IsIntegrable (fun _ => 0).
  Proof.
    split; [exact _ |]. rewrite (lintegral_ext mu _ (fun _ => 0)).
    - rewrite (lintegral_zero mu). intros q. exact (inl_ne_inr _ _ q).
    - intros x. rewrite Rabs_R0. exact of_real_zero.
  Qed.

  Global Instance integrable_opp `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : X -> R) `{!IsIntegrable f} : IsIntegrable (fun x => - f x).
  Proof.
    split; [exact _ |]. rewrite (lintegral_ext mu _ (fun x => of_real (Rabs (f x)))).
    - exact integrable_finite.
    - intros x. rewrite Rabs_Ropp. reflexivity.
  Qed.

  Global Instance integrable_abs `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : X -> R) `{!IsIntegrable f}
    : IsIntegrable (fun x => Rabs (f x)).
  Proof.
    refine (integrable_dominated _ f _). intros x. rewrite Rabs_Rabsolu. exact (Rle_refl _).
  Qed.

  Global Instance integrable_plus `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsMeasure0 : !IsMeasure mu} (f g : X -> R) `{!IsIntegrable f} `{!IsIntegrable g}
    : IsIntegrable (fun x => f x + g x).
  Proof.
    split; [exact _ |].
    refine (finite_le _ (lintegral mu (fun x => of_real (Rabs (f x)) + of_real (Rabs (g x))))
              _ _).
    - apply lintegral_mono. intros x.
      rewrite <- (of_real_plus _ _ (Rabs_pos _) (Rabs_pos _)).
      exact (of_real_le _ _ (Rabs_triang _ _)).
    - rewrite (lintegral_plus mu (fun x => of_real (Rabs (f x))) (fun x => of_real (Rabs (g x)))).
      exact (finite_plus _ _ integrable_finite integrable_finite).
  Qed.

  Global Instance integrable_scal `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsMeasure0 : !IsMeasure mu} (c : R) (f : X -> R) `{!IsIntegrable f}
    : IsIntegrable (fun x => c * f x).
  Proof.
    split; [exact _ |].
    pose (a := (Rabs c; Rabs_pos c) : nonneg_real).
    rewrite (lintegral_ext mu _ (fun x => inl a * of_real (Rabs (f x)))).
    - rewrite (lintegral_scale mu a (fun x => of_real (Rabs (f x)))). exact (finite_scale a _ integrable_finite).
    - intros x. rewrite <- of_real_scale. cbn. rewrite Rabs_mult. reflexivity.
  Qed.

  (** * 3. The integral *)

  Definition integral `{lem : ExcludedMiddle} `{ua : Univalence} (f : X -> R) : R
    := to_real (lintegral mu (fun x => of_real (f x)))
       - to_real (lintegral mu (fun x => of_real (- f x))).

  Example integral_at `{lem : ExcludedMiddle} `{ua : Univalence} (f : X -> R)
    : integral f = to_real (lintegral mu (fun x => of_real (f x)))
                   - to_real (lintegral mu (fun x => of_real (- f x))) := idpath.

  (** A non-negative function's integral is that of its positive part. *)
  Lemma integral_nonneg_eq `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    (f : X -> R) (h : forall x, 0 ≤ f x)
    : integral f = to_real (lintegral mu (fun x => of_real (f x))).
  Proof.
    unfold integral. rewrite (lintegral_ext mu (fun x => of_real (- f x)) (fun _ => 0)).
    - rewrite (lintegral_zero mu), to_real_zero. cring_paths.
    - intros x. apply of_real_nonpos. pose proof (h x). linarith.
  Qed.

  Lemma integral_zero `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    : integral (fun _ => 0) = 0.
  Proof.
    rewrite (integral_nonneg_eq _ (fun _ => Rle_refl 0)).
    rewrite (lintegral_ext mu _ (fun _ => 0) (fun _ => of_real_zero)), (lintegral_zero mu).
    exact to_real_zero.
  Qed.

  Lemma integral_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    (f : X -> R) (h : forall x, 0 ≤ f x) : 0 ≤ integral f.
  Proof. rewrite (integral_nonneg_eq f h). exact (to_real_nonneg _). Qed.

  (** An integrable non-negative function's integral in [[0, ∞]] is its
      integral. *)
  Lemma lintegral_integral `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    (f : X -> R) `{!IsIntegrable f} (h : forall x, 0 ≤ f x)
    : lintegral mu (fun x => of_real (f x)) = of_real (integral f).
  Proof. rewrite (integral_nonneg_eq f h). exact (of_real_to_real _ (integrable_pos f))^. Qed.

End Integrable.

Arguments Build_IsIntegrable {X H} mu {lem ua} f integrable_measurable integrable_finite.

(** Scaling the measure by [c] keeps a function integrable and scales
    its integral by [c]. *)
Section MeasureScale.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal).

  Lemma integrable_measure_scale `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsMeasure0 : !IsMeasure mu} (c : nonneg_real) (g : X -> R) `{!IsIntegrable mu g}
    : IsIntegrable (fun A => inl c * mu A) g.
  Proof.
    split; [exact _ |].
    rewrite (lintegral_measure_scale mu c (fun x => of_real (Rabs (g x)))).
    exact (finite_scale c _ (integrable_finite mu (f := g))).
  Qed.

  Theorem integral_measure_scale `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsMeasure0 : !IsMeasure mu} (c : nonneg_real) (g : X -> R) `{!IsMeasurableMap g}
    : integral (fun A => inl c * mu A) g = c.1 * integral mu g.
  Proof.
    unfold integral.
    rewrite (lintegral_measure_scale mu c (fun x => of_real (g x))),
      (lintegral_measure_scale mu c (fun x => of_real (- g x))), !to_real_scale.
    cring_paths.
  Qed.

End MeasureScale.
