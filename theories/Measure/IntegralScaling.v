(** Finite multiples of the integral of a non-negative function, and the
    real value of a finite element of [[0, ∞]]. For a simple function
    the integral of [c g] is [c] times that of [g], since scaling a
    representation scales its value and its integral (SimpleRep). A
    measurable [f : X -> ennreal] is the supremum of its increasing
    simple approximants (SimpleApproximation), and multiplication by a
    finite constant commutes with suprema (ExtendedScaling), so monotone
    convergence gives the integral of [c f] as [c] times the integral of
    [f]. Scaling the measure instead scales the integral the same way
    ([lintegral_measure_scale]). The real value [to_real a] of [a] is [0] at [∞]; on finite
    elements it is additive, homogeneous and monotone, [of_real (to_real a)]
    is at most [a], and only [0] has real value at most [0].

    Original; Folland, *Real Analysis*, section 2.2 (Proposition 2.14
    for the multiples), for the statements.

    Contents:
    1. Finite multiples of the integral
    2. The real value of a finite element

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import ExtendedArith SigmaAlgebra MeasurableMap ExtendedReal ExtendedSup
  ExtendedSeries ExtendedScaling Measure MeasurableReal MeasurableExtended SimpleFunction
  SimpleApproximation SimpleIntegral SimpleRep SimpleStandard Integral IntegralAdditive.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_ennreal.

(** * 1. Finite multiples of the integral *)

Example of_real_scale_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    (c : nonneg_real) : of_real (c.1 * 0) = inl c * 0.
Proof. rewrite (of_real_scale c 0). apply ap. exact of_real_zero. Qed.

Section Scaling.

  Lemma lintegral_simple_scale `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (c : nonneg_real) (g : X -> R) `{!IsSimple g}
    : lintegral mu (fun x => of_real (c.1 * g x)) = inl c * lintegral mu (fun x => of_real (g x)).
  Proof.
    pose proof (simple_srep g) as rg. strip_truncations. destruct rg as [l [ml el]].
    rewrite <- (lintegral_ext mu _ _ el).
    rewrite <- (lintegral_ext mu (srep_value (srep_scale c l)) _
                  (fun x => srep_value_scale c l x @ ap (mult (inl c)) (el x)
                            @ (of_real_scale c (g x))^)).
    rewrite (lintegral_srep mu _ (srep_measurable_scale c l ml)), (lintegral_srep mu _ ml).
    exact (srep_integral_scale mu c l).
  Qed.

  Theorem lintegral_scale `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (c : nonneg_real) (f : X -> ennreal) `{!IsMeasurableMap f}
    : lintegral mu (fun x => inl c * f x) = inl c * lintegral mu f.
  Proof.
    pose (u := fun n x => of_real (c.1 * approx (f x) n)).
    assert (e : forall x, inl c * f x = sup_seq (fun n => u n x)).
    { intros x. unfold u.
      refine (ap (mult (inl c)) (sup_seq_approx (f x))^ @ _). rewrite <- sup_seq_mult_l.
      apply ap. apply path_forall. intros n. exact (of_real_scale c _)^. }
    rewrite (lintegral_ext mu _ _ e).
    rewrite (lintegral_sup_seq mu u (fun n => _)).
    - unfold u. rewrite (lintegral_approx mu f), <- sup_seq_mult_l.
      apply ap. apply path_forall. intros n. exact (lintegral_simple_scale mu c _).
    - intros n x. unfold u. rewrite !of_real_scale.
      exact (ennreal_mult_le_compat_l _ _ _ (approx_succ_e (f x) n)).
  Qed.

  (** Scaling the measure by [c] scales a representation's integral. *)
  Lemma srep_integral_measure_scale `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (mu : (X -> HProp) -> ennreal) (c : nonneg_real) (l : srep X)
    : srep_integral (fun A => inl c * mu A) l = inl c * srep_integral mu l.
  Proof.
    unfold srep_integral.
    induction l as [| [d A] l IH]; [exact (ennreal_mult_zero_r _)^ |].
    cbn [srep_integral_on]. rewrite IH, ennreal_mult_plus_distr_l, !ennreal_mult_assoc,
      (ennreal_mult_comm (inl d) (inl c)).
    reflexivity.
  Qed.

  (** The integral against [c mu] is [c] times the integral against
      [mu]; [c mu] need not be shown a measure, since the bound from
      below goes through the simple approximants of [f] against [mu]. *)
  Theorem lintegral_measure_scale `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (c : nonneg_real) (f : X -> ennreal) `{!IsMeasurableMap f}
    : lintegral (fun A => inl c * mu A) f = inl c * lintegral mu f.
  Proof.
    apply (antisymmetry (≤)).
    - apply lintegral_le. intros l ml hl. rewrite (srep_integral_measure_scale mu).
      exact (ennreal_mult_le_compat_l _ _ _ (le_lintegral mu f l ml hl)).
    - rewrite (lintegral_approx mu f), <- sup_seq_mult_l. apply sup_seq_le. intros n.
      pose proof (simple_srep (fun x => approx (f x) n)) as r. strip_truncations.
      destruct r as [l [ml el]].
      rewrite <- (lintegral_ext mu _ _ el), (lintegral_srep mu _ ml),
        <- (srep_integral_measure_scale mu).
      apply (le_lintegral _ f l ml). intros x. rewrite el. exact (approx_le (f x) n).
  Qed.

End Scaling.

(** * 2. The real value of a finite element *)

(** The real value of [a], with [0] at [∞]. *)
Definition to_real (a : ennreal) : R := match a with inl x => x.1 | inr _ => 0 end.

Example to_real_infty : to_real infty = 0 := idpath.

Example to_real_one `{ua : Univalence} : to_real 1 = 1 := idpath.

Lemma to_real_nonneg (a : ennreal) : 0 ≤ to_real a.
Proof. destruct a as [x | []]; [exact x.2 | exact (Rle_refl 0)]. Qed.

Lemma to_real_of_real `{lem : ExcludedMiddle} `{ua : Univalence}
    (y : R) (hy : 0 ≤ y) : to_real (of_real y) = y.
Proof. rewrite (of_real_fin y hy). reflexivity. Qed.

Lemma to_real_zero : to_real 0 = 0.
Proof. reflexivity. Qed.

Lemma of_real_to_real `{lem : ExcludedMiddle} `{ua : Univalence}
    (a : ennreal) (ha : a <> infty) : of_real (to_real a) = a.
Proof.
  destruct a as [[x hx] | []]; [exact (of_real_fin x hx) | destruct (ha idpath)].
Qed.

Lemma to_real_plus `{ua : Univalence} (a b : ennreal) (ha : a <> infty) (hb : b <> infty)
  : to_real (a + b) = to_real a + to_real b.
Proof.
  destruct a as [x | []]; [| destruct (ha idpath)].
  destruct b as [y | []]; [reflexivity | destruct (hb idpath)].
Qed.

Lemma to_real_scale `{lem : ExcludedMiddle} `{ua : Univalence}
    (c : nonneg_real) (a : ennreal) : to_real (inl c * a) = c.1 * to_real a.
Proof.
  destruct a as [x | []]; [reflexivity |].
  change (to_real (scale_infty c) = c.1 * 0). unfold scale_infty.
  destruct (Rle_lt_dec c.1 0); cbn; cring_paths.
Qed.

Lemma to_real_mono (a b : ennreal) (p : a ≤ b) (hb : b <> infty) : to_real a ≤ to_real b.
Proof.
  destruct b as [y | []]; [| destruct (hb idpath)].
  destruct a as [x | []]; [exact p | destruct p].
Qed.

(** [to_real a] is at most [a]. *)
Lemma of_real_to_real_le `{lem : ExcludedMiddle} `{ua : Univalence}
    (a : ennreal) : of_real (to_real a) ≤ a.
Proof.
  destruct a as [[s hs] | []].
  - rewrite (of_real_to_real (inl (s; hs)) (fun e => inl_ne_inr _ _ e)). exact (Rle_refl s).
  - exact (le_infty _).
Qed.

(** A finite element with real value at most [0] is [0]. *)
Lemma to_real_le_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    (a : ennreal) (fa : a <> infty) (l : to_real a ≤ 0) : a = 0.
Proof.
  rewrite <- (of_real_to_real a fa).
  rewrite (Rle_antisym _ _ l (to_real_nonneg a)). exact of_real_zero.
Qed.
