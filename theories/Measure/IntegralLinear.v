(** Linearity and monotonicity of the integral of integrable functions.
    For [h = f + g] the positive and negative parts satisfy
    [h⁺ + f⁻ + g⁻ = h⁻ + f⁺ + g⁺], since each of [h], [f], [g] is its
    positive part less its negative part; integrating, by additivity of
    the integral of non-negative functions (IntegralAdditive), and
    reading the finite integrals as reals gives [∫ h = ∫ f + ∫ g]. The
    integral is homogeneous, by IntegralScaling for a non-negative
    factor and by exchanging the parts for a negative one; it is
    monotone, and [|∫ f| ≤ ∫ |f|]. A sum over [Fin n] of integrable
    functions is integrable with the sum of the integrals, by induction
    on [n].

    Original; Folland, *Real Analysis*, section 2.3 (Propositions 2.21
    and 2.22), for the statements.

    Contents:
    1. Positive and negative parts of a sum
    2. Linearity and monotonicity
    3. Finite sums

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Orders CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs MinMax Parts.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum.
From Quince.Measure Require Import ExtendedArith SigmaAlgebra MeasurableMap Borel
  ExtendedReal ExtendedSeries Measure MeasurableReal MeasurableExtended
  SimpleFunction SimpleApproximation SimpleRep Integral IntegralAdditive IntegralScaling
  Integrable.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_ennreal.
#[local] Existing Instance measurable_R.
#[local] Existing Instance measurable_ennreal_plus.

(** * 1. Positive and negative parts of a sum *)

Lemma of_real_max `{lem : ExcludedMiddle} `{ua : Univalence}
    (t : R) : of_real t = of_real (Rmax t 0).
Proof.
  destruct (Rle_lt_dec t 0) as [l | l].
  - rewrite (Rmax_right _ _ l), of_real_zero. exact (of_real_nonpos t l).
  - rewrite (Rmax_left _ _ (Rlt_le_incl _ _ l)). reflexivity.
Qed.

Lemma of_real_plus3 `{lem : ExcludedMiddle} `{ua : Univalence}
    (x y z : R) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
  : of_real (x + (y + z)) = of_real x + (of_real y + of_real z).
Proof.
  rewrite (of_real_plus x _ hx (Rplus_le_0_compat _ _ hy hz)).
  exact (ap (plus (of_real x)) (of_real_plus y z hy hz)).
Qed.

(** The positive and negative parts of [a = b + c]. *)
Lemma of_real_parts_plus `{lem : ExcludedMiddle} `{ua : Univalence} (a b c : R) (e : a = b + c)
  : of_real a + (of_real (- b) + of_real (- c)) = of_real (- a) + (of_real b + of_real c).
Proof.
  refine (ap011 plus (of_real_max a) (ap011 plus (of_real_max (- b)) (of_real_max (- c)))
          @ (of_real_plus3 _ _ _ (Rmax_r _ _) (Rmax_r _ _) (Rmax_r _ _))^ @ _
          @ of_real_plus3 _ _ _ (Rmax_r _ _) (Rmax_r _ _) (Rmax_r _ _)
          @ (ap011 plus (of_real_max (- a)) (ap011 plus (of_real_max b) (of_real_max c)))^).
  apply ap.
  assert (q : Rmax a 0 - Rmax (- a) 0 = Rmax b 0 - Rmax (- b) 0 + (Rmax c 0 - Rmax (- c) 0))
    by (rewrite !pos_part_minus_neg_part; exact e).
  refine (_ @ ap (fun t => t + (Rmax (- a) 0 + (Rmax (- b) 0 + Rmax (- c) 0))) q @ _);
    cring_paths.
Qed.

(** Read back the identity of the parts as one of differences. *)
Lemma parts_shuffle `{ua : Univalence}
    (p q r s t u : R) (e : p + (q + r) = s + (t + u)) : p - s = (t - q) + (u - r).
Proof. refine (_ @ ap (fun z => z - (q + r) - s) e @ _); cring_paths. Qed.


Example parts_one `{lem : ExcludedMiddle} `{ua : Univalence}
  : of_real (1 : R) + (of_real (- (1 : R)) + of_real (- (0 : R)))
    = of_real (- (1 : R)) + (of_real (1 : R) + of_real (0 : R)).
Proof. exact (of_real_parts_plus 1 1 0 ltac:(cring_paths)). Qed.

Section Linear.

  (** * 2. Linearity and monotonicity *)

  Theorem integral_opp `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal)
      (f : X -> R) : integral mu (fun x => - f x) = - integral mu f.
  Proof.
    unfold integral.
    rewrite (lintegral_ext mu (fun x => of_real (- - f x)) (fun x => of_real (f x))).
    - cring_paths.
    - intros x. rewrite Ropp_involutive. reflexivity.
  Qed.

  Lemma integral_scal_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (c : R) (hc : 0 ≤ c) (f : X -> R) `{!IsMeasurableMap f}
    : integral mu (fun x => c * f x) = c * integral mu f.
  Proof.
    pose (a := (c; hc) : nonneg_real). unfold integral.
    rewrite (lintegral_ext mu (fun x => of_real (c * f x)) (fun x => inl a * of_real (f x))
               (fun x => of_real_scale a (f x))).
    rewrite (lintegral_ext mu (fun x => of_real (- (c * f x)))
               (fun x => inl a * of_real (- f x))).
    - rewrite (lintegral_scale mu a (fun x => of_real (f x))),
        (lintegral_scale mu a (fun x => of_real (- f x))), !to_real_scale.
      cbn. cring_paths.
    - intros x. rewrite <- (of_real_scale a). apply ap. cbn. cring_paths.
  Qed.

  Theorem integral_scal `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (c : R) (f : X -> R) `{!IsMeasurableMap f}
    : integral mu (fun x => c * f x) = c * integral mu f.
  Proof.
    destruct (Rle_lt_dec 0 c) as [l | l]; [exact (integral_scal_nonneg mu c l f) |].
    assert (l' : 0 ≤ - c) by linarith.
    rewrite (ap (integral mu) (path_forall (fun x => c * f x) (fun x => - c * - f x)
                            (fun x => (ltac:(cring_paths) : c * f x = - c * - f x)))).
    rewrite (integral_scal_nonneg mu (- c) l' (fun x => - f x)), (integral_opp mu). cring_paths.
  Qed.

  Theorem integral_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (f g : X -> R) `{!IsIntegrable mu f} `{!IsIntegrable mu g}
    : integral mu (fun x => f x + g x) = integral mu f + integral mu g.
  Proof.
    assert (e : lintegral mu (fun x => of_real (f x + g x))
                + (lintegral mu (fun x => of_real (- f x)) + lintegral mu (fun x => of_real (- g x)))
                = lintegral mu (fun x => of_real (- (f x + g x)))
                  + (lintegral mu (fun x => of_real (f x)) + lintegral mu (fun x => of_real (g x)))).
    { rewrite <- (lintegral_plus mu (fun x => of_real (- f x)) (fun x => of_real (- g x))),
        <- (lintegral_plus mu (fun x => of_real (f x)) (fun x => of_real (g x))),
        <- (lintegral_plus mu (fun x => of_real (f x + g x))
              (fun x => of_real (- f x) + of_real (- g x))),
        <- (lintegral_plus mu (fun x => of_real (- (f x + g x)))
              (fun x => of_real (f x) + of_real (g x))).
      exact (lintegral_ext mu _ _ (fun x => of_real_parts_plus _ _ _ idpath)). }
    pose proof (ap to_real e) as e'.
    pose proof (integrable_pos mu f). pose proof (integrable_neg mu f).
    pose proof (integrable_pos mu g). pose proof (integrable_neg mu g).
    pose proof (integrable_pos mu (fun x => f x + g x)) as hp.
    pose proof (integrable_neg mu (fun x => f x + g x)) as hn.
    rewrite !to_real_plus in e'; try assumption; try (apply finite_plus; assumption).
    unfold integral. rewrite (parts_shuffle _ _ _ _ _ _ e'). cring_paths.
  Qed.

  Theorem integral_mono `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (f g : X -> R) `{!IsIntegrable mu f} `{!IsIntegrable mu g}
    (h : forall x, f x ≤ g x)
    : integral mu f ≤ integral mu g.
  Proof.
    unfold integral.
    pose proof (to_real_mono _ _ (lintegral_mono mu _ _ (fun x => of_real_le _ _ (h x)))
                  (integrable_pos mu g)).
    assert (h' : forall x, - g x ≤ - f x) by (intros x; pose proof (h x); linarith).
    pose proof (to_real_mono _ _ (lintegral_mono mu _ _ (fun x => of_real_le _ _ (h' x)))
                  (integrable_neg mu f)).
    linarith.
  Qed.

  Theorem integral_abs_le `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (f : X -> R) `{!IsIntegrable mu f}
    : Rabs (integral mu f) ≤ integral mu (fun x => Rabs (f x)).
  Proof.
    apply Rabs_le.
    - rewrite <- (integral_opp mu). refine (integral_mono mu (fun x => - Rabs (f x)) f _). intros x.
      pose proof (Rle_abs (- f x)) as p. rewrite Rabs_Ropp in p. linarith.
    - refine (integral_mono mu f (fun x => Rabs (f x)) _). intros x. exact (Rle_abs _).
  Qed.


  (** * 3. Finite sums *)

  Lemma integrable_sum_fin `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (n : nat) (h : Fin n -> X -> R)
    (hi : forall k, IsIntegrable mu (h k))
    : IsIntegrable mu (fun x => sum_fin n (fun k => h k x)).
  Proof.
    induction n as [| n IH].
    - exact (integrable_zero mu).
    - pose proof (IH (fun k => h (inl k)) (fun k => hi (inl k))). pose proof (hi (inr tt)).
      exact (integrable_plus mu _ _).
  Qed.

  Lemma integral_sum_fin `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (n : nat) (h : Fin n -> X -> R)
    (hi : forall k, IsIntegrable mu (h k))
    : integral mu (fun x => sum_fin n (fun k => h k x)) = sum_fin n (fun k => integral mu (h k)).
  Proof.
    induction n as [| n IH].
    - exact (integral_zero mu).
    - pose proof (integrable_sum_fin mu n (fun k => h (inl k)) (fun k => hi (inl k))).
      pose proof (hi (inr tt)).
      refine (integral_plus mu _ _ @ _).
      exact (ap (fun w => w + _) (IH (fun k => h (inl k)) (fun k => hi (inl k)))).
  Qed.

End Linear.
