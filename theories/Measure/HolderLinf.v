(** Hölder's inequality for the exponents [1] and [∞]. The real
    integral is monotone along almost-everywhere inequalities, since the
    integrals of the positive and negative parts are; and a measurable
    function dominated almost everywhere by an integrable one is
    integrable. As [|f g| ≤ ‖g‖∞ |f|] almost everywhere, the product of
    an integrable [f] and an [L∞] function [g] is integrable, with
    [∫ |f g| ≤ ‖f‖₁ ‖g‖∞].

    Original; Folland, *Real Analysis*, Theorem 6.8 (a), for the
    statement, and Proposition 2.16 for monotonicity almost everywhere.

    Contents:
    1. Monotonicity and domination almost everywhere
    2. Hölder's inequality for [1] and [∞]

    Layer: Measure.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal ExtendedSeries Measure MeasurableReal Integral IntegralScaling Integrable IntegralLinear LpIntegrable
  AlmostEverywhere EssentialSup LinfIntegrable.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section HolderLinf.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal).

  (** * 1. Monotonicity and domination almost everywhere *)

  Theorem integral_mono_ae `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
      (f g : X -> R) `{!IsIntegrable mu f} `{!IsIntegrable mu g}
    (h : ae mu (fun x => f x ≤ g x))
    : integral mu f ≤ integral mu g.
  Proof.
    unfold integral.
    pose proof (to_real_mono _ _ (lintegral_ae_le mu (fun x => of_real (f x)) (fun x => of_real (g x))
                                    (ae_mono mu _ _ (fun x l => of_real_le _ _ l) h))
                  (integrable_pos mu g)) as K1.
    pose proof (to_real_mono _ _ (lintegral_ae_le mu (fun x => of_real (- g x))
                                    (fun x => of_real (- f x))
                                    (ae_mono mu _ _ (fun x l => of_real_le _ _
                                                                  (Ropp_le_contravar _ _ l)) h))
                  (integrable_neg mu f)) as K2.
    linarith.
  Qed.

  Lemma integrable_dominated_ae `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu}
      (f g : X -> R) `{!IsMeasurableMap f} `{!IsIntegrable mu g}
    (h : ae mu (fun x => Rabs (f x) ≤ Rabs (g x)))
    : IsIntegrable mu f.
  Proof.
    split; [exact _ |].
    refine (finite_le _ _ (lintegral_ae_le mu _ _ (ae_mono mu _ _ (fun x l => of_real_le _ _ l) h)) _).
    apply integrable_finite. exact _.
  Qed.

  Example integral_mono_ae_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu}
      : integral mu (fun _ : X => 0) ≤ integral mu (fun _ : X => 0).
  Proof. exact (integral_mono_ae _ _ (ae_of_all mu _ (fun x => Rle_refl 0))). Qed.

  (** * 2. Hölder's inequality for [1] and [∞] *)

  Lemma holder_one_inf_pointwise `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (f g : X -> R) `{!IsLinf mu g}
    : ae mu (fun x => Rabs (f x * g x) ≤ linf_norm mu g * Rabs (f x)).
  Proof.
    refine (ae_mono mu _ _ _ (linf_ae mu g)). intros x l.
    rewrite Rabs_mult.
    refine (Rle_rewrite_r _ (Rmult_le_compat_l _ _ _ (Rabs_pos (f x)) l)). cring_paths.
  Qed.

  Theorem integrable_mult_linf `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (f g : X -> R) `{!IsIntegrable mu f} `{!IsLinf mu g}
      : IsIntegrable mu (fun x => f x * g x).
  Proof.
    refine (integrable_dominated_ae _ (fun x => linf_norm mu g * Rabs (f x)) _).
    refine (ae_mono mu _ _ _ (holder_one_inf_pointwise f g)). intros x l.
    rewrite (Rabs_pos_eq (linf_norm mu g * _)).
    - refine (Rle_trans _ _ _ (Rle_abs _) _). rewrite Rabs_Rabsolu. exact l.
    - exact (Rmult_le_pos _ _ (linf_norm_nonneg mu g) (Rabs_pos _)).
  Qed.

  Local Existing Instance integrable_mult_linf.

  Theorem holder_one_inf `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (f g : X -> R) `{!IsIntegrable mu f} `{!IsLinf mu g}
    : integral mu (fun x => Rabs (f x * g x)) ≤ lp_norm mu 1 f * linf_norm mu g.
  Proof.
    rewrite (lp_norm_one mu f).
    refine (Rle_rewrite_r _ (integral_mono_ae _ (fun x => linf_norm mu g * Rabs (f x))
                               (holder_one_inf_pointwise f g))).
    rewrite (integral_scal mu _ _). cring_paths.
  Qed.

End HolderLinf.
