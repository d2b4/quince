(** The Gaussian kernel as an approximate identity in [L¹]: with [e_n = 1/(n+1)], [h ∗ K_{e_n} → h]
    in [L¹] ([gauss_approx_l1_real]), and the same for complex [f] ([gauss_approx_l1]).

    Tonelli gives [‖h ∗ K_e − h‖₁ ≤ ∫ G(u) ‖h(· − e u) − h‖₁ du], which tends to [0] by continuity
    of translation ([lp_translate_small]) and dominated convergence ([plane_iterated_cv]). This is
    the argument of Axler's 11.74, with the Gaussian in place of the Poisson kernel. The steps on
    the plane that name no kernel are in [Measure/ShearedPlane] and [Measure/ShearedPlaneLimit].

    Most lemmas here take their own [HasTrChoice] binder, and some proofs pass [integrable_lift],
    [choice_relevel] and [integral_relevel] explicitly. These repeat a fact at another universe
    level: the steps through Fubini and through translation want [h], choice and the inner integral
    at levels that one binder cannot give (pitfalls.md, Universes).

    Original, following Axler, *Measure, Integration & Real Analysis* (Springer GTM 282, 2020;
    author's PDF dated 12 June 2026), 11.74.

    Contents:
    1. The limit in [L¹]
    2. Complex functions

    Layer: Fourier.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs AbsTriangle.
From Quince.Analysis Require Import Sequences LimitAlgebra Complex ComplexModulus.
From Quince.Measure Require Import Borel ExtendedReal ExtendedArith ExtendedSeries
  MeasurableExtended Measure Integral IntegralAdditive IntegralScaling MeasurableReal Integrable
  IntegralLinear LpIntegrable LebesgueBorel IntegralTranslate IntegralDilate DominatedConvergence
  TranslateContinuous ProductSigma ProductMeasure ProductSigmaFinite Tonelli Fubini LebesgueVec
  LinearChange ChangeOfVariables ComplexIntegral ComplexFubini ShearedPlane
  ShearedPlaneLimit.
From Quince.Fourier Require Import Gaussian GaussKernel GaussApprox.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_ennreal.
#[local] Existing Instance measurable_prod.
#[local] Existing Instance issigmaalgebra_prod.

Section GaussL1.

  Local Notation en n := (/ INR (S n)).

  Local Instance ismeasure_prod_lebesgue `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} : IsMeasure
    (prod_measure lebesgue lebesgue)
    := ismeasure_prod_measure_sf lebesgue lebesgue exhaustion_lebesgue.

  (** * 1. The limit in [L¹] *)

  (** [|(h ∗ K_e)(x) − h x| ≤ ∫ |h(x − e u) − h x| G(u) du]. *)
  Lemma smooth_section_le `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (h : R -> R) `{!IsIntegrable lebesgue h} (e x : R)
    (he : 0 < e)
    : Rabs (integral lebesgue (fun s => h s * gauss_kernel e (x - s)) - h x)
      ≤ integral lebesgue (fun u => Rabs (h (x - e * u) * gaussian u - h x * gaussian u)).
  Proof.
    pose proof (integrable_measurable lebesgue (f := h)) as mh.
    pose proof (integrable_shift h e x he) as i1.
    pose proof (integrable_scal lebesgue (h x) gaussian) as i2.
    pose proof (integrable_opp lebesgue (fun u => h x * gaussian u)) as i3.
    pose proof (integrable_plus lebesgue (fun u => h (x - e * u) * gaussian u)
                  (fun u => - (h x * gaussian u))) as i4.
    rewrite (integral_kernel_shift h e x he).
    assert (q : h x = integral lebesgue (fun u => h x * gaussian u)).
    { rewrite (integral_scal lebesgue (h x) gaussian), integral_gaussian. cring_paths. }
    assert (E : integral lebesgue (fun u => h (x - e * u) * gaussian u) - h x
                = integral lebesgue (fun u => h (x - e * u) * gaussian u + - (h x * gaussian u))).
    { rewrite (integral_minus lebesgue (fun u => h (x - e * u) * gaussian u)
                 (fun u => h x * gaussian u)), <- q.
      reflexivity. }
    rewrite E.
    exact (integral_abs_le lebesgue _).
  Qed.

  Lemma integrable_smooth_real `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (h : R -> R) `{!IsIntegrable lebesgue h} (e : R)
    (he : 0 < e)
    : IsIntegrable lebesgue (fun x => integral lebesgue (fun s => h s * gauss_kernel e (x - s))).
  Proof.
    pose proof (integrable_sheared_gen h gaussian gaussian_nonneg e) as iF.
    pose proof (fubini_integrable_l lebesgue lebesgue exhaustion_lebesgue _
                  (IsIntegrable0 := iF)) as il.
    pose proof (integrable_measurable lebesgue (f := h)) as mh.
    exact (integrable_ext lebesgue _ _ (fun x => (integral_kernel_shift h e x he)^)
             (IsIntegrable0 := il)).
  Qed.

  Lemma integrable_smooth_abs `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (h : R -> R) `{!IsIntegrable lebesgue h} (e : R)
    (he : 0 < e)
    : IsIntegrable lebesgue
        (fun x => Rabs (integral lebesgue (fun s => h s * gauss_kernel e (x - s)) - h x)).
  Proof.
    pose proof (integrable_smooth_real h e he  ) as i1.
    pose proof (integrable_opp lebesgue h (IsIntegrable0 := integrable_lift h IsIntegrable0
      (HasTrChoice0 := choice_relevel (ch := HasTrChoice0)))) as i2.
    pose proof (integrable_plus lebesgue
                  (fun x => integral lebesgue (fun s => h s * gauss_kernel e (x - s)))
                  (fun x => - h x) (IsIntegrable0 := i1) (IsIntegrable1 := i2)) as i3.
    exact (integrable_abs lebesgue _ (IsIntegrable0 := i3)).
  Qed.

  (** The pointwise bound, integrated in [x], is the iterated integral with [x] inside. *)
  Local Lemma smooth_l1_le `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (h : R -> R) `{!IsIntegrable lebesgue h} (e : R)
    (he : 0 < e)
    : integral lebesgue
        (fun x => Rabs (integral lebesgue (fun s => h s * gauss_kernel e (x - s)) - h x))
      ≤ integral lebesgue (fun x => integral lebesgue
          (fun u => Rabs (h (x - e * u) * gaussian u - h x * gaussian u))).
  Proof.
    pose proof (integrable_smooth_abs h e he) as i4.
    pose proof (integrable_plane_diff h gaussian gaussian_nonneg e ) as ip.
    pose proof (fubini_integrable_l lebesgue lebesgue exhaustion_lebesgue _
                  (IsIntegrable0 := ip)) as il.
    exact (integral_mono lebesgue _ _ (fun x => smooth_section_le h e x he )
             (IsIntegrable0 := i4) (IsIntegrable1 := il)).
  Qed.

  (** The two iterated integrals of the difference agree. *)
  Local Lemma plane_swap `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (h : R -> R) `{!IsIntegrable lebesgue h} (e : R)
    : integral lebesgue (fun x => integral lebesgue
        (fun u => Rabs (h (x - e * u) * gaussian u - h x * gaussian u)))
      = integral lebesgue (fun u => integral lebesgue
        (fun x => Rabs (h (x - e * u) * gaussian u - h x * gaussian u))).
  Proof.
    pose proof (integrable_plane_diff h gaussian gaussian_nonneg e) as ip.
    exact (fubini_l lebesgue lebesgue exhaustion_lebesgue _ (IsIntegrable0 := ip)
           @ (fubini_r lebesgue exhaustion_lebesgue lebesgue exhaustion_lebesgue _
                (IsIntegrable0 := ip))^).
  Qed.

  (** [h ∗ K_{e_n} → h] in [L¹]. *)
  Theorem gauss_approx_l1_real `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (h : R -> R) `{!IsIntegrable lebesgue h}
    : Un_cv (fun n => integral lebesgue
               (fun x => Rabs (integral lebesgue (fun s => h s * gauss_kernel (en n)
                 (x - s)) - h x)))
        0.
  Proof.
    refine (cv_abs_le _ _ (fun n => _) (plane_iterated_cv h gaussian gaussian_nonneg )).
    pose proof (Rinv_pos _ (INR_S_pos n)) as pe.
    rewrite (Rabs_pos_eq _ (integral_nonneg lebesgue _ (fun x => Rabs_pos _))).
    rewrite <- (plane_swap h (en n) ).
    exact (smooth_l1_le h (en n) pe ).
  Qed.

  (** * 2. Complex functions *)

  Local Lemma cintegrable_smooth_diff `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (f : R -> C) `{!IsCIntegrable lebesgue f}
    (e : R) (he : 0 < e)
    : IsCIntegrable lebesgue (fun x => gauss_smooth f e x - f x).
  Proof.
    pose (CH := choice_relevel (ch := HasTrChoice0)).
    split.
    - pose proof (integrable_smooth_real (fun y => Re (f y)) e he) as i1.
      pose proof (integrable_opp lebesgue (fun y => Re (f y))
                    (IsIntegrable0 := integrable_lift _ (cintegrable_re lebesgue)
                       (HasTrChoice0 := CH))) as i2.
      pose proof (integrable_plus lebesgue _ _ (IsIntegrable0 := i1) (IsIntegrable1 := i2)) as i3.
      refine (integrable_ext lebesgue _ _ (fun x => _) (IsIntegrable0 := i3)).
      exact (ap (fun z => z + - Re (f x)) (gauss_smooth_re f e x)^).
    - pose proof (integrable_smooth_real (fun y => Im (f y)) e he) as i1.
      pose proof (integrable_opp lebesgue (fun y => Im (f y))
                    (IsIntegrable0 := integrable_lift _ (cintegrable_im lebesgue)
                       (HasTrChoice0 := CH))) as i2.
      pose proof (integrable_plus lebesgue _ _ (IsIntegrable0 := i1) (IsIntegrable1 := i2)) as i3.
      refine (integrable_ext lebesgue _ _ (fun x => _) (IsIntegrable0 := i3)).
      exact (ap (fun z => z + - Im (f x)) (gauss_smooth_im f e x)^).
  Qed.

  (** [f ∗ K_{e_n} → f] in [L¹]. *)
  Theorem gauss_approx_l1 `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (f : R -> C) `{!IsCIntegrable lebesgue f}
    : Un_cv (fun n => integral lebesgue (fun x => Cmod (gauss_smooth f (en n) x - f x))) 0.
  Proof.
    pose proof (gauss_approx_l1_real (fun y => Re (f y))) as cr.
    pose proof (gauss_approx_l1_real (fun y => Im (f y))) as ci.
    pose proof (CV_plus _ _ _ _ cr ci) as c.
    assert (q : (0 : R) + 0 = 0) by cring_paths.
    rewrite q in c.
    refine (cv_abs_le _ _ (fun n => _) c).
    pose proof (Rinv_pos _ (INR_S_pos n)) as pe.
    pose proof (cintegrable_smooth_diff f (en n) pe) as iP.
    pose proof (integrable_Cmod lebesgue (fun x => gauss_smooth f (en n) x - f x)) as iM.
    pose proof (integrable_smooth_abs (fun y => Re (f y)) (en n) pe) as ir.
    pose proof (integrable_smooth_abs (fun y => Im (f y)) (en n) pe) as ii.
    rewrite (Rabs_pos_eq _ (integral_nonneg lebesgue _ (fun x => Cmod_nonneg _))).
    rewrite <- (integral_plus lebesgue _ _ (IsIntegrable0 := ir) (IsIntegrable1 := ii)).
    pose proof (integrable_plus lebesgue _ _ (IsIntegrable0 := ir) (IsIntegrable1 := ii)) as isum.
    refine (integral_mono lebesgue _ _ (fun x => _)).
    refine (Rle_trans _ _ _ (Cmod_le_parts _) _).
    change (Rabs (Re (gauss_smooth f (en n) x) + - Re (f x))
            + Rabs (Im (gauss_smooth f (en n) x) + - Im (f x))
            ≤ Rabs (integral lebesgue (fun s => Re (f s) * gauss_kernel (en n) (x - s)) - Re (f x))
              + Rabs (integral lebesgue (fun s => Im (f s) * gauss_kernel (en n) (x - s)) - Im
                (f x))).
    rewrite gauss_smooth_re, gauss_smooth_im. exact (Rle_refl _).
  Qed.

End GaussL1.
