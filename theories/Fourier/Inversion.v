(** Fourier inversion at a continuity point ([fourier_inversion_at]): if [f] and [f̂] are integrable
    and [f] is continuous at [x], then [f x = ∫ f̂(t) e^{2πixt} dt].

    Damp with [G(e_n t)], [e_n = 1/(n+1)]. As [n → ∞], the damped integral tends to the inverse
    transform by dominated convergence ([damped_cv]). By [fourier_gauss_damped] it is the smoothing
    of [f] by the Gaussian kernel, which tends to [f x] ([gauss_smooth_cv_real]).

    Original, following Mathlib's `Analysis.Fourier.Inversion`, read for the shape. Axler,
    *Measure, Integration & Real Analysis* (Springer GTM 282, 2020; author's PDF dated 12 June
    2026), 11.76, states the almost-everywhere form, which is not here.

    Contents:
    1. The damping factor
    2. The two limits
    3. Inversion

    Layer: Fourier.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.

From Quince.Analysis Require Import Sequences LimitAlgebra LimitOrder Continuity Pi Complex
  ComplexModulus.
From Quince.Measure Require Import MeasurableMap Borel MeasurableReal Integrable LebesgueBorel
  IntegralDilate DominatedConvergence ComplexIntegral.
From Quince.Fourier Require Import Transform Multiplication Gaussian GaussKernel GaussApprox.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section Inversion.

  Context `{HasTrChoice 0 nat}.

  Local Notation en n := (/ INR (S n)).

  (** * 1. The damping factor *)

  Lemma gaussian_damp_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : R) : Un_cv (fun n => gaussian (en n * t)) 1.
  Proof.
    pose proof (CV_mult _ _ _ _ Un_cv_inv_INR (Un_cv_const t)) as y.
    pose proof (CV_mult _ _ _ _ y y) as yy.
    pose proof (CV_mult _ _ _ _ (Un_cv_const pi) yy) as py.
    pose proof (CV_minus _ _ _ _ (Un_cv_const (1 : R)) py) as low.
    assert (q : 1 + - (pi * (0 * t * (0 * t))) = 1) by cring_paths.
    rewrite q in low.
    exact (Un_cv_squeeze _ _ _ 1 low (Un_cv_const 1) (fun n => gaussian_lower _)
             (fun n => gaussian_le_1 _)).
  Qed.

  (** * 2. The two limits *)

  (** Damping an integrable function changes its integral little. *)
  Lemma damped_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : R -> R) `{!IsIntegrable lebesgue k}
    : Un_cv (fun n => integral lebesgue (fun t => k t * gaussian (en n * t)))
        (integral lebesgue k).
  Proof.
    pose proof (integrable_abs lebesgue k) as ia.
    assert (mm : forall n, IsMeasurableMap (fun t => k t * gaussian (en n * t))).
    { intros n.
      pose proof (integrable_measurable lebesgue (f := k)) as mk.
      pose proof (integrable_dilate (en n) (Rlt_neq _ (Rinv_pos _ (INR_S_pos n))) gaussian) as i.
      pose proof (integrable_measurable lebesgue (f := fun t => gaussian (en n * t))) as mg.
      exact (measurable_real_mult k (fun t => gaussian (en n * t))). }
    assert (ce : forall t, Un_cv (fun n => k t * gaussian (en n * t)) (k t)).
    { intros t.
      pose proof (CV_mult _ _ _ _ (Un_cv_const (k t)) (gaussian_damp_cv t)) as c.
      assert (q : k t * 1 = k t) by cring_paths.
      rewrite q in c. exact c. }
    refine (dominated_convergence lebesgue _ mm k ce (fun t => Rabs (k t)) _).
    intros n t.
    rewrite Rabs_mult, (Rabs_pos_eq _ (Rlt_le_incl _ _ (gaussian_pos _))).
    pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos (k t)) (gaussian_le_1 (en n * t))) as l.
    assert (q : Rabs (k t) * 1 = Rabs (k t)) by cring_paths.
    rewrite q in l. exact l.
  Qed.

  (** The inverse transform's integrand is integrable. *)
  Global Instance cintegrable_inverse_integrand `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : R -> C) `{!IsCIntegrable lebesgue g} (x : R)
    : IsCIntegrable lebesgue (fun t => g t * Cconj (fourier_char t x)).
  Proof.
    pose proof (cintegrable_mult_bounded lebesgue g (fourier_char (- x)) 1
                  (fun t => transport (fun a => a ≤ 1) (Cmod_fourier_char _ _)^ (Rle_refl 1))) as i.
    assert (e : (fun t => g t * fourier_char (- x) t) = fun t => g t * Cconj (fourier_char t x)).
    { apply path_forall. intros t.
      rewrite (fourier_char_comm t x), Cconj_fourier_char. reflexivity. }
    exact (transport (IsCIntegrable lebesgue) e i).
  Qed.

  (** * 3. Inversion *)

  (** The smoothing of each part of [f] tends to that part of the inverse transform, at every
      [x]. *)
  Lemma smooth_cv_inverse_re `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : R -> C) `{!IsCIntegrable lebesgue f}
    `{!IsCIntegrable lebesgue (fourier_transform f)} (x : R)
    : Un_cv (fun n => integral lebesgue (fun s => Re (f s) * gauss_kernel (en n) (x - s)))
        (Re (Cintegral lebesgue (fun t => fourier_transform f t * Cconj (fourier_char t x)))).
  Proof.
    pose (k := fun t => fourier_transform f t * Cconj (fourier_char t x)).
    assert (ik : IsCIntegrable lebesgue k) by exact (cintegrable_inverse_integrand _ x).
    pose proof (damped_cv (fun t => Re (k t))) as h.
    refine (transport (fun u => Un_cv u _) _ h).
    apply path_forall; intros n.
    refine (_ @ ap Re (fourier_gauss_damped f (en n) x (Rinv_pos _ (INR_S_pos n)))
            @ gauss_smooth_re f (en n) x).
    unfold Cintegral. cbn [Re]. apply ap, path_forall. intros t. unfold k.
    assert (e : fourier_transform f t * C_of_R (gaussian (en n * t)) * Cconj (fourier_char t x)
                = fourier_transform f t * Cconj (fourier_char t x)
                  * C_of_R (gaussian (en n * t))) by cring_paths.
    rewrite e. exact (Re_mult_real_r _ _)^.
  Qed.

  Lemma smooth_cv_inverse_im `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : R -> C) `{!IsCIntegrable lebesgue f}
    `{!IsCIntegrable lebesgue (fourier_transform f)} (x : R)
    : Un_cv (fun n => integral lebesgue (fun s => Im (f s) * gauss_kernel (en n) (x - s)))
        (Im (Cintegral lebesgue (fun t => fourier_transform f t * Cconj (fourier_char t x)))).
  Proof.
    pose (k := fun t => fourier_transform f t * Cconj (fourier_char t x)).
    assert (ik : IsCIntegrable lebesgue k) by exact (cintegrable_inverse_integrand _ x).
    pose proof (damped_cv (fun t => Im (k t))) as h.
    refine (transport (fun u => Un_cv u _) _ h).
    apply path_forall; intros n.
    refine (_ @ ap Im (fourier_gauss_damped f (en n) x (Rinv_pos _ (INR_S_pos n)))
            @ gauss_smooth_im f (en n) x).
    unfold Cintegral. cbn [Im]. apply ap, path_forall. intros t. unfold k.
    assert (e : fourier_transform f t * C_of_R (gaussian (en n * t)) * Cconj (fourier_char t x)
                = fourier_transform f t * Cconj (fourier_char t x)
                  * C_of_R (gaussian (en n * t))) by cring_paths.
    rewrite e. exact (Im_mult_real_r _ _)^.
  Qed.

  Theorem fourier_inversion_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : R -> C) `{!IsCIntegrable lebesgue f}
    `{!IsCIntegrable lebesgue (fourier_transform f)} (x : R)
    (hc : prod (continuity_pt (fun y => Re (f y)) x) (continuity_pt (fun y => Im (f y)) x))
    : f x = Cintegral lebesgue (fun t => fourier_transform f t * Cconj (fourier_char t x)).
  Proof.
    apply path_C.
    - exact (UL_sequence _ _ _ (gauss_smooth_cv_real (fun y => Re (f y)) x (fst hc))
               (smooth_cv_inverse_re f x)).
    - exact (UL_sequence _ _ _ (gauss_smooth_cv_real (fun y => Im (f y)) x (snd hc))
               (smooth_cv_inverse_im f x)).
  Qed.

End Inversion.
