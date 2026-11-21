(** The Gaussian kernel [K_e(x) = e⁻¹ e^{−πx²/e²}] ([gauss_kernel]), the smoothing
    [(f ∗ K_e)(x)] of an integrable [f] ([gauss_smooth]), and the identity
    [∫ f̂(t) e^{−πe²t²} e^{2πixt} dt = (f ∗ K_e)(x)] ([fourier_gauss_damped]), by the multiplication
    formula and the Gaussian's own transform.

    Original, following Axler, *Measure, Integration & Real Analysis* (Springer GTM 282, 2020;
    author's PDF dated 12 June 2026), 11.76, whose proof damps with the Poisson kernel; the
    Gaussian in its place is the route of Mathlib's `Analysis.Fourier.Inversion`, read for the
    shape.

    Contents:
    1. The Gaussian's bounds
    2. The kernel
    3. The smoothing, and the change of variables
    4. The damped integral
    5. Examples

    Layer: Fourier.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Notations Projective CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Pi Complex ComplexModulus.
From Quince.Measure Require Import MeasurableMap Borel MeasurableReal Integrable IntegralLinear
  LpIntegrable LebesgueBorel IntegralTranslate IntegralDilate ComplexIntegral.
From Quince.Fourier Require Import Transform Multiplication Gaussian.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Definition gauss_kernel `{lem : ExcludedMiddle} `{ua : Univalence}
    (e x : R) : R := / e * gaussian (x / e).

Section GaussKernel.

  Context `{HasTrChoice 0 nat}.

  (** * 1. The Gaussian's bounds *)

  Lemma gaussian_pos `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : 0 < gaussian x.
  Proof. exact (exp_pos _). Qed.

  Lemma gaussian_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : 0 ≤ gaussian x.
  Proof. exact (Rlt_le_incl _ _ (gaussian_pos x)). Qed.

  Local Lemma pi_mult_sq_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) : 0 ≤ pi * (x * x).
  Proof. exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ pi_pos) (Rle_0_sqr x)). Qed.

  Lemma gaussian_le_1 `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : gaussian x ≤ 1.
  Proof.
    unfold gaussian.
    rewrite <- exp_0. apply exp_le.
    pose proof (pi_mult_sq_nonneg x). linarith.
  Qed.

  Lemma gaussian_even `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) : gaussian (- x) = gaussian x.
  Proof.
    unfold gaussian. apply ap.
    assert (e : - x * - x = x * x) by cring_paths.
    rewrite e. reflexivity.
  Qed.

  Lemma gaussian_lower `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) : 1 - pi * (x * x) ≤ gaussian x.
  Proof. exact (one_minus_le_exp _). Qed.

  Lemma gaussian_mult_sq_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) : pi * (x * x) * gaussian x ≤ 1.
  Proof. exact (mul_exp_neg_le_one _). Qed.

  Global Instance measurable_gaussian `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsMeasurableMap gaussian
    := integrable_measurable lebesgue.

  (** * 2. The kernel *)

  Lemma gauss_kernel_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      (e x : R) (he : 0 < e) : 0 < gauss_kernel e x.
  Proof. exact (Rmult_lt_0_compat _ _ (Rinv_pos _ he) (gaussian_pos _)). Qed.

  Lemma gauss_kernel_even `{lem : ExcludedMiddle} `{ua : Univalence}
      (e x : R) : gauss_kernel e (- x) = gauss_kernel e x.
  Proof.
    unfold gauss_kernel. apply ap.
    assert (q : - x / e = - (x / e)) by cring_paths.
    rewrite q. exact (gaussian_even _).
  Qed.

  (** Away from [0], the kernel is small for small [e]. *)
  Lemma gauss_kernel_tail `{lem : ExcludedMiddle} `{ua : Univalence}
      (e d u : R) (he : 0 < e) (hd : 0 < d) (hu : d ≤ Rabs u)
    : gauss_kernel e u ≤ e / (pi * (d * d)).
  Proof.
    set (y := u / e).
    assert (ne := Rlt_neq _ he).
    assert (hA : 0 < pi * (d * d))
      by exact (Rmult_lt_0_compat _ _ pi_pos (Rmult_lt_0_compat _ _ hd hd)).
    assert (hG := gaussian_pos y).
    assert (sq : d * d ≤ u * u).
    { rewrite <- (Rabs_square u).
      exact (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hd) hu)
               (Rmult_le_compat_r _ _ _ (Rabs_pos _) hu)). }
    assert (k : pi * (u * u) * gaussian y ≤ e * e).
    { pose proof (Rmult_le_compat_l _ _ _ (Rle_0_sqr e) (gaussian_mult_sq_le y)) as m.
      assert (q : e * e * (pi * (y * y) * gaussian y) = pi * (u * u) * gaussian y).
      { unfold y. generalize (gaussian (u / e)); intro g. cfield_paths. exact ne. }
      rewrite q in m. assert (i1 : e * e * 1 = e * e) by cring_paths. rewrite i1 in m. exact m. }
    assert (k' : pi * (d * d) * gaussian y ≤ e * e).
    { refine (Rle_trans _ _ _ _ k).
      exact (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hG)
               (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ pi_pos) sq)). }
    pose proof (Rmult_le_compat_l _ _ _
                  (Rlt_le_incl _ _ (Rinv_pos _ (Rmult_lt_0_compat _ _ he hA))) k') as m.
    unfold gauss_kernel. change (/ e * gaussian y ≤ e / (pi * (d * d))).
    generalize dependent (gaussian y); intros g _ _ _ m.
    assert (nA := Rlt_neq _ hA).
    assert (a : / (e * (pi * (d * d))) * (pi * (d * d) * g) = / e * g)
      by (generalize (pi * (d * d)) nA; intros A nA'; cfield_paths; split; assumption).
    assert (b : / (e * (pi * (d * d))) * (e * e) = e / (pi * (d * d)))
      by (generalize (pi * (d * d)) nA; intros A nA'; cfield_paths; split; assumption).
    rewrite a, b in m. exact m.
  Qed.

  Lemma integrable_gauss_kernel `{lem : ExcludedMiddle} `{ua : Univalence}
      (e : R) (he : 0 < e) : IsIntegrable lebesgue (gauss_kernel e).
  Proof.
    assert (ne : / e <> 0) by exact (Rlt_neq _ (Rinv_pos _ he)).
    pose proof (integrable_dilate (/ e) ne gaussian) as i.
    pose proof (integrable_scal lebesgue (/ e) (fun x => gaussian (/ e * x))) as j.
    refine (integrable_ext lebesgue _ _ _).
    intros x. unfold gauss_kernel.
    assert (q : x / e = / e * x) by cring_paths.
    rewrite q. reflexivity.
  Qed.

  Lemma measurable_gauss_kernel `{lem : ExcludedMiddle} `{ua : Univalence}
      (e : R) (he : 0 < e) : IsMeasurableMap (gauss_kernel e).
  Proof.
    pose proof (integrable_gauss_kernel e he).
    exact (integrable_measurable lebesgue).
  Qed.

  Lemma integral_gauss_kernel `{lem : ExcludedMiddle} `{ua : Univalence}
      (e : R) (he : 0 < e) : integral lebesgue (gauss_kernel e) = 1.
  Proof.
    assert (ne : / e <> 0) by exact (Rlt_neq _ (Rinv_pos _ he)).
    assert (q : gauss_kernel e = fun x => / e * gaussian (/ e * x)).
    { apply path_forall. intros x. unfold gauss_kernel.
      assert (q' : x / e = / e * x) by cring_paths.
      rewrite q'. reflexivity. }
    pose proof (integrable_dilate (/ e) ne gaussian) as i.
    pose proof (integrable_measurable lebesgue (f := fun x => gaussian (/ e * x))) as mi.
    rewrite q, (integral_scal lebesgue (/ e) _).
    rewrite (integral_dilate (/ e) ne gaussian), integral_gaussian.
    rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ (Rinv_pos _ he))).
    pose proof (Rlt_neq _ (Rinv_pos _ he)) as na.
    clear -na. generalize dependent (/ e). intros a na. cfield_paths. exact na.
  Qed.

  (** * 3. The smoothing, and the change of variables *)

  Definition gauss_smooth `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> C) (e x : R) : C
    := Cintegral lebesgue (fun s => f s * C_of_R (gauss_kernel e (x - s))).

  Lemma Re_mult_real_r `{lem : ExcludedMiddle} `{ua : Univalence}
      (z : C) (a : R) : Re (z * C_of_R a) = Re z * a.
  Proof. cbn. cring_paths. Qed.

  Lemma Im_mult_real_r `{lem : ExcludedMiddle} `{ua : Univalence}
      (z : C) (a : R) : Im (z * C_of_R a) = Im z * a.
  Proof. cbn. cring_paths. Qed.

  Lemma gauss_smooth_re `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> C) (e x : R)
    : Re (gauss_smooth f e x) = integral lebesgue (fun s => Re (f s) * gauss_kernel e (x - s)).
  Proof.
    unfold gauss_smooth, Cintegral. cbn [Re].
    apply ap, path_forall. intros s. exact (Re_mult_real_r _ _).
  Qed.

  Lemma gauss_smooth_im `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> C) (e x : R)
    : Im (gauss_smooth f e x) = integral lebesgue (fun s => Im (f s) * gauss_kernel e (x - s)).
  Proof.
    unfold gauss_smooth, Cintegral. cbn [Im].
    apply ap, path_forall. intros s. exact (Im_mult_real_r _ _).
  Qed.

  (** [∫ w(s) K_e(x − s) ds = ∫ w(x − e u) G(u) du]. *)
  Theorem integral_kernel_shift `{lem : ExcludedMiddle} `{ua : Univalence}
      (w : R -> R) `{!IsMeasurableMap w} (e x : R) (he : 0 < e)
    : integral lebesgue (fun s => w s * gauss_kernel e (x - s))
      = integral lebesgue (fun u => w (x - e * u) * gaussian u).
  Proof.
    pose proof (integrable_gauss_kernel e he) as iK.
    pose proof (integrable_translate x (gauss_kernel e)) as iT.
    pose proof (integrable_measurable lebesgue (f := fun s => gauss_kernel e (s - x))) as mT.
    pose proof (measurable_real_mult w (fun s => gauss_kernel e (s - x))) as mZ.
    pose (Z := fun s => w s * gauss_kernel e (s - x)).
    assert (eZ : (fun s => w s * gauss_kernel e (x - s)) = Z).
    { apply path_forall. intros s. unfold Z. apply ap.
      assert (q : x - s = - (s - x)) by cring_paths.
      rewrite q. exact (gauss_kernel_even _ _). }
    rewrite eZ.
    pose proof (measurable_compose (fun v => v - - x) Z) as m1.
    pose proof (measurable_compose (fun v => - v) (fun v => Z (v - - x))) as m2.
    pose (W := fun v => Z (x - v)).
    assert (eW : W = fun v => Z (- v - - x)).
    { apply path_forall. intros v. unfold W. apply ap. cring_paths. }
    assert (mW : IsMeasurableMap W) by (rewrite eW; exact m2).
    assert (s1 : integral lebesgue Z = integral lebesgue W).
    { rewrite eW, (integral_reflect (fun v => Z (v - - x))), (integral_translate (- x) Z).
      reflexivity. }
    rewrite s1.
    pose proof (Rlt_neq _ he) as ne.
    pose proof (measurable_compose (fun u => e * u) W) as m3.
    assert (eG : (fun u => w (x - e * u) * gaussian u) = fun u => e * W (e * u)).
    { apply path_forall. intros u. unfold W, Z, gauss_kernel.
      assert (q1 : x - e * u - x = - (e * u)) by cring_paths.
      assert (q2 : - (e * u) / e = - u) by (cfield_paths; exact ne).
      rewrite q1, q2, gaussian_even.
      generalize (w (x - e * u)) (gaussian u); intros a g. cfield_paths. exact ne. }
    rewrite eG, (integral_scal lebesgue e _), (integral_dilate e (Rlt_neq _ he) W).
    rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ he)).
    generalize (integral lebesgue W); intro I. cfield_paths. exact ne.
  Qed.

  (** * 4. The damped integral *)

  Theorem fourier_gauss_damped `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : R -> C) `{!IsCIntegrable lebesgue f} (e x : R) (he : 0 < e)
    : Cintegral lebesgue
        (fun t => fourier_transform f t * C_of_R (gaussian (e * t)) * Cconj (fourier_char t x))
      = gauss_smooth f e x.
  Proof.
    assert (ne : e <> 0) by exact (Rlt_neq _ he).
    pose proof (cintegrable_of_R lebesgue gaussian) as iG.
    pose proof (cintegrable_dilate e ne (fun y => C_of_R (gaussian y))) as iD.
    pose proof (cintegrable_mult_bounded lebesgue (fun t => C_of_R (gaussian (e * t)))
                  (fourier_char (- x)) 1
                  (fun t => transport (fun a => a ≤ 1) (Cmod_fourier_char _ _)^
                              (Rle_refl 1))) as iM.
    pose (g := fun t => Cconj (fourier_char x t) * C_of_R (gaussian (e * t))).
    assert (eg : (fun t => C_of_R (gaussian (e * t)) * fourier_char (- x) t) = g).
    { apply path_forall. intros t. unfold g.
      rewrite Cconj_fourier_char. cring_paths. }
    assert (ig : IsCIntegrable lebesgue g) by (rewrite <- eg; exact iM).
    assert (hat : forall s, fourier_transform g s = C_of_R (gauss_kernel e (x - s))).
    { intros s. unfold g.
      rewrite (fourier_modulate (fun t => C_of_R (gaussian (e * t))) x s).
      rewrite (fourier_dilate (fun y => C_of_R (gaussian y)) e (s - x) ne).
      rewrite fourier_gaussian, (Rabs_pos_eq _ (Rlt_le_incl _ _ he)).
      unfold gauss_kernel.
      assert (q : (x - s) / e = - ((s - x) / e)) by cring_paths.
      rewrite q, gaussian_even. apply path_C; cbn; cring_paths. }
    refine (_ @ fourier_multiplication f g @ _).
    - apply ap, path_forall. intros t. unfold g.
      rewrite (fourier_char_comm t x). cring_paths.
    - unfold gauss_smooth. apply ap, path_forall. intros s. rewrite hat. reflexivity.
  Qed.

  (** * 5. Examples *)

  Example gauss_smooth_at `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> C) (e x : R)
    : gauss_smooth f e x = Cintegral lebesgue (fun s => f s * C_of_R (gauss_kernel e (x - s)))
    := idpath.

End GaussKernel.

Example gauss_kernel_1_0 `{lem : ExcludedMiddle} `{ua : Univalence}
    : gauss_kernel 1 0 = / 1 * gaussian (0 / 1) := idpath.
