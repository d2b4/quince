(** The Gaussian kernel as an approximate identity: with [e_n = 1/(n+1)], [(h ∗ K_{e_n})(x) → h x]
    at a continuity point [x] of an integrable [h] ([gauss_smooth_cv_real]).

    Split [h = h₁ + h₂], with [h₁] the part near [x]. Since [h₁] is bounded,
    [∫ h₁(x − e u) G(u) du → h x] by dominated convergence ([bounded_near_cv]), and [K_e] is at most
    [e / (π d²)] on the support of [h₂] ([vanishing_near_cv]).

    Original, following Mathlib's `Analysis.Fourier.Inversion`, read for the shape: its form holds
    at every continuity point; Axler's 11.74 is the [L¹] form, with the Poisson kernel.

    Contents:
    1. The kernel against an integrable function
    2. The limit at a continuity point

    Layer: Fourier.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Dist MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitAlgebra LimitOrder Continuity Pi.
From Quince.Measure Require Import MeasurableMap Borel MeasurableReal Integrable IntegralLinear
  LpIntegrable LebesgueBorel LebesgueIntervals IntegralTranslate IntegralDilate IndicatorReal
  IntegrableSets DominatedConvergence.
From Quince.Fourier Require Import Gaussian GaussKernel.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section GaussApprox.

  Context `{HasTrChoice 0 nat}.

  Local Notation en n := (/ INR (S n)).

  Local Lemma en_pos `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) : 0 < en n.
  Proof. exact (Rinv_pos _ (INR_S_pos n)). Qed.

  (** * 1. The kernel against an integrable function *)

  Lemma gauss_kernel_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (e x : R) (he : 0 < e) : gauss_kernel e x ≤ / e.
  Proof.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ he))
                  (gaussian_le_1 (x / e))) as m.
    assert (i1 : / e * 1 = / e) by cring_paths.
    rewrite i1 in m. exact m.
  Qed.

  Lemma measurable_kernel_at `{lem : ExcludedMiddle} `{ua : Univalence} (e x : R) (he : 0 < e)
    : IsMeasurableMap (fun s => gauss_kernel e (x - s)).
  Proof.
    pose proof (measurable_gauss_kernel e he).
    pose proof (measurable_real_plus (fun _ : R => x) (fun s : R => - s)) as m.
    exact (measurable_compose (fun s => x - s) (gauss_kernel e)).
  Qed.

  Lemma integrable_mult_kernel `{lem : ExcludedMiddle} `{ua : Univalence}
      (w : R -> R) `{!IsIntegrable lebesgue w} (e x : R) (he : 0 < e)
    : IsIntegrable lebesgue (fun s => w s * gauss_kernel e (x - s)).
  Proof.
    pose proof (integrable_measurable lebesgue (f := w)) as mw.
    pose proof (measurable_kernel_at e x he).
    pose proof (measurable_real_mult w (fun s => gauss_kernel e (x - s))) as mp.
    pose proof (integrable_scal lebesgue (/ e) w) as ib.
    refine (integrable_dominated lebesgue _ (fun s => / e * w s) _).
    intros s.
    change (Rabs (w s * gauss_kernel e (x - s)) ≤ Rabs (/ e * w s)).
    rewrite (Rabs_mult (w s)), (Rabs_mult (/ e)).
    rewrite (Rabs_pos_eq (gauss_kernel e (x - s)) (Rlt_le_incl _ _ (gauss_kernel_pos e _ he))).
    rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ (Rinv_pos _ he))), (Rmult_comm (/ e)).
    exact (Rmult_le_compat_l _ _ _ (Rabs_pos _) (gauss_kernel_le e _ he)).
  Qed.

  (** * 2. The limit at a continuity point *)

  Lemma cv_abs_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (u v : nat -> R) (hb : forall n, Rabs (u n) ≤ v n) (hv : Un_cv v 0)
    : Un_cv u 0.
  Proof.
    intros eps pe. pose proof (hv eps pe) as t. strip_truncations. destruct t as [N t].
    refine (tr (N; fun n p => _)). pose proof (t n p) as tn. unfold Rdist in *.
    assert (q : forall a : R, a - 0 = a) by (intros a; cring_paths).
    rewrite q in *.
    exact (Rle_lt_trans _ _ _ (hb n) (Rle_lt_trans _ _ _ (Rle_abs _) tn)).
  Qed.

  (** A bounded [w] with limit [l] at [x]: its average against the rescaled Gaussian tends to
      [l]. *)
  Lemma bounded_near_cv `{lem : ExcludedMiddle} `{ua : Univalence} (w : R -> R) (x l C : R)
    (mm : forall n, IsMeasurableMap (fun u => w (x - en n * u) * gaussian u))
    (hC : forall y, Rabs (w y) ≤ C)
    (hw : forall eps, 0 < eps
          -> merely {d : R & ((0 < d) * (forall y, Rdist y x < d -> Rdist (w y) l < eps))%type})
    : Un_cv (fun n => integral lebesgue (fun u => w (x - en n * u) * gaussian u)) l.
  Proof.
    assert (cw : forall u, Un_cv (fun n => w (x - en n * u)) l).
    { intros u eps pe. pose proof (hw eps pe) as k. strip_truncations. destruct k as [d [pd kd]].
      pose proof (Un_cv_inv_INR_mult u d pd) as t. strip_truncations. destruct t as [N t].
      refine (tr (N; fun n p => kd _ _)).
      pose proof (t n p) as tn. unfold Rdist in *.
      assert (q : x - en n * u - x = - (en n * u - 0)) by cring_paths.
      rewrite q, Rabs_Ropp. exact tn. }
    pose proof (integrable_scal lebesgue C gaussian) as ib.
    assert (ce : forall u, Un_cv (fun n => w (x - en n * u) * gaussian u) (l * gaussian u))
      by exact (fun u => CV_mult _ _ _ _ (cw u) (Un_cv_const _)).
    assert (hb : forall n u, Rabs (w (x - en n * u) * gaussian u) ≤ C * gaussian u).
    { intros n u.
      rewrite Rabs_mult, (Rabs_pos_eq _ (Rlt_le_incl _ _ (gaussian_pos u))).
      exact (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (gaussian_pos u)) (hC _)). }
    pose proof (dominated_convergence lebesgue _ mm _ ce (fun u => C * gaussian u) hb) as t.
    rewrite (integral_scal lebesgue l gaussian), integral_gaussian in t.
    assert (q : l * 1 = l) by cring_paths.
    rewrite q in t. exact t.
  Qed.

  (** The sheared integrand is integrable. *)
  Lemma integrable_shift `{lem : ExcludedMiddle} `{ua : Univalence}
      (w : R -> R) `{!IsIntegrable lebesgue w} (e x : R) (he : 0 < e)
    : IsIntegrable lebesgue (fun u => w (x - e * u) * gaussian u).
  Proof.
    assert (n1 : (- 1 : R) <> 0).
    { intros q. pose proof Rlt_0_1 as o1. rewrite <- (Ropp_involutive 1), q, Ropp_0 in o1.
      exact (Rlt_irrefl _ o1). }
    pose proof (integrable_dilate (- 1) n1 w) as j1.
    pose proof (integrable_translate x (fun v => w (- 1 * v))) as j2.
    pose proof (integrable_dilate e (Rlt_neq _ he) (fun v => w (- 1 * (v - x)))) as j3.
    assert (q : forall u, w (- 1 * (e * u - x)) = w (x - e * u)).
    { intros u. apply ap. cring_paths. }
    pose proof (integrable_ext lebesgue _ _ q) as j4.
    pose proof (integrable_measurable lebesgue (f := fun u => w (x - e * u))) as m4.
    pose proof (measurable_real_mult (fun u => w (x - e * u)) gaussian) as mp.
    refine (integrable_dominated lebesgue _ (fun u => w (x - e * u)) _).
    intros u. cbv beta.
    rewrite Rabs_mult, (Rabs_pos_eq (gaussian u) (Rlt_le_incl _ _ (gaussian_pos u))).
    pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos (w (x - e * u))) (gaussian_le_1 u)) as l.
    assert (i1 : Rabs (w (x - e * u)) * 1 = Rabs (w (x - e * u))) by cring_paths.
    rewrite i1 in l. exact l.
  Qed.

  Lemma bounded_near_smooth_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      (w : R -> R) `{!IsIntegrable lebesgue w} (x l C : R)
    (hC : forall y, Rabs (w y) ≤ C)
    (hw : forall eps, 0 < eps
          -> merely {d : R & ((0 < d) * (forall y, Rdist y x < d -> Rdist (w y) l < eps))%type})
    : Un_cv (fun n => integral lebesgue (fun s => w s * gauss_kernel (en n) (x - s))) l.
  Proof.
    pose proof (integrable_measurable lebesgue (f := w)) as mw.
    pose proof (bounded_near_cv w x l C
                  (fun n => integrable_measurable lebesgue
                              (IsIntegrable := integrable_shift w (en n) x (en_pos n))) hC hw) as t.
    exact (transport (fun u => Un_cv u l)
             (path_forall _ _ (fun n => (integral_kernel_shift w (en n) x (en_pos n))^)) t).
  Qed.

  (** An integrable [w] vanishing near [x] smooths to [0] there. *)
  Lemma vanishing_near_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      (w : R -> R) `{!IsIntegrable lebesgue w} (x d : R) (pd : 0 < d)
    (hz : forall s, Rabs (s - x) < d -> w s = 0)
    : Un_cv (fun n => integral lebesgue (fun s => w s * gauss_kernel (en n) (x - s))) 0.
  Proof.
    pose proof (integrable_abs lebesgue w) as ia.
    pose (A := pi * (d * d)).
    assert (pA : 0 < A) by exact (Rmult_lt_0_compat _ _ pi_pos (Rmult_lt_0_compat _ _ pd pd)).
    pose (c := integral lebesgue (fun s => Rabs (w s)) / A).
    refine (cv_abs_le _ _ _ (Un_cv_inv_INR_mult c)).
    intros n.
    pose proof (integrable_mult_kernel w (en n) x (en_pos n)) as ik.
    pose proof (integrable_abs lebesgue (fun s => w s * gauss_kernel (en n) (x - s))) as ika.
    pose proof (integrable_scal lebesgue (en n / A) (fun s => Rabs (w s))) as ib.
    refine (Rle_trans _ _ _ (integral_abs_le lebesgue _) _).
    refine (Rle_trans _ _ _ (integral_mono lebesgue _ (fun s => en n / A * Rabs (w s)) _) _).
    - intros s. change (Rabs (w s * gauss_kernel (en n) (x - s)) ≤ en n / A * Rabs (w s)).
      rewrite Rabs_mult, (Rmult_comm (Rabs (w s))).
      destruct (Rle_lt_dec d (Rabs (s - x))) as [l | l].
      + refine (Rmult_le_compat_r _ _ _ (Rabs_pos _) _).
        rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ (gauss_kernel_pos _ _ (en_pos n)))).
        refine (gauss_kernel_tail _ d _ (en_pos n) pd _).
        assert (q : x - s = - (s - x)) by cring_paths.
        rewrite q, Rabs_Ropp. exact l.
      + rewrite (hz s l), Rabs_R0.
        assert (q : forall a : R, a * 0 = 0) by (intros a; cring_paths).
        rewrite !q. exact (Rle_refl 0).
    - rewrite (integral_scal lebesgue (en n / A) (fun s => Rabs (w s))).
      unfold c. generalize (integral lebesgue (fun s => Rabs (w s))); intro I.
      assert (q : en n / A * I = en n * (I / A)) by cring_paths.
      rewrite q. exact (Rle_refl _).
  Qed.

  (** The smoothing of [h] at a continuity point. *)
  Theorem gauss_smooth_cv_real `{lem : ExcludedMiddle} `{ua : Univalence}
      (h : R -> R) `{!IsIntegrable lebesgue h} (x : R)
    (hc : continuity_pt h x)
    : Un_cv (fun n => integral lebesgue (fun s => h s * gauss_kernel (en n) (x - s))) (h x).
  Proof.
    pose proof (continuity_pt_full h x hc) as cf.
    pose proof (cf 1 Rlt_0_1) as k. strip_truncations. destruct k as [d0 [pd0 k0]].
    pose (d := d0 / 2).
    assert (pd : 0 < d) by exact (Rdiv_pos _ _ pd0 Rlt_0_2).
    assert (dd : d < d0) by (unfold d; linarith).
    pose (B := ico (x - d) (x + d)).
    pose proof (measurable_ico (x - d) (x + d)) as mB.
    assert (near : forall y, Rdist y x < d -> B y).
    { intros y l. unfold Rdist in l. destruct (Rabs_def2 _ _ l) as [l1 l2].
      split; linarith. }
    assert (in0 : forall y, B y -> Rdist (h y) (h x) < 1).
    { intros y [l1 l2]. apply k0. unfold Rdist. apply Rabs_def1; linarith. }
    pose (h1 := fun s => h s * rind B s).
    assert (i1 : IsIntegrable lebesgue h1) by exact (integrable_mult_rind lebesgue h B mB).
    pose (h2 := fun s => h s - h1 s).
    assert (i2 : IsIntegrable lebesgue h2).
    { exact (integrable_plus lebesgue h (fun s => - h1 s)). }
    assert (t1 : Un_cv (fun n => integral lebesgue (fun s => h1 s * gauss_kernel (en n) (x - s)))
                   (h x)).
    { refine (bounded_near_smooth_cv h1 x (h x) (Rabs (h x) + 1) _ _).
      - intros y. unfold h1. destruct (LEM (B y) _) as [b | b].
        + rewrite (rind_in B y b).
          pose proof (in0 y b) as l. unfold Rdist in l.
          assert (q : h y * 1 = h x + (h y - h x)) by cring_paths.
          rewrite q.
          exact (Rle_trans _ _ _ (Rabs_triang _ _)
                   (Rplus_le_compat_l _ _ _ (Rlt_le_incl _ _ l))).
        + rewrite (rind_out B y b).
          assert (q : h y * 0 = 0) by cring_paths.
          rewrite q, Rabs_R0.
          pose proof (Rabs_pos (h x)). linarith.
      - intros eps pe. pose proof (cf eps pe) as k. strip_truncations. destruct k as [r [pr kr]].
        refine (tr (Rmin r d; (Rmin_pos _ _ pr pd, fun y l => _))).
        unfold h1. rewrite (rind_in B y (near y (Rlt_le_trans _ _ _ l (Rmin_r _ _)))).
        assert (q : h y * 1 = h y) by cring_paths.
        rewrite q. exact (kr y (Rlt_le_trans _ _ _ l (Rmin_l _ _))). }
    assert (t2 : Un_cv (fun n => integral lebesgue (fun s => h2 s * gauss_kernel (en n) (x - s)))
                   0).
    { refine (vanishing_near_cv h2 x d pd _).
      intros s l. unfold h2, h1.
      rewrite (rind_in B s (near s l)). cring_paths. }
    pose proof (CV_plus _ _ _ _ t1 t2) as t.
    assert (q : h x + 0 = h x) by cring_paths.
    rewrite q in t.
    refine (transport (fun u => Un_cv u (h x)) (path_forall _ _ _) t).
    intros n. cbv beta.
    pose proof (integrable_mult_kernel h1 (en n) x (en_pos n)) as j1.
    pose proof (integrable_mult_kernel h2 (en n) x (en_pos n)) as j2.
    rewrite <- (integral_plus lebesgue _ _).
    apply ap, path_forall. intros s. unfold h2.
    generalize (gauss_kernel (en n) (x - s)); intro K.
    generalize (h1 s); intro a. cring_paths.
  Qed.

End GaussApprox.
