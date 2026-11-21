(** Smooth test functions on [(0, 1)], the space [C_c^∞((0, 1))]. A
    smooth test function is a [φ] with a derivative [φ'] at every point,
    [φ'] smooth (Analysis/SmoothFun's [IsSmoothFun]), and [φ = 0] off
    [[δ, 1 − δ]] for some [δ > 0] ([IsSmoothTest]). Each is a test
    function of PDE/WeakDerivative ([istestfun_stest]). Their classes
    are dense in [L²(0, 1)] ([smooth_test_dense]): a continuous [f]
    vanishing off [(0, 1)] is within [2 r] on [[0, 1]] of [p χ], for a
    polynomial [p] within [r] of [f] (Weierstrass) and the plateau [χ]
    of PDE/SmoothPlateau that is [1] on [[2δ, 1 − 2δ]], once [|f| < r]
    within [3δ] of [0] and [1] ([smooth_test_approx]). So a class
    orthogonal to every smooth test function is zero
    ([smooth_test_dense_zero]). Example: the zero function is a smooth
    test function.

    Written here, following J. van Neerven, *Functional Analysis*,
    arXiv 2112.11166v8, Proposition 2.30, p. 58: for [1 ≤ p < ∞] and
    open [D ⊆ Rᵈ], [C_c^∞(D)] is dense in [Lᵖ(D)]; here [p = 2],
    [d = 1], [D = (0, 1)] and the functions are real. J. K. Hunter and
    B. Nachtergaele, *Applied Analysis*, chapter 10, p. 265, the
    paragraph before Definition 10.23, state the same for [L²([0, 1])]
    without proof. Both pages rendered and read. A compact subset of
    [(0, 1)] lies in some [[δ, 1 − δ]], which is the form used here.
    The proof is not van Neerven's, who goes through [C_c(D)] and
    mollifiers: this file uses Weierstrass approximation and a smooth
    cut-off.

    Contents:
    1. Smooth test functions
    2. Uniform approximation
    3. Density in [L²(0, 1)]
    4. Examples

    Layer: PDE.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Projective.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Order.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import AbsTriangle.
From Quince.Reals Require Import Dist.
From Quince.Reals Require Import MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity.
From Quince.Analysis Require Import Derivatives.
From Quince.Analysis Require Import SmoothFun.
From Quince.Analysis Require Import PositivityFunctions.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import InnerNorm.
From Quince.Measure Require Import Borel.
From Quince.Measure Require Import AlmostEverywhere.
From Quince.Measure Require Import LpSpace.
From Quince.Measure Require Import L2Hilbert.
From Quince.Measure Require Import IntervalMeasure.
From Quince.Probability Require Import Weierstrass.
From Quince.PDE Require Import IndefiniteIntegralRiemann.
From Quince.PDE Require Import IntegrationByParts.
From Quince.PDE Require Import WeakDerivative.
From Quince.PDE Require Import SmoothPlateau.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. Smooth test functions *)

(** [φ] is smooth with derivative [φ'] and vanishes off [[δ, 1 − δ]]. *)
Record IsSmoothTest `{lem : ExcludedMiddle} `{ua : Univalence} (phi dphi : R -> R) : Type
  := Build_IsSmoothTest {
    stest_deriv : forall x, derivable_pt_lim phi x (dphi x) ;
    stest_smooth : IsSmoothFun dphi ;
    stest_delta : R ;
    stest_delta_pos : 0 < stest_delta ;
    stest_zero : forall x, (x ≤ stest_delta) + (1 - stest_delta ≤ x) -> phi x = 0 }.

Arguments Build_IsSmoothTest {lem ua phi dphi} _ _ _ _ _.
Arguments stest_deriv {lem ua phi dphi} _ _.
Arguments stest_smooth {lem ua phi dphi} _ _.
Arguments stest_delta {lem ua phi dphi} _.
Arguments stest_delta_pos {lem ua phi dphi} _.
Arguments stest_zero {lem ua phi dphi} _ _ _.

Lemma istestfun_stest `{lem : ExcludedMiddle} `{ua : Univalence}
    {phi dphi : R -> R} (t : IsSmoothTest phi dphi)
  : IsTestFun phi dphi.
Proof.
  pose proof (stest_delta_pos t) as d.
  refine (Build_IsTestFun (stest_deriv t) (issmooth_continuous _ (stest_smooth t))
            (stest_zero t 0 (inl _)) (stest_zero t 1 (inr _))); linarith.
Qed.

Lemma issmooth_stest `{lem : ExcludedMiddle} `{ua : Univalence}
    {phi dphi : R -> R} (t : IsSmoothTest phi dphi)
  : IsSmoothFun phi.
Proof. exact (issmooth_of_der phi dphi (stest_deriv t) (stest_smooth t)). Qed.

(** A smooth function vanishing off [[δ, 1 − δ]], with its derivative. *)
Definition stest_of_smooth `{lem : ExcludedMiddle} `{ua : Univalence}
    (phi : R -> R) (h : IsSmoothFun phi) (delta : R) (hd : 0 < delta)
    (z : forall x, (x ≤ delta) + (1 - delta ≤ x) -> phi x = 0)
  : IsSmoothTest phi (issmooth_deriv phi h).1
  := Build_IsSmoothTest (fst (issmooth_deriv phi h).2) (snd (issmooth_deriv phi h).2) delta hd z.

(** * 2. Uniform approximation *)

(** [|a − b c| ≤ 2 r] when [|a − b| ≤ r], [c ∈ [0, 1]] and
    [|a| (1 − c) ≤ r]. *)
Lemma smooth_test_approx_bound `{lem : ExcludedMiddle} `{ua : Univalence}
    (a b c r : R) (hab : Rabs (a - b) ≤ r) (c0 : 0 ≤ c) (c1 : c ≤ 1)
    (ha : Rabs a * (1 - c) ≤ r)
  : Rabs (a - b * c) ≤ 2 * r.
Proof.
  assert (e : a - b * c = (a - b) * c + a * (1 - c)) by cring_paths.
  assert (c1' : 0 ≤ 1 - c) by linarith.
  rewrite e. refine (Rle_trans _ _ _ (Rabs_triang _ _) _).
  rewrite !Rabs_mult, (Rabs_right c c0), (Rabs_right (1 - c) c1').
  assert (m : Rabs (a - b) * c ≤ r * 1).
  { exact (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ c0 hab)
             (Rmult_le_compat_l _ _ _ (Rle_trans _ _ _ (Rabs_pos _) hab) c1)). }
  rewrite Rmult_1_r in m. linarith.
Qed.

(** A continuous [f] vanishing at [0] and [1] is within [2 r] of a
    smooth test function on [[0, 1]]. *)
Lemma smooth_test_approx `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : R -> R) (hf : forall x, continuity_pt f x) (f0 : f 0 = 0) (f1 : f 1 = 0)
    (r : R) (hr : 0 < r)
  : merely {phi : R -> R & {dphi : R -> R & (IsSmoothTest phi dphi
      * forall x, 0 ≤ x -> x ≤ 1 -> Rabs (f x - phi x) ≤ 2 * r)%type}}.
Proof.
  pose proof (continuity_pt_full f 0 (hf 0) r hr) as c0.
  pose proof (continuity_pt_full f 1 (hf 1) r hr) as c1.
  pose proof (weierstrass 0 1 Rlt_0_1 f (fun x _ _ => hf x) r hr) as w.
  strip_truncations. destruct c0 as [d0 [d0p c0]], c1 as [d1 [d1p c1]], w as [p [hp pb]].
  set (delta := Rmin d0 d1 / 3).
  assert (hd : 0 < delta) by (pose proof (Rmin_pos _ _ d0p d1p); unfold delta; linarith).
  assert (l0 : 3 * delta ≤ d0) by (pose proof (Rmin_l d0 d1); unfold delta; linarith).
  assert (l1 : 3 * delta ≤ d1) by (pose proof (Rmin_r d0 d1); unfold delta; linarith).
  pose (phi := fun x => p x * cutoff_plateau delta x).
  pose proof (issmooth_mult _ _ (issmooth_polyfun p hp) (issmooth_cutoff_plateau delta hd)) as hs.
  refine (tr (phi; ((issmooth_deriv phi hs).1;
            (stest_of_smooth phi hs delta hd (fun x z => _), fun x l u => _)))).
  - unfold phi. rewrite (cutoff_plateau_zero delta hd x z). cring_paths.
  - pose proof (cutoff_plateau_nonneg delta hd x) as k0.
    pose proof (cutoff_plateau_le_one delta hd x) as k1.
    refine (smooth_test_approx_bound _ _ _ _ _ k0 k1 _).
    { rewrite <- Rabs_Ropp. refine (Rlt_le_incl _ _ (transport (fun s => Rabs s < r) _ (pb x l u))).
      cring_paths. }
    assert (small : Rabs (f x) < r -> Rabs (f x) * (1 - cutoff_plateau delta x) ≤ r).
    { intros s. assert (k : 0 ≤ 1 - cutoff_plateau delta x) by linarith.
      refine (Rle_trans _ (Rabs (f x) * 1) _ (Rmult_le_compat_l _ _ _ (Rabs_pos _) _) _);
        [linarith | rewrite Rmult_1_r; exact (Rlt_le_incl _ _ s)]. }
    assert (z0 : forall y : R, y - 0 = y) by (intros; cring_paths).
    destruct (Rle_lt_dec x (2 * delta)) as [a | a].
    + apply small. pose proof (c0 x) as cx. rewrite f0 in cx. unfold Rdist in cx.
      rewrite !z0 in cx. apply cx. rewrite (Rabs_right x l). linarith.
    + destruct (Rle_lt_dec x (1 - 2 * delta)) as [b | b].
      * rewrite (cutoff_plateau_one delta hd x (Rlt_le_incl _ _ a) b).
        assert (z : Rabs (f x) * (1 - 1) = 0) by cring_paths. rewrite z. exact (Rlt_le_incl _ _ hr).
      * apply small. pose proof (c1 x) as cx. rewrite f1 in cx. unfold Rdist in cx.
        rewrite z0 in cx. apply cx. rewrite <- Rabs_Ropp.
        assert (u' : 0 ≤ - (x - 1)) by linarith.
        rewrite (Rabs_right _ u'). linarith.
Qed.

(** * 3. Density in [L²(0, 1)] *)

Section SmoothTestDense.

  Context `{HasTrChoice 0 nat}.

  Local Notation mu := (interval_measure 0 1).

  (** The class of a smooth test function in [L²(0, 1)]. *)
  Definition stest_class `{lem : ExcludedMiddle} `{ua : Univalence}
      {phi dphi : R -> R} (t : IsSmoothTest phi dphi) : Lp mu 2
    := test_class (istestfun_stest t).

  Definition stest_der_class `{lem : ExcludedMiddle} `{ua : Univalence}
      {phi dphi : R -> R} (t : IsSmoothTest phi dphi) : Lp mu 2
    := test_der_class (istestfun_stest t).

  (** Hunter and Nachtergaele's [C_c^∞((0, 1))] is dense in [L²]. *)
  Theorem smooth_test_dense `{lem : ExcludedMiddle} `{ua : Univalence}
      (u : Lp mu 2) (eps : R) (he : 0 < eps)
    : merely {phi : R -> R & {dphi : R -> R & {t : IsSmoothTest phi dphi
        & inner_norm (l2_qinner mu) (u - stest_class t) < eps}}}.
  Proof.
    pose proof (isinnerproduct_l2 mu) as ip.
    assert (he2 : 0 < eps / 2) by positivity.
    assert (he8 : 0 < eps / 8) by positivity.
    pose proof (l2i_dense u (eps / 2) he2) as d. strip_truncations.
    destruct d as [f [hf [fz fn]]].
    pose proof (smooth_test_approx f hf (fz 0 (inl (Rle_refl _))) (fz 1 (inr (Rle_refl _)))
                  (eps / 8) he8) as a.
    strip_truncations. destruct a as [phi [dphi [t bd]]].
    refine (tr (phi; (dphi; (t; _)))).
    assert (hd : forall x, continuity_pt (fun s => f s - phi s) x)
      by (intros x; exact (continuity_pt_minus _ _ x (hf x) (continuity_pt_test (istestfun_stest t) x))).
    assert (ed : l2i_class f hf - stest_class t = l2i_class (fun s => f s - phi s) hd).
    { apply lp_class_eq. exact (ae_of_all mu _ (fun x => idpath)). }
    assert (k : 0 ≤ 2 * (eps / 8)) by linarith.
    pose proof (l2i_class_norm_le _ hd _ k bd) as m. rewrite <- ed in m.
    pose proof (inner_norm_triangle (l2_qinner mu) (u - l2i_class f hf)
                  (l2i_class f hf - stest_class t)) as tr3.
    rewrite (minus_split (l2_qinner mu)) in tr3.
    assert (e2 : eps / 2 = 4 * (eps / 8)) by (cfield_paths; split; apply Rlt_neq; linarith).
    assert (e1 : eps = 8 * (eps / 8)) by (cfield_paths; apply Rlt_neq; linarith).
    linarith.
  Qed.

  (** A class orthogonal to every smooth test function is zero. *)
  Theorem smooth_test_dense_zero `{lem : ExcludedMiddle} `{ua : Univalence} (w : Lp mu 2)
    (h0 : forall (phi dphi : R -> R) (t : IsSmoothTest phi dphi),
        l2_qinner mu w (stest_class t) = 0)
    : w = 0.
  Proof.
    pose proof (isinnerproduct_l2 mu) as ip.
    pose proof (inner_norm_nonneg (l2_qinner mu) w) as nw.
    apply (inner_self_zero (l2_qinner mu)).
    apply Rabs_eq_0. apply Rle_antisym; [ | exact (Rabs_pos _)].
    apply Rle_of_le_plus. intros eps he.
    assert (W1 : 0 < inner_norm (l2_qinner mu) w + 1) by linarith.
    assert (hr : 0 < eps / (inner_norm (l2_qinner mu) w + 1)) by positivity.
    pose proof (smooth_test_dense w _ hr) as d. strip_truncations.
    destruct d as [phi [dphi [t dn]]].
    assert (e : l2_qinner mu w w = l2_qinner mu w (w - stest_class t)).
    { rewrite (inner_plus_r (l2_qinner mu)), (inner_neg_r (l2_qinner mu)), (h0 _ _ t).
      cring_paths. }
    rewrite e. refine (Rle_trans _ _ _ (inner_abs_le_norm _ _ _) _).
    pose proof (Rmult_le_compat_l _ _ _ nw (Rlt_le_incl _ _ dn)) as m.
    assert (q : inner_norm (l2_qinner mu) w * (eps / (inner_norm (l2_qinner mu) w + 1)) ≤ eps).
    { assert (e3 : eps = inner_norm (l2_qinner mu) w * (eps / (inner_norm (l2_qinner mu) w + 1))
                         + eps / (inner_norm (l2_qinner mu) w + 1))
        by (cfield_paths; apply Rlt_neq; exact W1).
      linarith. }
    linarith.
  Qed.

End SmoothTestDense.

(** * 4. Examples *)

Example issmoothtest_zero `{lem : ExcludedMiddle} `{ua : Univalence}
  : IsSmoothTest (fun _ => 0) (fun _ => 0)
  := Build_IsSmoothTest (fun x => derivable_pt_lim_const 0 x) (issmooth_const 0) 1 Rlt_0_1
       (fun _ _ => idpath).
