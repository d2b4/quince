(** The integral of a holomorphic map around a circle does not depend on the
    radius, as long as the circles stay in one annulus around the centre
    ([Ccircle_integral_radius]).

    Original. M. Beck, G. Marchesi, D. Pixton and L. Sabalka, A First Course in
    Complex Analysis, edition 1.6 (August 2025), uses Cauchy's Theorem 4.3.4
    for this step in the proof of Theorem 8.3.5 (p. 131), read in the authors'
    PDF on the rendered page; that theorem takes homotopic paths, which Quince
    does not have. The proof here differentiates under the integral. With
    [u t = cos t + i sin t], the mean [M s = ∫₀^{2π} G (c + s u t) dt] has
    derivative [∫₀^{2π} G' (c + s u t) u t dt], and [i s] times that is the
    integral of [G'] around a closed path, which is zero since [G'] has the
    primitive [G]. The integral of [f] is the mean of [G z = (z - c) f z]
    times [i].

    Contents:
    1. The mean of a holomorphic map
    2. Radius independence

    Layer: Complex/ (above Analysis/).

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics ExcludedMiddle.
From Quince.Hierarchy Require Import List Notations Field DecField CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities MinMax Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Derivatives MeanValue Integral IntegralContinuous
  ParamContinuity ParamDerivative JointContinuityVec IntegralRel TrigSeries Pi Complex.
From Quince.Complex Require Import CDerivative CIntegral CPath CPathIntegral CPathPrimitive CCircle
  CAnnulus CCircleJoint.
Local Open Scope hierarchy_scope.

Section Radius.

  (** * 1. The mean of a holomorphic map *)

  (** The derivative of the mean is zero: [i s] times it is the integral of
      [G'] around the circle. *)
  Lemma radial_integral_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    (G G' : C -> C) (c : C) (R1 R2 s : R) (h0 : 0 ≤ R1)
    (h1 : R1 < s) (h2 : s < R2) (hG : holomorphic_on (Cannulus c R1 R2) G G')
    : C_has_integral (fun x => G' (Ccircle c s x) * Build_C (cos x) (sin x)) 0 (2 * pi) 0.
  Proof.
    assert (ps : 0 < s) by linarith.
    assert (hs0 : 0 ≤ s) by linarith.
    pose proof (fun t => Cannulus_circle c R1 R2 s t hs0 h1 h2) as hin.
    pose proof (path_integral_primitive_closed G G' (Ccircle c s) (Ccircle' s) 0 (2 * pi) nil
                  (Ccircle_piecewise c s) (Ccircle_closed c s)
                  (fun t _ _ => hG _ (hin t))
                  (fun t _ _ => Cannulus_deriv_continuous G G' c R1 R2 hG _ (hin t))) as Z.
    assert (n : C_of_R s * Ci <> 0).
    { refine (decfield_mult_nonzero _ _ _ _).
      - intro e. pose proof (ap Re e) as e'. cbn in e'. rewrite e' in ps.
        exact (Rlt_irrefl _ ps).
      - intro e. pose proof (ap Im e) as e'. cbn in e'.
        pose proof Rlt_0_1 as q. rewrite e' in q. exact (Rlt_irrefl _ q). }
    pose proof (C_has_integral_scal (/ (C_of_R s * Ci)) _ _ _ _ Z) as Y.
    assert (e0 : / (C_of_R s * Ci) * 0 = (0 : C)) by cring_paths.
    rewrite e0 in Y.
    refine (C_has_integral_ext _ _ 0 (2 * pi) _ (fun t => _) Y).
    rewrite Ccircle'_unit.
    pose proof (decfield_mult_inv _ n) as ei.
    set (w := C_of_R s * Ci) in *.
    transitivity ((w * / w) * (G' (Ccircle c s t) * Build_C (cos t) (sin t))); [cring_paths |].
    rewrite ei. cring_paths.
  Qed.

  Lemma circle_comp_continuous `{lem : ExcludedMiddle} `{ua : Univalence}
    (G G' : C -> C) (c : C) (R1 R2 s : R) (h0 : 0 ≤ R1)
    (h1 : R1 < s) (h2 : s < R2) (hG : holomorphic_on (Cannulus c R1 R2) G G')
    : C_continuous_on (fun t => G (Ccircle c s t)) 0 (2 * pi).
  Proof.
    assert (hs0 : 0 ≤ s) by linarith.
    exact (path_comp_continuous G _ _ 0 (2 * pi) (Ccircle_C1 c s)
             (fun t _ _ => C_derivable_continuous _ _ _
                             (hG _ (Cannulus_circle c R1 R2 s t hs0 h1 h2)))).
  Qed.

  Lemma circle_mean_re `{lem : ExcludedMiddle} `{ua : Univalence}
    (G G' : C -> C) (c : C) (R1 R2 r1 r2 : R) (h0 : 0 ≤ R1)
    (h1 : R1 < r1) (h12 : r1 ≤ r2) (h2 : r2 < R2)
    (hG : holomorphic_on (Cannulus c R1 R2) G G')
    (p1 : Riemann_integrable (fun t => Re (G (Ccircle c r1 t))) 0 (2 * pi))
    (p2 : Riemann_integrable (fun t => Re (G (Ccircle c r2 t))) 0 (2 * pi))
    : RiemannInt _ 0 (2 * pi) p1 = RiemannInt _ 0 (2 * pi) p2.
  Proof.
    set (lo := (R1 + r1) / 2). set (hi := (r2 + R2) / 2).
    assert (l1 : R1 < lo) by (unfold lo; linarith).
    assert (l2 : lo < r1) by (unfold lo; linarith).
    assert (u1 : r2 < hi) by (unfold hi; linarith).
    assert (u2 : hi < R2) by (unfold hi; linarith).
    assert (lh : lo ≤ hi) by linarith.
    set (cl := clamp lo hi).
    assert (cl1 : forall s, R1 < cl s).
    { intro s. pose proof (clamp_lo lo hi s). unfold cl. linarith. }
    assert (cl2 : forall s, cl s < R2).
    { intro s. pose proof (clamp_hi lo hi s lh). unfold cl. linarith. }
    set (F := fun s x => Re (G (Ccircle c (cl s) x))).
    set (g := fun s x => Re (G' (Ccircle c s x) * Build_C (cos x) (sin x))).
    assert (pf : forall s, Riemann_integrable (F s) 0 (2 * pi)).
    { intro s. exact (fst (C_continuous_integrable _ 0 (2 * pi) two_pi_nonneg
                             (circle_comp_continuous G G' c R1 R2 _ h0 (cl1 s) (cl2 s) hG))). }
    assert (zero : forall t0, r1 ≤ t0 -> t0 ≤ r2
                   -> derivable_pt_lim (fun s => RiemannInt (F s) 0 (2 * pi) (pf s)) t0 0).
    { intros t0 t1 t2.
      assert (p3 : 0 < t0 - lo) by linarith.
      assert (p4 : 0 < hi - t0) by linarith.
      pose proof (Rmin_pos _ _ p3 p4) as prho.
      pose proof (Rmin_l (t0 - lo) (hi - t0)) as m1.
      pose proof (Rmin_r (t0 - lo) (hi - t0)) as m2.
      set (rho := Rmin (t0 - lo) (hi - t0)) in *.
      assert (ball : forall s, Rdist s t0 < rho -> (lo < s) * (s < hi)).
      { intros s hs. destruct (Rdist_lt_bounds s t0 rho hs) as [b1 b2].
        split; linarith. }
      assert (hd : forall x s, 0 ≤ x -> x ≤ 2 * pi -> Rdist s t0 < rho
                   -> derivable_pt_lim (fun s' => F s' x) s (g s x)).
      { intros x s _ _ hs.
        destruct (ball s hs) as [b1 b2].
        assert (a1 : R1 < s) by linarith.
        assert (a2 : s < R2) by linarith.
        assert (a0 : 0 ≤ s) by linarith.
        pose proof (fst (path_deriv_comp G _ _ s _ (Ccircle_radius_deriv c s x)
                           (hG _ (Cannulus_circle c R1 R2 s x a0 a1 a2)))) as D.
        assert (pd : 0 < Rmin (s - lo) (hi - s)).
        { refine (Rmin_pos _ _ _ _); linarith. }
        refine (derivable_pt_lim_local _ _ s _ _ pd (fun y hy => _) D).
        destruct (Rdist_lt_bounds y s _ hy) as [q1 q2].
        pose proof (Rmin_l (s - lo) (hi - s)) as n1.
        pose proof (Rmin_r (s - lo) (hi - s)) as n2.
        unfold F, cl. rewrite (clamp_id lo hi y); [reflexivity | linarith | linarith]. }
      assert (hg2 : forall x, 0 ≤ x -> x ≤ 2 * pi -> cont2_at g t0 x).
      { intros x _ _.
        assert (a1 : R1 < t0) by linarith.
        assert (a2 : t0 < R2) by linarith.
        assert (a0 : 0 ≤ t0) by linarith.
        exact (cont2_radial_Re G' c t0 x
                 (Cannulus_deriv_continuous G G' c R1 R2 hG _
                    (Cannulus_circle c R1 R2 t0 x a0 a1 a2))). }
      assert (pg : Riemann_integrable (g t0) 0 (2 * pi)).
      { exact (continuity_implies_RiemannInt _ 0 (2 * pi) two_pi_nonneg
                 (fun x x1 x2 => cont2_slice_snd g t0 x (hg2 x x1 x2))). }
      pose proof (param_derivative F g 0 (2 * pi) t0 rho two_pi_nonneg prho hd hg2 pf pg) as D.
      assert (a1 : R1 < t0) by linarith.
      assert (a2 : t0 < R2) by linarith.
      destruct (radial_integral_zero G G' c R1 R2 t0 h0 a1 a2 hG) as [[pr pi0] e0].
      pose proof (ap Re e0) as e1. cbn in e1.
      assert (ez : RiemannInt (g t0) 0 (2 * pi) pg = 0).
      { refine (_ @ e1). apply RiemannInt_P_indep. }
      rewrite ez in D. exact D. }
    pose proof (null_derivative_loc (fun s => RiemannInt (F s) 0 (2 * pi) (pf s)) r1 r2
                  (fun x x1 x2 => derivable_continuous_pt _ _ _ (zero x x1 x2))
                  (fun x x1 x2 => zero x (Rlt_le_incl _ _ x1) (Rlt_le_incl _ _ x2))
                  r1 r2 (Rle_refl _) (Rle_refl _) h12) as E.
    cbn beta in E.
    assert (e1 : RiemannInt (F r1) 0 (2 * pi) (pf r1) = RiemannInt _ 0 (2 * pi) p1).
    { refine (RiemannInt_unique _ 0 (2 * pi) _ (pf r1)
                (is_integral_ext_on _ _ 0 (2 * pi) _ p1 (pf r1) (fun t _ _ => _)
                   (RiemannInt_is_integral _ _ _ p1))).
      unfold F, cl. rewrite (clamp_id lo hi r1); [reflexivity | linarith | linarith]. }
    assert (e2 : RiemannInt (F r2) 0 (2 * pi) (pf r2) = RiemannInt _ 0 (2 * pi) p2).
    { refine (RiemannInt_unique _ 0 (2 * pi) _ (pf r2)
                (is_integral_ext_on _ _ 0 (2 * pi) _ p2 (pf r2) (fun t _ _ => _)
                   (RiemannInt_is_integral _ _ _ p2))).
      unfold F, cl. rewrite (clamp_id lo hi r2); [reflexivity | linarith | linarith]. }
    exact (e1^ @ E @ e2).
  Qed.

  (** The integral of [G] over [t] at two radii, both in the annulus. *)
  Theorem circle_mean_radius `{lem : ExcludedMiddle} `{ua : Univalence}
    (G G' : C -> C) (c : C) (R1 R2 r1 r2 : R) (h0 : 0 ≤ R1)
    (h1 : R1 < r1) (h1' : r1 < R2) (h2 : R1 < r2) (h2' : r2 < R2)
    (hG : holomorphic_on (Cannulus c R1 R2) G G') (I : C)
    (hI : C_has_integral (fun t => G (Ccircle c r1 t)) 0 (2 * pi) I)
    : C_has_integral (fun t => G (Ccircle c r2 t)) 0 (2 * pi) I.
  Proof.
    destruct (C_continuous_integral _ 0 (2 * pi) two_pi_nonneg
                (circle_comp_continuous G G' c R1 R2 r2 h0 h2 h2' hG)) as [J hJ].
    (** Two values from one real statement, at [G] and at [- i G]. *)
    assert (key : forall (H H' : C -> C) (hH : holomorphic_on (Cannulus c R1 R2) H H')
                    (p1 : Riemann_integrable (fun t => Re (H (Ccircle c r1 t))) 0 (2 * pi))
                    (p2 : Riemann_integrable (fun t => Re (H (Ccircle c r2 t))) 0 (2 * pi)),
                 RiemannInt _ 0 (2 * pi) p1 = RiemannInt _ 0 (2 * pi) p2).
    { intros H0 H0' hH p1 p2.
      destruct (Rle_lt_dec r1 r2) as [ord | ord].
      - exact (circle_mean_re H0 H0' c R1 R2 r1 r2 h0 h1 ord h2' hH p1 p2).
      - exact (circle_mean_re H0 H0' c R1 R2 r2 r1 h0 h2 (Rlt_le_incl _ _ ord) h1' hH p2 p1)^. }
    assert (e : I = J).
    { destruct hI as [p ep], hJ as [q eq]. rewrite <- ep, <- eq.
      apply path_C; cbn.
      - exact (key G G' hG (fst p) (fst q)).
      - assert (hN : holomorphic_on (Cannulus c R1 R2) (fun z => - Ci * G z)
                       (fun z => - Ci * G' z))
          by (intros z hz; exact (C_derivable_pt_lim_scal _ _ _ _ (hG z hz))).
        pose proof (fun r h3 h4 => fst (C_continuous_integrable _ 0 (2 * pi) two_pi_nonneg
                      (circle_comp_continuous _ _ c R1 R2 r h0 h3 h4 hN))) as pN.
        pose (q1 := pN r1 h1 h1'). pose (q2 := pN r2 h2 h2').
        assert (rot : forall r (a : Riemann_integrable (fun t => Re (- Ci * G (Ccircle c r t)))
                                      0 (2 * pi))
                        (b : Riemann_integrable (fun t => Im (G (Ccircle c r t))) 0 (2 * pi)),
                   RiemannInt _ 0 (2 * pi) a = RiemannInt _ 0 (2 * pi) b).
        { intros r a b.
          refine (RiemannInt_unique _ 0 (2 * pi) _ a
                    (is_integral_ext_on _ _ 0 (2 * pi) _ b a (fun t _ _ => _)
                       (RiemannInt_is_integral _ _ _ b))).
          cbn. cring_paths. }
        exact ((rot r1 q1 (snd p))^ @ key _ _ hN q1 q2 @ rot r2 q2 (snd q)). }
    rewrite e. exact hJ.
  Qed.

  (** * 2. Radius independence *)

  (** The integral of [f] is [i] times the mean of [(z - c) f z]. *)
  Lemma Ccircle_path_integrand `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : C -> C) (c : C) (r t : R)
    : f (Ccircle c r t) * Ccircle' r t = Ci * ((Ccircle c r t - c) * f (Ccircle c r t)).
  Proof.
    rewrite Ccircle_sub, Ccircle'_unit. cring_paths.
  Qed.

  Theorem Ccircle_integral_radius `{lem : ExcludedMiddle} `{ua : Univalence}
    (f f' : C -> C) (c : C) (R1 R2 r1 r2 : R) (h0 : 0 ≤ R1)
    (h1 : R1 < r1) (h1' : r1 < R2) (h2 : R1 < r2) (h2' : r2 < R2)
    (hf : holomorphic_on (Cannulus c R1 R2) f f') (I : C)
    (hI : has_path_integral f (Ccircle c r1) (Ccircle' r1) 0 (2 * pi) I)
    : has_path_integral f (Ccircle c r2) (Ccircle' r2) 0 (2 * pi) I.
  Proof.
    set (G := fun z => (z - c) * f z).
    assert (hG : holomorphic_on (Cannulus c R1 R2) G (fun z => 1 * f z + (z - c) * f' z)).
    { intros z hz.
      pose proof (C_derivable_pt_lim_minus _ _ _ _ _ (C_derivable_pt_lim_id z)
                    (C_derivable_pt_lim_const c z)) as D.
      pose proof (C_derivable_pt_lim_mult _ _ _ _ _ D (hf z hz)) as M.
      refine (transport (C_derivable_pt_lim G z) _ M). cring_paths. }
    assert (ni : - Ci * Ci = (1 : C)) by (apply path_C; cbn; cring_paths).
    pose proof (C_has_integral_scal (- Ci) _ _ _ _ hI) as Y.
    assert (Y' : C_has_integral (fun t => G (Ccircle c r1 t)) 0 (2 * pi) (- Ci * I)).
    { refine (C_has_integral_ext _ _ 0 (2 * pi) _ (fun t => _) Y).
      rewrite Ccircle_path_integrand. unfold G.
      set (w := (Ccircle c r1 t - c) * f (Ccircle c r1 t)).
      transitivity ((- Ci * Ci) * w); [cring_paths | rewrite ni; cring_paths]. }
    pose proof (circle_mean_radius G _ c R1 R2 r1 r2 h0 h1 h1' h2 h2' hG _ Y') as Z.
    pose proof (C_has_integral_scal Ci _ _ _ _ Z) as W.
    assert (eI : Ci * (- Ci * I) = I).
    { transitivity ((- Ci * Ci) * I); [cring_paths | rewrite ni; cring_paths]. }
    rewrite eI in W.
    refine (C_has_integral_ext _ _ 0 (2 * pi) _ (fun t => _) W).
    rewrite Ccircle_path_integrand. reflexivity.
  Qed.

End Radius.
