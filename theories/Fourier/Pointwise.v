(** Pointwise convergence of the Fourier series, through the Dirichlet kernel. Where a
    continuous [f] of period [2π] is Lipschitz at [x], or has a bounded derivative on each
    side of [x], its partial sums at [x] tend to [f x] ([fourier_pointwise_lipschitz],
    [fourier_pointwise_one_sided]).

    Original over [Fourier/DirichletQuotient] and [Fourier/PartialSums]. Follows J. Lebl, Basic
    Analysis II, version 6.3, Theorem 11.8.10 and Corollary 11.8.11, p. 202, read on the
    rendered page, for a continuous [f] where Lebl's is Riemann integrable and continuous
    piecewise smooth only near [x].

    Contents:
    1. Pointwise convergence
    2. Examples

    Layer: Fourier.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Truncations.Core.
From Quince.Hierarchy Require Import Notations Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitAlgebra Continuity Derivatives MeanValue
  TrigSeries TrigDerivative TrigBounds.
From Quince.Measure Require Import MeasurableMap Borel Integrable IntegralLinear MeasurableReal
  MeasurableInverse.
From Quince.Fourier Require Import TrigIntegrals FejerKernel FejerIntegral KernelProperties
  Periodic CircleMeasure PartialSums DirichletQuotient.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. Pointwise convergence *)

Section Pointwise.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  Context (f : R -> R) (hf : forall x, continuity_pt f x) (hp : periodic f) (x : R).

  Local Notation gap := (fun t => f (x - t) - f x).

  Lemma gap_continuous (t : R) : continuity_pt gap t.
  Proof.
    exact (continuity_pt_minus _ _ t (continuity_pt_reflect f hf x t) (continuity_pt_const _ t)).
  Qed.

  Lemma gap_periodic : periodic gap.
  Proof.
    intros t. exact (ap (fun y => y - f x) (periodic_reflect f hp x t)).
  Qed.

  Lemma gap_of_sin_half_zero (t : R) (hz : sin (t / 2) = 0) : f (x - t) - f x = 0.
  Proof.
    refine (periodic_of_sin_half_zero gap gap_periodic t hz @ _).
    assert (e : x - 0 = x) by ring_paths.
    cbn beta. rewrite e. ring_paths.
  Qed.

  (** The quotient is periodic, so its bound on [[-π, π]] holds everywhere: by the Lipschitz
      condition near [0], by [f]'s bound elsewhere. *)
  Lemma dirichlet_quotient_bounded (d M : R) (hd : 0 < d)
    (hL : forall t, Rabs t < d -> Rabs (f (x + t) - f x) ≤ M * Rabs t)
    : merely {B : R & forall t, Rabs (dirichlet_quotient gap t) ≤ B}.
  Proof.
    pose proof (periodic_bounded f hf hp) as bd.
    strip_truncations. destruct bd as [B0 [pB bB]].
    refine (tr (6 * Rabs M + 2 * B0 * (6 * / d); _)).
    intros t.
    destruct (period_reduce t) as [s [[l u] r]].
    rewrite <- (r _ (dirichlet_quotient_periodic gap gap_periodic) t).
    generalize dependent (t + s). clear t s r. intros w l u.
    pose proof (Rabs_pos M) as pM.
    pose proof (Rinv_pos _ hd) as vd.
    assert (n1 : 0 ≤ 6 * Rabs M) by linarith.
    assert (n2 : 0 ≤ 2 * B0 * (6 * / d)).
    { assert (a : 0 ≤ B0 * / d) by exact (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ pB vd)).
      assert (e : 2 * B0 * (6 * / d) = 12 * (B0 * / d)) by ring_paths. rewrite e. linarith. }
    destruct (dec (w = 0)) as [z | nz].
    - assert (e0 : dirichlet_quotient gap 0 = 0).
      { unfold dirichlet_quotient. assert (e : (0 : R) / 2 = 0) by ring_paths.
        rewrite e, sin_0, Rinv_0. ring_paths. }
      rewrite z, e0, Rabs_R0. linarith.
    - pose proof (dirichlet_quotient_le gap w l u nz) as q.
      pose proof (Rabs_pos_lt _ nz) as pw.
      pose proof (Rinv_l_left _ (Rlt_neq _ pw)) as iw.
      pose proof (Rinv_pos _ pw) as vw.
      cbn beta in q.
      assert (s6 : 0 ≤ 6 * / Rabs w) by linarith.
      destruct (Rle_lt_dec d (Rabs w)) as [far | near].
      + assert (g2 : Rabs (f (x - w) - f x) ≤ 2 * B0).
        { pose proof (Rabs_triang (f (x - w)) (- f x)) as tr.
          rewrite Rabs_Ropp in tr. pose proof (bB (x - w)). pose proof (bB x). linarith. }
        pose proof (Rmult_le_compat_r _ _ _ s6 g2) as a1.
        pose proof (Rinv_le_contravar _ _ hd far) as iv.
        assert (a2 : 2 * B0 * (6 * / Rabs w) ≤ 2 * B0 * (6 * / d)).
        { apply Rmult_le_compat_l; [linarith | linarith]. }
        linarith.
      + assert (nw : Rabs (- w) < d) by (rewrite Rabs_Ropp; exact near).
        pose proof (hL (- w) nw) as hw.
        rewrite Rabs_Ropp in hw.
        pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ pw) (Rle_abs M)) as ma.
        assert (g2 : Rabs (f (x - w) - f x) ≤ Rabs M * Rabs w) by exact (Rle_trans _ _ _ hw ma).
        pose proof (Rmult_le_compat_r _ _ _ s6 g2) as a1.
        assert (e : Rabs M * Rabs w * (6 * / Rabs w) = 6 * Rabs M * (/ Rabs w * Rabs w))
          by ring_paths.
        rewrite e, iw in a1.
        assert (e1 : 6 * Rabs M * 1 = 6 * Rabs M) by ring_paths.
        rewrite e1 in a1. linarith.
  Qed.

  Lemma integrable_dirichlet_quotient (d M : R) (hd : 0 < d)
    (hL : forall t, Rabs t < d -> Rabs (f (x + t) - f x) ≤ M * Rabs t)
    : IsIntegrable circle_measure (dirichlet_quotient gap).
  Proof.
    pose proof (dirichlet_quotient_bounded d M hd hL) as bd.
    strip_truncations. destruct bd as [B bB].
    pose proof (measurable_of_continuity_pt _ gap_continuous) as mg.
    assert (half : forall (h : R -> R) (hc : forall y, continuity_pt h y) (t : R),
               continuity_pt (fun y => h (y / 2)) t).
    { intros h hc t.
      apply (continuity_pt_comp (fun y => y / 2) h t); [| exact (hc _)].
      exact (continuity_pt_mult _ _ t (continuity_pt_id t) (continuity_pt_const _ t)). }
    pose proof (measurable_of_continuity_pt _ (half cos continuity_pt_cos)) as mc.
    pose proof (measurable_of_continuity_pt _ (half sin continuity_pt_sin)) as ms.
    pose proof (measurable_real_inv _ (IsMeasurableMap0 := ms)) as mi.
    pose proof (integrable_circle_continuous (fun _ => B) (continuity_pt_const B)) as ib.
    refine (integrable_dominated circle_measure _ (fun _ => B) _).
    intros t. exact (Rle_trans _ _ _ (bB t) (Rle_abs B)).
  Qed.

  (** Lebl's Theorem 11.8.10, for a continuous [f]. *)
  Theorem fourier_pointwise_lipschitz (d M : R) (hd : 0 < d)
    (hL : forall t, Rabs t < d -> Rabs (f (x + t) - f x) ≤ M * Rabs t)
    : Un_cv (fun N => fourier_partial f N x) (f x).
  Proof.
    pose proof (integrable_circle_continuous _ gap_continuous) as ig.
    pose proof (integrable_dirichlet_quotient d M hd hL) as iq.
    pose proof (dirichlet_tail gap gap_of_sin_half_zero) as tl.
    assert (key : forall N, integral circle_measure (fun t => dirichlet N t * (f (x - t) - f x)) + f x
                            = fourier_partial f N x).
    { intros N.
      rewrite (fourier_partial_circle f hf hp N x).
      assert (c1 : forall t, continuity_pt (fun y => dirichlet N y * f (x - y)) t).
      { intros t. exact (continuity_pt_mult _ _ t (continuity_pt_dirichlet N t)
                           (continuity_pt_reflect f hf x t)). }
      pose proof (integrable_circle_continuous _ c1) as i1.
      pose proof (integrable_circle_continuous _ (continuity_pt_dirichlet N)) as i2.
      assert (e : (fun t => dirichlet N t * (f (x - t) - f x))
                  = fun t => dirichlet N t * f (x - t) + - f x * dirichlet N t).
      { apply path_forall. intros t. ring_paths. }
      rewrite e, (integral_plus circle_measure _ _ (IsIntegrable1 := integrable_scal circle_measure _ _)),
        (integral_scal circle_measure), dirichlet_integral.
      2: exact (measurable_of_continuity_pt _ (continuity_pt_dirichlet N)).
      ring_paths. }
    refine (Un_cv_ext _ _ _ key _).
    assert (z : 0 + f x = f x) by ring_paths.
    exact (transport (Un_cv _) z (CV_plus _ _ _ _ tl (Un_cv_const (f x)))).
  Qed.

  Lemma mean_value_bound (B a b : R) (hab : a < b)
    (hd : forall c, a < c -> c < b -> {l : R & prod (derivable_pt_lim f c l) (Rabs l ≤ B)})
    : Rabs (f b - f a) ≤ B * (b - a).
  Proof.
    pose proof (Rlt_minus_pos _ _ hab) as pba.
    pose proof (MVT f a b hab (fun y _ _ => hf y)
                  (fun c p q => ((hd c p q).1; fst (hd c p q).2))) as m.
    strip_truncations. destruct m as [c [[p q] dc]].
    destruct (hd c p q) as [l [dl bl]].
    pose proof (uniqueness_limite _ _ _ _ dc dl) as e.
    assert (r : f b - f a = l * (b - a)).
    { rewrite <- e.
      assert (i : / (b - a) * (b - a) = 1) by exact (Rinv_l_left _ (Rlt_neq _ pba)).
      assert (k : forall u v : R, u / v * v = (/ v * v) * u) by (intros; ring_paths).
      rewrite k, i. ring_paths. }
    rewrite r, Rabs_mult, (Rabs_pos_eq _ (Rlt_le_incl _ _ pba)).
    exact (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ pba) bl).
  Qed.

  (** Lebl's Corollary 11.8.11, for a continuous [f]: a bounded derivative on each side of
      [x], with no differentiability asked at [x] itself. *)
  Corollary fourier_pointwise_one_sided (d B : R) (hd : 0 < d)
    (hl : forall t, x - d < t -> t < x -> {l : R & prod (derivable_pt_lim f t l) (Rabs l ≤ B)})
    (hr : forall t, x < t -> t < x + d -> {l : R & prod (derivable_pt_lim f t l) (Rabs l ≤ B)})
    : Un_cv (fun N => fourier_partial f N x) (f x).
  Proof.
    refine (fourier_pointwise_lipschitz d B hd _).
    intros t ht.
    destruct (Rle_lt_dec 0 t) as [p | n].
    - destruct (dec (t = 0)) as [z | nz].
      + rewrite z.
        assert (e : x + 0 = x) by ring_paths.
        assert (e2 : f x - f x = 0) by ring_paths.
        rewrite e, e2, Rabs_R0.
        assert (e3 : B * 0 = 0) by ring_paths.
        rewrite e3. exact (Rle_refl _).
      + pose proof (Rabs_pos_lt _ nz) as pt.
        rewrite (Rabs_pos_eq _ p) in pt, ht |- *.
        pose proof (mean_value_bound B x (x + t) ltac:(linarith)
                      (fun c q1 q2 => hr c q1 ltac:(linarith))) as m.
        assert (e : x + t - x = t) by ring_paths.
        rewrite e in m. exact m.
    - rewrite (Rabs_left _ n) in ht |- *.
      pose proof (mean_value_bound B (x + t) x ltac:(linarith)
                    (fun c q1 q2 => hl c ltac:(linarith) q2)) as m.
      assert (e : x - (x + t) = - t) by ring_paths.
      rewrite e, Rabs_minus_sym in m. exact m.
  Qed.

End Pointwise.

(** * 2. Examples *)

Section Examples.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  (** The Fourier series of [cos] converges to it at every point. *)
  Example fourier_cos_pointwise (x : R) : Un_cv (fun N => fourier_partial cos N x) (cos x).
  Proof.
    pose proof Rlt_0_1 as p1.
    assert (b : forall t, {l : R & prod (derivable_pt_lim cos t l) (Rabs l ≤ 1)}).
    { intros t. refine (- sin t; (derivable_pt_lim_cos t, _)).
      rewrite Rabs_Ropp. exact (sin_abs_le t). }
    exact (fourier_pointwise_one_sided cos continuity_pt_cos (fun y => snd (sin_cos_two_pi y)) x
             1 1 p1 (fun t _ _ => b t) (fun t _ _ => b t)).
  Qed.

End Examples.
