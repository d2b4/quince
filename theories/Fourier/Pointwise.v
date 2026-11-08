(** Pointwise convergence of the Fourier series, through the Dirichlet kernel. For an integrable
    [f] of period [2π] with one-sided limits [a] and [b] at [x], approached at a linear rate, the
    partial sums at [x] tend to [(a + b) / 2] ([fourier_pointwise_jump]). Where [f] is Lipschitz at
    [x], or continuous near [x] with a bounded derivative on each side, they tend to [f x]
    ([fourier_pointwise_lipschitz], [fourier_pointwise_one_sided]).

    Original over [Fourier/QuotientBound], [Fourier/SquareWave] and [Fourier/PartialSums].
    Follows J. Lebl, Basic Analysis II, version 6.3, Theorem 11.8.10 and Corollary 11.8.11, p. 202,
    read on the rendered page, for a real [f] integrable on the circle where Lebl's is complex and
    Riemann integrable.
    The limit at a jump is stated in no text read here; its proof is Lebl's, with a step of
    [Fourier/SquareWave] subtracted to close the gap.

    Contents:
    1. Pointwise convergence
    2. Examples

    Layer: Fourier.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Truncations.Core.
From Quince.Hierarchy Require Import Notations Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle Archimedean
  MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitAlgebra Continuity Derivatives MeanValue
  Pi TrigSeries TrigDerivative TrigBounds.
From Quince.Measure Require Import MeasurableMap Borel Integrable IntegralLinear MeasurableReal
  MeasurableInverse.
From Quince.Fourier Require Import TrigIntegrals FejerKernel FejerIntegral KernelProperties
  Periodic CircleMeasure CircleReflect SquareWave PartialSums DirichletQuotient QuotientBound.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. Pointwise convergence *)

Section Pointwise.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  (** The kernel integrates to [1] against a constant and to [0] against the square wave. *)
  Lemma fourier_partial_jump (f : R -> R) `{!IsIntegrable circle_measure f} (hp : periodic f)
    (x c e : R) (N : nat)
    : integral circle_measure
        (fun t => dirichlet N t * (f (x - t) + - c + - e * square_wave t)) + c
      = fourier_partial f N x.
  Proof.
    pose proof (integrable_circle_reflect f hp x) as i1.
    pose proof (integrable_circle_kernel (dirichlet N) (continuity_pt_dirichlet N)
                  (dirichlet_periodic N) _ (IsIntegrable0 := i1)) as j1.
    pose proof (integrable_circle_continuous _ (continuity_pt_dirichlet N)) as iD.
    pose proof (dirichlet_square_integrable N) as iS.
    pose proof (integrable_scal circle_measure (- c) (dirichlet N)) as s1.
    pose proof (integrable_scal circle_measure (- e) (fun t => dirichlet N t * square_wave t)) as s2.
    pose proof (integrable_plus circle_measure _ _ (IsIntegrable0 := j1) (IsIntegrable1 := s1)) as s3.
    assert (r : (fun t => dirichlet N t * (f (x - t) + - c + - e * square_wave t))
                = fun t => (dirichlet N t * f (x - t) + - c * dirichlet N t)
                           + - e * (dirichlet N t * square_wave t)).
    { apply path_forall. intros t. ring_paths. }
    rewrite r, (integral_plus circle_measure _ _ (IsIntegrable0 := s3) (IsIntegrable1 := s2)),
      (integral_plus circle_measure _ _ (IsIntegrable0 := j1) (IsIntegrable1 := s1)),
      (integral_scal circle_measure (- c) (dirichlet N)),
      (integral_scal circle_measure (- e) (fun t => dirichlet N t * square_wave t)),
      dirichlet_integral, dirichlet_square_integral, <- (fourier_partial_circle f hp N x).
    ring_paths.
  Qed.

  (** The mean of the one-sided limits at a jump, each approached at a linear rate: subtracting
      a step of the square wave closes the gap at [0], and the kernel does not see the step. *)
  Theorem fourier_pointwise_jump (f : R -> R) `{!IsIntegrable circle_measure f} (hp : periodic f)
    (x a b d M : R) (hd : 0 < d)
    (hr : forall t, 0 < t -> t < d -> Rabs (f (x + t) - a) ≤ M * t)
    (hl : forall t, 0 < t -> t < d -> Rabs (f (x - t) - b) ≤ M * t)
    : Un_cv (fun N => fourier_partial f N x) ((a + b) / 2).
  Proof.
    pose proof Rlt_0_2 as p2.
    pose proof (fst pi_bounds) as pl.
    pose (c := (a + b) / 2).
    pose (e := (b - a) / 2).
    pose (g := fun t => f (x - t) + - c + - e * square_wave t).
    pose proof (integrable_circle_reflect f hp x) as i1.
    pose proof (integrable_circle_continuous (fun _ => - c) (continuity_pt_const _)) as i2.
    pose proof (integrable_plus circle_measure _ _ (IsIntegrable0 := i1) (IsIntegrable1 := i2)) as i3.
    pose proof (integrable_scal circle_measure (- e) square_wave) as i4.
    assert (ig : IsIntegrable circle_measure g)
      by exact (integrable_plus circle_measure _ _ (IsIntegrable0 := i3) (IsIntegrable1 := i4)).
    assert (gp : periodic g).
    { intros t. unfold g.
      rewrite (periodic_reflect f hp x t), square_wave_periodic. reflexivity. }
    pose proof (Rmin_pos d 2 hd p2) as hm.
    assert (hL : forall t, t <> 0 -> Rabs t < Rmin d 2 -> Rabs (g t) ≤ M * Rabs t).
    { intros t nz ht.
      pose proof (Rmin_l d 2) as m1. pose proof (Rmin_r d 2) as m2.
      unfold g. destruct (Rle_lt_dec 0 t) as [p | n].
      - assert (pt : 0 < t).
        { pose proof (Rabs_pos_lt _ nz) as q. rewrite (Rabs_pos_eq _ p) in q. exact q. }
        rewrite (Rabs_pos_eq _ p) in ht |- *.
        rewrite (square_wave_pos t pt ltac:(linarith)).
        assert (r : f (x - t) + - c + - e * 1 = f (x - t) - b) by (unfold c, e; field_lra).
        rewrite r. exact (hl t pt ltac:(linarith)).
      - rewrite (Rabs_left _ n) in ht |- *.
        assert (pt : 0 < - t) by linarith.
        rewrite (square_wave_neg t ltac:(linarith) n).
        pose proof (hr (- t) pt ltac:(linarith)) as h.
        assert (r : f (x - t) + - c + - e * - (1) = f (x - t) - a) by (unfold c, e; field_lra).
        rewrite r. exact h. }
    pose proof (integrable_dirichlet_quotient g gp (Rmin d 2) M hm hL) as iq.
    pose proof (dirichlet_tail g) as tl.
    refine (Un_cv_ext _ _ _ (fun N => fourier_partial_jump f hp x c e N) _).
    assert (z : 0 + c = c) by ring_paths.
    exact (transport (Un_cv _) z (CV_plus _ _ _ _ tl (Un_cv_const c))).
  Qed.

  (** Lebl's Theorem 11.8.10. *)
  Theorem fourier_pointwise_lipschitz (f : R -> R) `{!IsIntegrable circle_measure f}
    (hp : periodic f) (x d M : R) (hd : 0 < d)
    (hL : forall t, Rabs t < d -> Rabs (f (x + t) - f x) ≤ M * Rabs t)
    : Un_cv (fun N => fourier_partial f N x) (f x).
  Proof.
    pose proof Rlt_0_2 as p2.
    assert (e : (f x + f x) / 2 = f x) by field_lra.
    rewrite <- e. refine (fourier_pointwise_jump f hp x (f x) (f x) d M hd _ _).
    - intros t pt ht.
      pose proof (hL t) as h. rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ pt)) in h. exact (h ht).
    - intros t pt ht.
      assert (na : Rabs (- t) < d).
      { rewrite Rabs_Ropp, (Rabs_pos_eq _ (Rlt_le_incl _ _ pt)). exact ht. }
      pose proof (hL (- t) na) as h.
      rewrite Rabs_Ropp, (Rabs_pos_eq _ (Rlt_le_incl _ _ pt)) in h. exact h.
  Qed.

  Lemma mean_value_bound (f : R -> R) (B a b : R) (hab : a < b) (hf : forall y, a ≤ y -> y ≤ b -> continuity_pt f y)
    (hd : forall c, a < c -> c < b -> {l : R & prod (derivable_pt_lim f c l) (Rabs l ≤ B)})
    : Rabs (f b - f a) ≤ B * (b - a).
  Proof.
    pose proof (Rlt_minus_pos _ _ hab) as pba.
    pose proof (MVT f a b hab hf (fun c p q => ((hd c p q).1; fst (hd c p q).2))) as m.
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

  (** Lebl's Corollary 11.8.11: [f] continuous near [x] with a bounded derivative on each side
      of [x], and no differentiability asked at [x] itself, where Lebl asks [f] continuous
      piecewise smooth on [[x - δ, x + δ]]. *)
  Corollary fourier_pointwise_one_sided (f : R -> R) `{!IsIntegrable circle_measure f}
    (hp : periodic f) (x d B : R) (hd : 0 < d)
    (hc : forall t, x - d < t -> t < x + d -> continuity_pt f t)
    (hl : forall t, x - d < t -> t < x -> {l : R & prod (derivable_pt_lim f t l) (Rabs l ≤ B)})
    (hr : forall t, x < t -> t < x + d -> {l : R & prod (derivable_pt_lim f t l) (Rabs l ≤ B)})
    : Un_cv (fun N => fourier_partial f N x) (f x).
  Proof.
    refine (fourier_pointwise_lipschitz f hp x d B hd _).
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
        pose proof (mean_value_bound f B x (x + t) ltac:(linarith)
                      (fun y l1 l2 => hc y ltac:(linarith) ltac:(linarith))
                      (fun c q1 q2 => hr c q1 ltac:(linarith))) as m.
        assert (e : x + t - x = t) by ring_paths.
        rewrite e in m. exact m.
    - rewrite (Rabs_left _ n) in ht |- *.
      pose proof (mean_value_bound f B (x + t) x ltac:(linarith)
                    (fun y l1 l2 => hc y ltac:(linarith) ltac:(linarith))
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
    pose proof (integrable_circle_continuous cos continuity_pt_cos).
    exact (fourier_pointwise_one_sided cos (fun y => snd (sin_cos_two_pi y)) x 1 1 p1
             (fun t _ _ => continuity_pt_cos t) (fun t _ _ => b t) (fun t _ _ => b t)).
  Qed.

  (** At its jump the square wave's series converges to the mean of the two sides. *)
  Example fourier_square_at_zero : Un_cv (fun N => fourier_partial square_wave N 0) 0.
  Proof.
    pose proof Rlt_0_1 as p1.
    pose proof Rlt_0_2 as p2.
    pose proof (fst pi_bounds) as pl.
    assert (e : (1 + - (1)) / 2 = (0 : R)) by ring_paths.
    refine (transport (Un_cv _) e
              (fourier_pointwise_jump square_wave square_wave_periodic 0 1 (- (1)) 1 0 p1 _ _)).
    - intros t p q.
      assert (e0 : (0 : R) + t = t) by ring_paths.
      rewrite e0, (square_wave_pos t p ltac:(linarith)).
      assert (e1 : (1 : R) - 1 = 0) by ring_paths.
      assert (e2 : (0 : R) * t = 0) by ring_paths.
      rewrite e1, e2, Rabs_R0. exact (Rle_refl _).
    - intros t p q.
      rewrite (square_wave_neg (0 - t) ltac:(linarith) ltac:(linarith)).
      assert (e1 : - (1) - - (1) = (0 : R)) by ring_paths.
      assert (e2 : (0 : R) * t = 0) by ring_paths.
      rewrite e1, e2, Rabs_R0. exact (Rle_refl _).
  Qed.

End Examples.
