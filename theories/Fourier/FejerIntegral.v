(** The integral and the tail of the Fejér kernel. The integral of
    [dirichlet N] over a period is [1], since only its constant term survives, so
    the mean [fejer_kernel N] has integral [1] as well. For [0 < δ ≤ |x| ≤ π], the
    kernel is at most [1/(2π (N + 1) sin²(δ/2))], because [cos] decreases on
    [[0, π]] and [2 sin²(x/2) = 1 - cos x].

    Original over [Fourier/FejerKernel] and [Fourier/CircleMeasure]. These are
    properties (3) and (4) of Proposition 173 in C. Rodriguez's MIT 18.102 lecture
    notes by A. Lin (Spring 2021), lecture of April 15, p. 83, read on the rendered
    page; the notes write the integral over all of [R], here it is over a period.

    Contents:
    1. The integrals over a period
    2. The tail bound

    Layer: Fourier.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Notations OrderedSquares RangeSum Projective CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity TrigSeries TrigIdentities TrigBounds CosPi Pi
  Integral.
From Quince.Measure Require Import Borel Integrable IntegralLinear MeasurableReal.
From Quince.Fourier Require Import CircleMeasure FejerKernel KernelProperties.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. The integrals over a period *)

Section Integrals.

  Context `{HasTrChoice 0 nat}.

  Lemma circle_sum_range `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : nat -> R -> R) (h : forall k x, continuity_pt (f k) x) (n : nat)
    : integral circle_measure (fun x => sum_range (fun k => f k x) n)
      = sum_range (fun k => integral circle_measure (f k)) n.
  Proof.
    induction n as [| n IH].
    - refine (circle_const 0 @ _). cbn. cring_paths.
    - rewrite sum_range_succ, <- IH.
      pose proof (integrable_circle_continuous (fun x => sum_range (fun k => f k x) n)
                    (fun x => continuity_pt_sum_range f n x (fun k => h k x))).
      pose proof (integrable_circle_continuous (f n) (h n)).
      exact (integral_plus circle_measure (fun x => sum_range (fun k => f k x) n) (f n)).
  Qed.

  Theorem dirichlet_integral `{lem : ExcludedMiddle} `{ua : Univalence}
      (N : nat) : integral circle_measure (dirichlet N) = 1.
  Proof.
    pose proof pi_pos. pose proof Rlt_0_2.
    pose (u := fun x => sum_range (fun k => cos (INR (S k) * x)) N).
    assert (cu : forall x, continuity_pt u x).
    { intros x. apply (continuity_pt_sum_range (fun k y => cos (INR (S k) * y))). intros k.
      exact (continuity_pt_cos_freq _ x). }
    pose proof (measurable_of_continuity_pt u cu).
    pose proof (integrable_circle_continuous u cu).
    pose proof (integrable_circle_continuous (fun _ => 1) (continuity_pt_const 1)).
    change (integral circle_measure (fun x => / (2 * pi) * (1 + 2 * u x)) = 1).
    rewrite (integral_scal circle_measure _ (fun x => 1 + 2 * u x)),
      (integral_plus circle_measure (fun _ => 1) (fun x => 2 * u x)),
      circle_const, (integral_scal circle_measure 2 u).
    unfold u.
    rewrite (circle_sum_range (fun k y => cos (INR (S k) * y))
               (fun k x => continuity_pt_cos_freq _ x)).
    rewrite (sum_range_zeros _ _ (fun k _ => circle_cos_S k)). cfield_lra.
  Qed.

  Theorem fejer_integral `{lem : ExcludedMiddle} `{ua : Univalence}
      (N : nat) : integral circle_measure (fejer_kernel N) = 1.
  Proof.
    pose proof (INR_S_pos N).
    pose proof (measurable_of_continuity_pt
                  (fun x => sum_range (fun k => dirichlet k x) (S N))
                  (fun x => continuity_pt_sum_range dirichlet (S N) x
                              (fun k => continuity_pt_dirichlet k x))).
    change (integral circle_measure
              (fun x => / INR (S N) * sum_range (fun k => dirichlet k x) (S N)) = 1).
    rewrite (integral_scal circle_measure _ (fun x => sum_range (fun k => dirichlet k x) (S N))).
    rewrite (circle_sum_range dirichlet continuity_pt_dirichlet).
    rewrite (sum_range_ext _ (fun _ => 1) _ (fun k _ => dirichlet_integral k)), sum_range_const,
      <- INR_of_nat, Rmult_1_r.
    cfield_lra.
  Qed.

  Corollary fejer_integral_riemann `{lem : ExcludedMiddle} `{ua : Univalence} (N : nat)
    (pr : Riemann_integrable (fejer_kernel N) (- pi) pi)
    : RiemannInt (fejer_kernel N) (- pi) pi pr = 1.
  Proof.
    exact ((integral_circle_continuous _ (continuity_pt_fejer N) pr)^ @ fejer_integral N).
  Qed.

End Integrals.

(** * 2. The tail bound *)

Section Tail.

  Lemma cos_Rabs `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : cos (Rabs x) = cos x.
  Proof.
    destruct (Rle_lt_dec 0 x) as [l | l].
    - rewrite (Rabs_pos_eq _ l). reflexivity.
    - rewrite (Rabs_left _ l). exact (snd (sin_cos_neg _)).
  Qed.

  Lemma sin_half_square_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      (d x : R) (hd : 0 < d) (h1 : d ≤ Rabs x) (h2 : Rabs x ≤ pi)
    : (0 < sin (d / 2) * sin (d / 2))
      * (sin (d / 2) * sin (d / 2) ≤ sin (x / 2) * sin (x / 2)).
  Proof.
    pose proof (one_minus_cos d) as ed.
    pose proof (one_minus_cos x) as ex.
    pose proof (cos_decreasing_pi 0 d (Rle_refl 0) hd (Rle_trans _ _ _ h1 h2)) as c0.
    rewrite cos_0 in c0.
    assert (cx : cos x ≤ cos d).
    { rewrite <- cos_Rabs. destruct (Rle_lt_dec (Rabs x) d) as [l | l].
      - rewrite (Rle_antisym _ _ l h1). exact (Rle_refl _).
      - exact (Rlt_le_incl _ _ (cos_decreasing_pi d (Rabs x) (Rlt_le_incl _ _ hd) l h2)). }
    split; linarith.
  Qed.

  Lemma sin_square_le_one `{lem : ExcludedMiddle} `{ua : Univalence} (y : R) : sin y * sin y ≤ 1.
  Proof.
    pose proof (sin2_cos2 y) as e. pose proof (square_nonneg (cos y)). linarith.
  Qed.

  Theorem fejer_tail `{lem : ExcludedMiddle} `{ua : Univalence}
      (N : nat) (d x : R) (hd : 0 < d) (h1 : d ≤ Rabs x) (h2 : Rabs x ≤ pi)
    : fejer_kernel N x ≤ / (2 * pi * INR (S N) * (sin (d / 2) * sin (d / 2))).
  Proof.
    pose proof pi_pos as hp. pose proof Rlt_0_2. pose proof (INR_S_pos N) as hM.
    destruct (sin_half_square_bound d x hd h1 h2) as [t0 tle].
    pose proof (sum_dirichlet_nonneg N x) as s0.
    pose proof (sum_dirichlet_sin N x) as e.
    pose proof (sin_square_le_one (INR (S N) * (x / 2))) as a1.
    assert (hC : 0 < 2 * pi * INR (S N) * (sin (d / 2) * sin (d / 2))).
    { exact (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ two_pi_pos hM) t0). }
    assert (l : fejer_kernel N x * (2 * pi * INR (S N) * (sin (d / 2) * sin (d / 2))) ≤ 1).
    { assert (k : fejer_kernel N x * (2 * pi * INR (S N) * (sin (d / 2) * sin (d / 2)))
                  = 2 * pi * (sin (d / 2) * sin (d / 2))
                    * sum_range (fun k => dirichlet k x) (S N)).
      { unfold fejer_kernel. cfield_lra. }
      rewrite k.
      refine (Rle_trans _ _ _ _ (transport (fun t => t ≤ 1) e^ a1)).
      apply Rmult_le_compat_r; [exact s0 |].
      exact (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ two_pi_pos) tle). }
    pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ hC)) l) as r.
    assert (q : fejer_kernel N x * (2 * pi * INR (S N) * (sin (d / 2) * sin (d / 2)))
                * / (2 * pi * INR (S N) * (sin (d / 2) * sin (d / 2))) = fejer_kernel N x).
    { refine (_ @ ap (fun t => fejer_kernel N x * t) (Rinv_l_left _ (Rlt_neq _ hC)) @ _);
        cring_paths. }
    rewrite q in r.
    refine (transport (fun t => _ ≤ t) _ r). cring_paths.
  Qed.

End Tail.
