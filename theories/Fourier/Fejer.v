(** Fejér's theorem. For a continuous function [f] of period [2π], the means of the
    partial sums of its Fourier series converge to [f] uniformly on [R]: split the
    convolution with the Fejér kernel at [|t| = δ], using uniform continuity inside and
    the tail bound outside.

    Original over [Fourier/PartialSums], [Fourier/Periodic] and [Fourier/FejerIntegral].
    This is Theorem 174 in C. Rodriguez's MIT 18.102 lecture notes by A. Lin (Spring
    2021), p. 85, read on the rendered page, with the same splitting. The notes state
    convergence on [[-π, π]]; here it holds on any interval.

    Contents:
    1. The error as an integral
    2. Fejér's theorem

    Layer: Fourier.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations Projective CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Archimedean
  Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity TrigSeries Pi UniformConvergence.
From Quince.Measure Require Import Borel Integrable IntegralLinear MeasurableReal.
From Quince.Fourier Require Import CircleMeasure FejerKernel KernelProperties FejerIntegral Periodic
  PartialSums.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section Fejer.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
    (f : R -> R) (hf : forall x, continuity_pt f x) (hp : periodic f).

  (** * 1. The error as an integral *)

  Lemma fejer_mean_error (N : nat) (x : R)
    : fejer_mean f N x - f x
      = integral circle_measure (fun t => fejer_kernel N t * (f (x - t) - f x)).
  Proof.
    assert (c1 : forall t, continuity_pt (fun y => fejer_kernel N y * f (x - y)) t).
    { intros t. exact (continuity_pt_mult _ _ t (continuity_pt_fejer N t)
                         (continuity_pt_reflect f hf x t)). }
    assert (c2 : forall t, continuity_pt (fun y => - (f x * fejer_kernel N y)) t).
    { intros t. exact (continuity_pt_opp _ t (continuity_pt_scal _ _ t (continuity_pt_fejer N t))). }
    pose proof (integrable_circle_continuous _ c1).
    pose proof (integrable_circle_continuous _ c2).
    pose proof (measurable_of_continuity_pt _ (continuity_pt_fejer N)).
    assert (e : (fun t => fejer_kernel N t * (f (x - t) - f x))
                = (fun t => fejer_kernel N t * f (x - t) + - (f x * fejer_kernel N t))).
    { apply path_forall. intros t. cring_paths. }
    rewrite e, (integral_plus circle_measure _ _), integral_opp,
      (integral_scal circle_measure (f x) (fejer_kernel N)), fejer_integral,
      (fejer_mean_circle f hf hp).
    cring_paths.
  Qed.

  Lemma fejer_bound (eps B d : R) (hB : 0 < B) (hb : forall x, Rabs (f x) ≤ B)
    (he : 0 < eps) (hd : 0 < d) (hc : 0 < sin (d / 2) * sin (d / 2))
    (hD : forall y z, Rdist y z < d -> Rdist (f y) (f z) < eps) (N : nat) (x : R)
    : Rabs (fejer_mean f N x - f x)
      ≤ eps + 2 * B * / (2 * pi * INR (S N) * (sin (d / 2) * sin (d / 2))) * (2 * pi).
  Proof.
    pose proof pi_pos as hpi. pose proof Rlt_0_2 as h2.
    pose (tau := / (2 * pi * INR (S N) * (sin (d / 2) * sin (d / 2)))).
    assert (ht : 0 < tau).
    { exact (Rinv_pos _ (Rmult_lt_0_compat _ _
                           (Rmult_lt_0_compat _ _ two_pi_pos (INR_S_pos N)) hc)). }
    assert (hBt : 0 ≤ 2 * B * tau).
    { exact (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ h2 hB) ht)). }
    change (Rabs (fejer_mean f N x - f x) ≤ eps + 2 * B * tau * (2 * pi)).
    pose (h := fun t => fejer_kernel N t * (f (x - t) - f x)).
    pose (A := fun t => eps * fejer_kernel N t + 2 * B * tau).
    assert (cA1 : forall t, continuity_pt (fun y => eps * fejer_kernel N y) t).
    { intros t. exact (continuity_pt_scal _ _ t (continuity_pt_fejer N t)). }
    assert (cA : forall t, continuity_pt A t).
    { intros t. exact (continuity_pt_plus _ _ t (cA1 t) (continuity_pt_const _ t)). }
    assert (ch : forall t, continuity_pt h t).
    { intros t. refine (continuity_pt_mult _ _ t (continuity_pt_fejer N t) _).
      exact (continuity_pt_minus _ _ t (continuity_pt_reflect f hf x t) (continuity_pt_const _ t)). }
    assert (cn : forall t, continuity_pt (fun y => - A y) t).
    { intros t. exact (continuity_pt_opp _ t (cA t)). }
    assert (cc : forall t, continuity_pt (fun _ : R => 2 * B * tau) t).
    { intros t. exact (continuity_pt_const _ t). }
    pose proof (integrable_circle_continuous _ cA1).
    pose proof (integrable_circle_continuous _ cc).
    pose proof (measurable_of_continuity_pt _ (continuity_pt_fejer N)).
    assert (IA : integral circle_measure A = eps + 2 * B * tau * (2 * pi)).
    { unfold A. rewrite (integral_plus circle_measure _ _),
        (integral_scal circle_measure eps (fejer_kernel N)), fejer_integral, circle_const.
      cring_paths. }
    assert (pt : forall t, - pi ≤ t -> t ≤ pi -> Rabs (h t) ≤ A t).
    { intros t l1 l2.
      pose proof (fejer_nonneg N t) as K0.
      assert (habs : Rabs t ≤ pi) by exact (Rabs_le _ _ l1 l2).
      unfold h, A. rewrite Rabs_mult, (Rabs_pos_eq _ K0).
      assert (hK : 0 ≤ eps * fejer_kernel N t).
      { refine (transport (fun u => u ≤ _) _
                  (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ he) K0)). cring_paths. }
      destruct (Rle_lt_dec d (Rabs t)) as [c | c].
      - pose proof (fejer_tail N d t hd c habs : fejer_kernel N t ≤ tau) as tl.
        assert (dg : Rabs (f (x - t) - f x) ≤ 2 * B).
        { pose proof (Rabs_triang (f (x - t)) (- f x)) as tr.
          rewrite Rabs_Ropp in tr.
          pose proof (hb (x - t)). pose proof (hb x). linarith. }
        pose proof (Rmult_le_compat_l _ _ _ K0 dg) as m1.
        pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ h2 hB)) tl) as m2.
        assert (e : tau * (2 * B) = 2 * B * tau) by cring_paths.
        rewrite e in m2. linarith.
      - assert (dx : Rdist (x - t) x < d).
        { refine (transport (fun u => u < d) _ c).
          refine (_ @ (Rdist_add_r x (- t))^). exact (Rabs_Ropp t)^. }
        pose proof (hD _ _ dx) as q. unfold Rdist in q.
        pose proof (Rmult_le_compat_l _ _ _ K0 (Rlt_le_incl _ _ q)) as m.
        assert (e : fejer_kernel N t * eps = eps * fejer_kernel N t) by cring_paths.
        rewrite e in m. linarith. }
    rewrite (fejer_mean_error N x), <- IA.
    apply Rabs_le.
    - rewrite <- integral_opp.
      refine (circle_le _ _ cn ch (fun t l1 l2 => _)).
      exact (fst (Rabs_le_bounds _ _ (pt t l1 l2))).
    - refine (circle_le _ _ ch cA (fun t l1 l2 => _)).
      exact (snd (Rabs_le_bounds _ _ (pt t l1 l2))).
  Qed.

  (** * 2. Fejér's theorem *)

  (** Theorem 174 of the notes, on any interval. *)
  Theorem fejer (lo hi : R) : cvu (fejer_mean f) f lo hi.
  Proof.
    intros eps he.
    pose proof Rlt_0_2 as h2. pose proof pi_pos as hpi.
    assert (hh : 0 < eps / 2) by exact (Rmult_lt_0_compat _ _ he (Rinv_pos _ h2)).
    pose proof (periodic_bounded f hf hp) as tB.
    pose proof (periodic_uniform f hf hp (eps / 2) hh) as tD.
    strip_truncations. destruct tB as [B [hB hb]], tD as [d [hd [hdp hD]]].
    assert (hc : 0 < sin (d / 2) * sin (d / 2)).
    { refine (fst (sin_half_square_bound d d hd _ _));
        rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ hd)); [exact (Rle_refl _) | exact hdp]. }
    pose (c := sin (d / 2) * sin (d / 2)).
    assert (hG : 0 < 2 * B / c).
    { exact (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ h2 hB) (Rinv_pos _ hc)). }
    assert (hE : 0 < (eps / 2) * / (2 * B / c)).
    { exact (Rmult_lt_0_compat _ _ hh (Rinv_pos _ hG)). }
    pose proof (Rinv_INR_lt _ hE) as tN.
    strip_truncations. destruct tN as [N hN].
    refine (tr (N; fun n x hn _ _ => _)).
    pose proof (hN n hn) as i.
    pose proof (fejer_bound (eps / 2) B d hB hb hh hd hc hD n x) as b.
    pose proof (INR_S_pos n) as hn0.
    pose proof two_pi_pos as h2pi.
    assert (hc' : 0 < c) by exact hc.
    assert (r : 2 * B * / (2 * pi * INR (S n) * c) * (2 * pi) = 2 * B / c * / INR (S n)).
    { clearbody c. cfield_lra. }
    pose proof (Rmult_lt_compat_l _ _ _ hG i) as g.
    assert (r2 : 2 * B / c * (eps / 2 * / (2 * B / c)) = eps / 2).
    { clearbody c. cfield_lra. }
    rewrite r2 in g. change (Rabs (fejer_mean f n x - f x) ≤ eps / 2 + 2 * B * / (2 * pi * INR (S n) * c) * (2 * pi)) in b.
    rewrite r in b.
    unfold Rdist. assert (hal : eps / 2 + eps / 2 = eps) by cfield_lra.
    linarith.
  Qed.

End Fejer.
