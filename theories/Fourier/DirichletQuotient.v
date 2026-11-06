(** The Dirichlet kernel against a function vanishing at the kernel's peaks. Dividing by
    [sin (t / 2)] splits the kernel, so that the integral of [D_N g] over the circle is a
    combination of two Fourier coefficients and tends to [0] ([dirichlet_tail]); the quotient
    is bounded by [|g t| * (6 / |t|)] on [[-π, π]] ([dirichlet_quotient_le]).

    Original over [Fourier/RiemannLebesgue], [Fourier/FejerKernel], [Fourier/FejerIntegral]
    and [Fourier/Periodic]. The argument of J. Lebl, Basic Analysis II, version 6.3, proof of
    Theorem 11.8.10, pp. 202-203, read in the PDF's text and on the rendered p. 202. The
    splitting at [sin ((N + 1) t)] in place of Lebl's [sin (N t)] covers [N = 0] with no shift,
    and [Fourier/RiemannLebesgue]'s [L¹] form stands in for Bessel's inequality.

    Contents:
    1. The splitting of the kernel
    2. The quotient bounded
    3. Examples

    Layer: Fourier.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitAlgebra TrigSeries TrigIdentities TrigBounds
  Pi CosZero Sqrt Tan.
From Quince.Measure Require Import MeasurableMap Borel Integrable IntegralLinear L2Inner
  MeasurableReal.
From Quince.Fourier Require Import TrigIntegrals TrigFunctions KernelProduct FejerKernel
  FejerIntegral Periodic CircleMeasure RiemannLebesgue.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section DirichletQuotient.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  (** * 1. The splitting of the kernel *)

  Lemma periodic_of_sin_half_zero (g : R -> R) (hp : periodic g) (t : R) (hz : sin (t / 2) = 0)
    : g t = g 0.
  Proof.
    destruct (period_reduce t) as [s [[l u] r]].
    pose proof (one_minus_cos t) as et.
    rewrite hz in et.
    assert (ct : cos t = 1).
    { assert (e : 2 * (0 * 0) = (0 : R)) by ring_paths.
      assert (e2 : 1 - cos t = 0) by exact (et @ e). linarith. }
    pose proof (r cos (fun y => snd (sin_cos_two_pi y)) t) as cs.
    rewrite ct in cs.
    pose proof (one_minus_cos (t + s)) as es.
    rewrite cs in es.
    assert (sq : sin ((t + s) / 2) * sin ((t + s) / 2) = 0) by linarith.
    assert (z : t + s = 0).
    { destruct (dec (t + s = 0)) as [z | nz]; [exact z |].
      assert (pa : 0 < Rabs (t + s)) by exact (Rabs_pos_lt _ nz).
      assert (ub : Rabs (t + s) ≤ pi) by (apply Rabs_le; linarith).
      destruct (sin_half_square_bound (Rabs (t + s)) (t + s) pa (Rle_refl _) ub) as [a b].
      rewrite sq in b.
      destruct (Rlt_irrefl 0 (Rlt_le_trans _ _ _ a b)). }
    rewrite <- (r g hp t), z. reflexivity.
  Qed.

  Definition dirichlet_quotient (g : R -> R) (t : R) : R := g t * cos (t / 2) / sin (t / 2).

  Lemma dirichlet_split (g : R -> R) (hz : forall t, sin (t / 2) = 0 -> g t = 0) (N : nat) (t : R)
    : 2 * pi * (dirichlet N t * g t)
      = dirichlet_quotient g t * sin (INR (S N) * t) - g t * cos (INR (S N) * t).
  Proof.
    pose proof Rlt_0_2.
    unfold dirichlet_quotient.
    destruct (dec (sin (t / 2) = 0)) as [z | nz].
    - rewrite (hz t z). ring_paths.
    - pose proof (dirichlet_mul_sin N t) as m.
      assert (e : (INR N + / 2) * t = INR (S N) * t + - (t / 2)) by (cbn; field_lra).
      rewrite e, (fst (sin_cos_plus _ _)), (fst (sin_cos_neg _)), (snd (sin_cos_neg _)) in m.
      assert (i : / sin (t / 2) * sin (t / 2) = 1) by exact (Rinv_l_left _ nz).
      assert (l : (2 * pi * sin (t / 2) * dirichlet N t) * (/ sin (t / 2) * g t)
                  = (/ sin (t / 2) * sin (t / 2)) * (2 * pi * (dirichlet N t * g t)))
        by ring_paths.
      rewrite m, i in l.
      refine (_ @ l^ @ _); [ring_paths |].
      assert (k : forall a b c d s : R,
                (a * c + d * - s) * (/ s * b) = b * c / s * a - (/ s * s) * (b * d))
        by (intros; ring_paths).
      rewrite k, i. ring_paths.
  Qed.

  (** Lebl's proof of 11.8.10, for any [g] that vanishes where [sin (t / 2)] does: the two
      integrals are multiples of Fourier coefficients, which tend to [0]. *)
  Theorem dirichlet_tail (g : R -> R) `{!IsIntegrable circle_measure g}
    `{!IsIntegrable circle_measure (dirichlet_quotient g)}
    (hz : forall t, sin (t / 2) = 0 -> g t = 0)
    : Un_cv (fun N => integral circle_measure (fun t => dirichlet N t * g t)) 0.
  Proof.
    pose proof two_pi_pos as tp.
    pose (a := / sqrt pi).
    assert (ai : / a * a = 1) by exact (Rinv_l_left _ (Rlt_neq _ (inv_sqrt_pos _ pi_pos))).
    assert (ti : / (2 * pi) * (2 * pi) = 1) by exact (Rinv_l_left _ (Rlt_neq _ tp)).
    pose (c := / (2 * pi) * / a).
    assert (key : forall N, c * fourier_coef (dirichlet_quotient g) (S (N + N))%nat
                            + - c * fourier_coef g (S (S (N + N)))%nat
                            = integral circle_measure (fun t => dirichlet N t * g t)).
    { intros N. unfold fourier_coef, l2_inner.
      pose proof (integrable_mult_trig (dirichlet_quotient g) (S (N + N))) as i1.
      pose proof (integrable_mult_trig g (S (S (N + N)))) as i2.
      pose proof i1 as j1. destruct j1 as [m1 _]. pose proof i2 as j2. destruct j2 as [m2 _].
      rewrite <- (integral_scal circle_measure c), <- (integral_scal circle_measure (- c)),
        <- (integral_plus circle_measure).
      2,3: exact (integrable_scal circle_measure _ _).
      2: exact m2.
      2: exact m1.
      apply ap, path_forall. intros t.
      rewrite trig_odd, trig_even_succ.
      pose proof (dirichlet_split g hz N t) as s.
      assert (d : dirichlet N t * g t = / (2 * pi) * (2 * pi * (dirichlet N t * g t))).
      { assert (e : forall X : R, / (2 * pi) * (2 * pi * X) = (/ (2 * pi) * (2 * pi)) * X)
          by (intros; ring_paths).
        rewrite e, ti. ring_paths. }
      rewrite d, s.
      assert (r : forall q S G C : R,
        c * (q * (a * S)) + - c * (G * (a * C)) = (/ a * a) * (/ (2 * pi) * (q * S - G * C)))
        by (intros; unfold c; ring_paths).
      refine (r _ _ _ _ @ _). rewrite ai. ring_paths. }
    refine (Un_cv_ext _ _ _ key _).
    assert (z : c * 0 + - c * 0 = 0) by ring_paths.
    rewrite <- z.
    refine (CV_plus _ _ _ _ (CV_scal c _ 0 _) (CV_scal (- c) _ 0 _)).
    - refine (Un_cv_subseq _ _ (fun N => S (N + N))%nat _ (riemann_lebesgue _)).
    - refine (Un_cv_subseq _ _ (fun N => S (S (N + N)))%nat _ (riemann_lebesgue _)).
  Qed.

  (** * 2. The quotient bounded *)

  Lemma sin_half_lower_nonneg (t : R) (h0 : 0 ≤ t) (h1 : t ≤ pi) : t ≤ 6 * sin (t / 2).
  Proof.
    pose proof Rlt_0_2. pose proof (snd pi_bounds) as pu.
    assert (e : t = 2 * (t / 2)) by field_lra.
    assert (u0 : 0 ≤ t / 2) by linarith.
    pose proof (sin_ge_cubic (t / 2) u0) as c.
    generalize dependent (t / 2). intros u e u0 c.
    assert (a1 : 0 ≤ 2 - u) by linarith.
    assert (a2 : 0 ≤ 2 + u) by linarith.
    pose proof (Rmult_le_pos _ _ u0 (Rmult_le_pos _ _ a1 a2)) as p.
    assert (r : u * ((2 - u) * (2 + u)) = u * 4 - u * u * u) by ring_paths.
    rewrite r in p. linarith.
  Qed.

  Lemma sin_half_lower (t : R) (hl : - pi ≤ t) (hu : t ≤ pi) : Rabs t ≤ 6 * Rabs (sin (t / 2)).
  Proof.
    destruct (Rle_lt_dec 0 t) as [p | n].
    - rewrite (Rabs_pos_eq _ p).
      pose proof (sin_half_lower_nonneg t p hu). pose proof (Rle_abs (sin (t / 2))). linarith.
    - rewrite (Rabs_left _ n).
      pose proof (sin_half_lower_nonneg (- t) ltac:(linarith) ltac:(linarith)) as s.
      assert (e : - t / 2 = - (t / 2)) by ring_paths.
      rewrite e, (fst (sin_cos_neg _)) in s.
      pose proof (Rabs_opp_le (sin (t / 2))). linarith.
  Qed.

  Lemma dirichlet_quotient_periodic (g : R -> R) (hp : periodic g)
    : periodic (dirichlet_quotient g).
  Proof.
    intros t. unfold dirichlet_quotient.
    assert (e : (t + 2 * pi) / 2 = t / 2 + pi) by (pose proof Rlt_0_2; field_lra).
    rewrite e, hp, (fst (sin_cos_plus _ _)), (snd (sin_cos_plus _ _)), sin_pi, cos_pi.
    assert (s : sin (t / 2) * - 1 + cos (t / 2) * 0 = - sin (t / 2)) by ring_paths.
    assert (c : cos (t / 2) * - 1 + - (sin (t / 2) * 0) = - cos (t / 2)) by ring_paths.
    rewrite s, c.
    destruct (dec (sin (t / 2) = 0)) as [z | nz].
    - rewrite z.
      assert (n0 : - 0 = (0 : R)) by ring_paths.
      rewrite n0, Rinv_0. ring_paths.
    - assert (ns : - sin (t / 2) <> 0).
      { intros y. apply nz. linarith. }
      pose proof (Rinv_l_left _ ns) as a.
      pose proof (Rinv_l_left _ nz) as b.
      assert (i : / - sin (t / 2) = - / sin (t / 2)).
      { assert (r : forall u v s : R, u * (v * s) = v * (u * - s) * -1) by (intros; ring_paths).
        pose proof (r (/ - sin (t / 2)) (/ sin (t / 2)) (sin (t / 2))) as w.
        rewrite a, b in w.
        refine (_ @ w @ _); ring_paths. }
      rewrite i. ring_paths.
  Qed.

  Lemma dirichlet_quotient_le (g : R -> R) (t : R) (hl : - pi ≤ t) (hu : t ≤ pi) (ht : t <> 0)
    : Rabs (dirichlet_quotient g t) ≤ Rabs (g t) * (6 * / Rabs t).
  Proof.
    pose proof (sin_half_lower t hl hu) as s.
    pose proof (Rabs_pos_lt _ ht) as pt.
    pose proof (Rabs_pos (sin (t / 2))) as p0.
    assert (nz : sin (t / 2) <> 0).
    { intros z. rewrite z, Rabs_R0 in s. linarith. }
    pose proof (Rabs_pos_lt _ nz) as ps.
    unfold dirichlet_quotient.
    rewrite Rabs_mult, Rabs_mult, (Rabs_inv _ nz).
    pose proof (Rinv_l_left _ (Rlt_neq _ pt)) as it.
    pose proof (Rinv_l_left _ (Rlt_neq _ ps)) as is.
    pose proof (Rinv_pos _ pt) as vt.
    pose proof (Rinv_pos _ ps) as vs.
    pose proof (Rabs_pos (g t)) as pg.
    pose proof (cos_abs_le (t / 2)) as ca.
    generalize dependent (/ Rabs t). generalize dependent (/ Rabs (sin (t / 2))).
    intros w iw vw v iv vv.
    assert (i : w ≤ 6 * v).
    { pose proof (Rmult_le_compat_l (w * v) _ _ (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ vw vv)) s) as m.
      assert (e1 : w * v * Rabs t = w * (v * Rabs t)) by ring_paths.
      assert (e2 : w * v * (6 * Rabs (sin (t / 2))) = 6 * v * (w * Rabs (sin (t / 2)))) by ring_paths.
      rewrite e1, e2, iw, iv in m. linarith. }
    assert (j : Rabs (cos (t / 2)) * w ≤ 1 * w)
      by exact (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ vw) ca).
    assert (e : Rabs (g t) * Rabs (cos (t / 2)) * w = Rabs (g t) * (Rabs (cos (t / 2)) * w))
      by ring_paths.
    assert (j2 : 1 * w ≤ 6 * v) by linarith.
    rewrite e.
    exact (Rmult_le_compat_l _ _ _ pg (Rle_trans _ _ _ j j2)).
  Qed.

End DirichletQuotient.

(** * 3. Examples *)

Section Examples.

  Context `{ExcludedMiddle}.

  Example dirichlet_quotient_at (g : R -> R) (t : R)
    : dirichlet_quotient g t = g t * cos (t / 2) * / sin (t / 2) := idpath.

End Examples.
