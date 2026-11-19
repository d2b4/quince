(** Holomorphic functions are analytic: if [f] is holomorphic on a disc of
    centre [c] and radius greater than [r], and [2πi a k] is the integral of
    [f z / (z - c)ᵏ⁺¹] around the circle of radius [r], then the power series
    with coefficients [a] sums to [f z] at every [z] with [|z - c| < r]
    ([holomorphic_analytic]). For [f] continuous on the circle alone, the same
    series sums to the integral of [f w / (w - z)] over [2πi]
    ([Ccircle_series_inside]).

    Original. M. Beck, G. Marchesi, D. Pixton and L. Sabalka, A First Course in
    Complex Analysis, edition 1.6 (August 2025), Theorem 8.1.8 (p. 123), read in
    the authors' PDF on the rendered page; T. Tao, Math 246A, Notes 3
    (2016-10-02), Corollary 20, read in the page's text. Both expand [1 / (ζ - z)]
    as a geometric series; Beck then integrates termwise by uniform convergence.
    The statement is Tao's, with [U] a disc. Beck's takes the coefficients
    along any positively oriented simple closed path about [z0] and gives one
    series on the whole disc; here they are taken on one circle of radius
    [r < R0], and the series is shown to sum to [f] inside that circle only.
    Here the geometric sum is finite with its remainder written out, and the
    bound of an integral along the circle does the rest, so no limit passes under
    an integral.

    Contents:
    1. A bound of a continuous map on the circle
    2. The geometric sum on the circle
    3. The expansion

    Layer: Complex/ (above Analysis/).

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import List Notations Field DecField Power
  CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Pow Dist Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Continuity ExtremeValue PowLimit Pi Complex
  ComplexModulus ComplexCauchy ComplexSeries ComplexPowerSeries.
From Quince.Complex Require Import CLimit CDerivative CIntegral CPath CPathIntegral CCircle
  CWinding CSeriesAlgebra CCoefficient CIntegralFormula.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

Section Analytic.

  (** * 1. A bound of a continuous map on the circle *)

  Lemma Ccircle_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : C -> C) (c : C) (r : R) (hr : 0 < r)
    (hf : forall t, 0 ≤ t -> t ≤ 2 * pi -> C_continuous_at f (Ccircle c r t))
    : merely {M : R & prod (0 ≤ M)
        (forall t, 0 ≤ t -> t ≤ 2 * pi -> Cmod (f (Ccircle c r t)) ≤ M)}.
  Proof.
    destruct (path_integrand_continuous f _ _ 0 (2 * pi) (Ccircle_C1 c r) hf) as [cr ci].
    refine (Trunc_rec _ (continuous_on_Rabs_bound _ _ _ two_pi_nonneg cr)). intros [B1 H1].
    refine (Trunc_rec _ (continuous_on_Rabs_bound _ _ _ two_pi_nonneg ci)). intros [B2 H2].
    pose proof (Rlt_le_incl _ _ hr) as hr0.
    assert (K : forall t, 0 ≤ t -> t ≤ 2 * pi -> Cmod (f (Ccircle c r t)) ≤ (B1 + B2) / r).
    { intros t t1 t2.
      pose proof (Cmod_le_parts (f (Ccircle c r t) * Ccircle' r t)) as P.
      pose proof (H1 t t1 t2) as Q1. pose proof (H2 t t1 t2) as Q2.
      rewrite Cmod_mult, (Ccircle'_Cmod r t hr0) in P.
      assert (S : Cmod (f (Ccircle c r t)) * r ≤ B1 + B2) by linarith.
      pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ hr)) S) as T.
      refine (Rle_rewrite_l _ T). cfield_lra. }
    apply tr. exists ((B1 + B2) / r). split; [| exact K].
    exact (Rle_trans _ _ _ (Cmod_nonneg _) (K 0 (Rle_refl 0) two_pi_nonneg)).
  Qed.

  (** * 2. The geometric sum on the circle *)

  (** One step of the sum, with [F = f ζ], [U = uⁿ], [I = 1 / vⁿ], [Y = 1 / vⁿ⁺¹]
      and [W = 1 / (v - u)]. *)
  Lemma geometric_step `{lem : ExcludedMiddle} `{ua : Univalence}
    (F U u v W Y I : C) (e1 : I = v * Y) (e2 : W * (v - u) = 1)
    : F * (u * U * Y * W) = F * (U * I * W) + - U * (F * Y).
  Proof.
    rewrite e1.
    transitivity (F * U * Y * (v * W) - F * U * Y * (W * (v - u))); [cring_paths |].
    rewrite e2. cring_paths.
  Qed.

  Lemma Cinv_npow_S `{lem : ExcludedMiddle} `{ua : Univalence} (v : C) (n : nat) (hv : v <> 0)
    : / npow v n = v * / npow v (S n).
  Proof.
    pose proof (Cnpow_neq_0 v hv n) as nV.
    pose proof (Cnpow_neq_0 v hv (S n)) as nS.
    pose proof (Cdiv_mult_cancel 1 _ nV) as A.
    pose proof (Cdiv_mult_cancel 1 _ nS) as B.
    change (npow v (S n)) with (v * npow v n) in *.
    transitivity (/ npow v n * (1 / (v * npow v n) * (v * npow v n))); [rewrite B; cring_paths |].
    transitivity (1 / npow v n * npow v n * (v * / (v * npow v n))); [cring_paths |].
    rewrite A. cring_paths.
  Qed.

  Lemma remainder_step `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : C -> C) (c z : C) (r : R) (hr : 0 < r) (hz : Cmod (z - c) < r)
    (n : nat) (A V : C)
    (hA : has_path_integral (fun w => f w / npow (w - c) (S n)) (Ccircle c r) (Ccircle' r)
            0 (2 * pi) A)
    (hV : has_path_integral (fun w => f w * (npow (z - c) n * / npow (w - c) n * / (w - z)))
            (Ccircle c r) (Ccircle' r) 0 (2 * pi) V)
    : has_path_integral (fun w => f w * (npow (z - c) (S n) * / npow (w - c) (S n) * / (w - z)))
        (Ccircle c r) (Ccircle' r) 0 (2 * pi) (V + - npow (z - c) n * A).
  Proof.
    refine (C_has_integral_ext _ _ 0 (2 * pi) _ (fun t => _)
              (path_integral_linear _ _ (- npow (z - c) n) _ _ _ _ _ _ hV hA)).
    pose proof (C_sub_neq _ _ (Ccircle_center_neq c r t hr)) as nv.
    pose proof (Ccircle_sub_neq c z r t hz) as nw.
    pose proof (Cinv_npow_S _ n nv) as e1.
    assert (e2 : / (Ccircle c r t - z) * ((Ccircle c r t - c) - (z - c)) = 1).
    { pose proof (Cdiv_mult_cancel 1 _ nw) as B.
      refine (_ @ B). cring_paths. }
    pose proof (geometric_step (f (Ccircle c r t)) (npow (z - c) n) (z - c) (Ccircle c r t - c)
                  _ _ _ e1 e2) as G.
    change (npow (z - c) (S n)) with ((z - c) * npow (z - c) n).
    rewrite G. reflexivity.
  Qed.

  Lemma analytic_remainder `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : C -> C) (c z : C) (r : R) (hr : 0 < r) (hz : Cmod (z - c) < r)
    (a : nat -> C)
    (ha : forall k, has_path_integral (fun w => f w / npow (w - c) (S k)) (Ccircle c r)
            (Ccircle' r) 0 (2 * pi) (C_of_R (2 * pi) * Ci * a k))
    (X : C)
    (hI : has_path_integral (fun w => f w / (w - z)) (Ccircle c r) (Ccircle' r) 0 (2 * pi)
            (C_of_R (2 * pi) * Ci * X))
    (n : nat)
    : has_path_integral (fun w => f w * (npow (z - c) (S n) * / npow (w - c) (S n) * / (w - z)))
        (Ccircle c r) (Ccircle' r) 0 (2 * pi)
        (C_of_R (2 * pi) * Ci * (X - Csum (C_ps_term a (z - c)) n)).
  Proof.
    induction n as [| n IH].
    - assert (B : has_path_integral
                    (fun w => f w * (npow (z - c) 0 * / npow (w - c) 0 * / (w - z)))
                    (Ccircle c r) (Ccircle' r) 0 (2 * pi) (C_of_R (2 * pi) * Ci * X)).
      { refine (C_has_integral_ext _ _ 0 (2 * pi) _ (fun t => _) hI).
        change (npow (z - c) 0) with (1 : C). change (npow (Ccircle c r t - c) 0) with (1 : C).
        rewrite decfield_inv_one. cring_paths. }
      pose proof (remainder_step f c z r hr hz 0 _ _ (ha 0%nat) B) as K.
      assert (e : C_of_R (2 * pi) * Ci * X + - npow (z - c) 0 * (C_of_R (2 * pi) * Ci * a 0%nat)
                  = C_of_R (2 * pi) * Ci * (X - Csum (C_ps_term a (z - c)) 0)).
      { rewrite Csum_0, C_ps_term_0. cbn [npow]. cring_paths. }
      rewrite e in K. exact K.
    - pose proof (remainder_step f c z r hr hz (S n) _ _ (ha (S n)) IH) as K.
      assert (e : C_of_R (2 * pi) * Ci * (X - Csum (C_ps_term a (z - c)) n)
                  + - npow (z - c) (S n) * (C_of_R (2 * pi) * Ci * a (S n))
                  = C_of_R (2 * pi) * Ci * (X - Csum (C_ps_term a (z - c)) (S n))).
      { rewrite Csum_S.
        change (C_ps_term a (z - c) (S n)) with (a (S n) * npow (z - c) (S n)). cring_paths. }
      rewrite e in K. exact K.
  Qed.

  Lemma remainder_bound `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : C -> C) (c z : C) (r M : R) (hr : 0 < r) (hz : Cmod (z - c) < r)
    (M0 : 0 ≤ M) (hM : forall t, 0 ≤ t -> t ≤ 2 * pi -> Cmod (f (Ccircle c r t)) ≤ M)
    (n : nat) (t : R) (t1 : 0 ≤ t) (t2 : t ≤ 2 * pi)
    : Cmod (f (Ccircle c r t) * (npow (z - c) n * / npow (Ccircle c r t - c) n
                                 * / (Ccircle c r t - z)))
      ≤ M * (pow (Cmod (z - c) / r) n * / (r - Cmod (z - c))).
  Proof.
    pose proof (Rlt_le_incl _ _ hr) as hr0.
    pose proof (Ccircle_sub_neq c z r t hz) as nw.
    pose proof (Cnpow_neq_0 _ (C_sub_neq _ _ (Ccircle_center_neq c r t hr)) n) as nV.
    pose proof (Cmod_nonneg (z - c)) as Nu.
    assert (pd : 0 < r - Cmod (z - c)) by linarith.
    pose proof (Ccircle_away c z r _ t hr0 (Rle_refl _)) as A.
    assert (Pw : 0 < Cmod (Ccircle c r t - z)) by linarith.
    rewrite !Cmod_mult, (Cmod_inv _ nV), (Cmod_inv _ nw), !Cmod_npow, (Ccircle_dist c r t hr0),
      (pow_mult_inv _ _ hr).
    pose proof (pow_le _ n (Rmult_le_pos _ _ Nu (Rlt_le_incl _ _ (Rinv_pos _ hr)))) as Pq.
    refine (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _
              (Rmult_le_pos _ _ Pq (Rlt_le_incl _ _ (Rinv_pos _ Pw))) (hM t t1 t2)) _).
    refine (Rmult_le_compat_l _ _ _ M0 (Rmult_le_compat_l _ _ _ Pq _)).
    exact (Rinv_le_contravar _ _ pd A).
  Qed.

  (** * 3. The expansion *)

  (** A series whose partial sums approach [S] geometrically sums to [S]. *)
  Lemma C_infinite_sum_of_bound `{lem : ExcludedMiddle} `{ua : Univalence}
    (b : nat -> C) (X : C) (K q : R) (K0 : 0 ≤ K) (q0 : 0 ≤ q)
    (q1 : q < 1) (hb : forall n, Cmod (X - Csum b n) ≤ K * pow q (S n))
    : C_infinite_sum b X.
  Proof.
    intros eps he.
    assert (PA : 0 < K + 1) by (pose proof Rlt_0_1; linarith).
    assert (Lrho : Rabs q < 1) by (rewrite (Rabs_right _ q0); exact q1).
    refine (Trunc_rec _ (pow_lt_1_zero _ Lrho _ (Rdiv_pos _ _ he PA))). intros [N HN].
    apply tr. exists N. intros n Hn.
    pose proof (HN (S n) (leq_succ_r Hn)) as Hq.
    unfold Rdist in Hq.
    pose proof (Rle_abs (pow q (S n) - 0)) as Aq.
    assert (Hq' : pow q (S n) < eps / (K + 1)) by linarith.
    pose proof (pow_le _ (S n) q0) as Pq.
    assert (e : Csum b n - X = - (X - Csum b n)) by cring_paths.
    rewrite e, Cmod_neg.
    refine (Rle_lt_trans _ _ _ (hb n) _).
    pose proof (Rmult_lt_compat_l _ _ _ PA Hq') as L.
    assert (ee : forall k : R, 0 < k -> k * (eps / k) = eps) by (intros k pk; cfield_lra).
    rewrite (ee _ PA) in L.
    assert (W : K ≤ K + 1) by (pose proof Rlt_0_1; linarith).
    exact (Rle_lt_trans _ _ _ (Rmult_le_compat_r _ _ _ Pq W) L).
  Qed.

  (** The integral of [f w / (w - z)] around a circle with [z] inside it, for
      [f] continuous on the circle alone, is the power series of the
      coefficients times [2πi]. *)
  Theorem Ccircle_series_inside `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : C -> C) (c : C) (r : R) (hr : 0 < r)
    (hf : forall t, 0 ≤ t -> t ≤ 2 * pi -> C_continuous_at f (Ccircle c r t)) (a : nat -> C)
    (ha : forall k, has_path_integral (fun z => f z / npow (z - c) (S k)) (Ccircle c r)
            (Ccircle' r) 0 (2 * pi) (C_of_R (2 * pi) * Ci * a k))
    (z : C) (hz : Cmod (z - c) < r) (X : C)
    (hI : has_path_integral (fun w => f w / (w - z)) (Ccircle c r) (Ccircle' r) 0 (2 * pi)
            (C_of_R (2 * pi) * Ci * X))
    : C_infinite_sum (C_ps_term a (z - c)) X.
  Proof.
    pose proof (Rlt_le_incl _ _ hr) as hr0.
    pose proof (Cmod_nonneg (z - c)) as Nu.
    assert (pd : 0 < r - Cmod (z - c)) by linarith.
    intros eps he.
    refine (Trunc_rec _ (Ccircle_bounded f c r hr hf)).
    intros [M [M0 HM]].
    assert (Pinv : 0 < / (r - Cmod (z - c))) by exact (Rinv_pos _ pd).
    assert (Ka : 0 ≤ M * (r * / (r - Cmod (z - c))))
      by exact (Rmult_le_pos _ _ M0 (Rmult_le_pos _ _ hr0 (Rlt_le_incl _ _ Pinv))).
    assert (Prho : 0 ≤ Cmod (z - c) / r)
      by exact (Rmult_le_pos _ _ Nu (Rlt_le_incl _ _ (Rinv_pos _ hr))).
    assert (Lrho : Cmod (z - c) / r < 1).
    { pose proof (Rmult_lt_compat_r _ _ _ (Rinv_pos _ hr) hz) as Q.
      refine (Rlt_rewrite_r _ Q). cfield_lra. }
    refine (C_infinite_sum_of_bound _ X _ _ Ka Prho Lrho (fun n => _) eps he).
    pose proof (analytic_remainder f c z r hr hz a ha X hI n) as Rm.
    pose proof (Ccircle_integral_bound _ c r _ hr0 _ Rm
                  (remainder_bound f c z r M hr hz M0 HM (S n))) as Bd.
    pose proof pi_pos as Pp. pose proof Rlt_0_2 as P2.
    pose proof (Rmult_lt_0_compat _ _ P2 Pp) as Q.
    rewrite !Cmod_mult, Cmod_C_of_R, (Rabs_right _ (Rlt_le_incl _ _ Q)), Cmod_Ci in Bd.
    refine (Rmult_le_reg_l _ _ _ Q _).
    refine (Rle_rewrite_l _ (Rle_rewrite_r _ Bd)); cring_paths.
  Qed.

  Theorem holomorphic_analytic `{lem : ExcludedMiddle} `{ua : Univalence}
    (f f' : C -> C) (c : C) (R0 r : R) (hr : 0 < r) (hrR : r < R0)
    (hf : holomorphic_on (Cdisc c R0) f f') (a : nat -> C)
    (ha : forall k, has_path_integral (fun z => f z / npow (z - c) (S k)) (Ccircle c r)
            (Ccircle' r) 0 (2 * pi) (C_of_R (2 * pi) * Ci * a k))
    (z : C) (hz : Cmod (z - c) < r)
    : C_infinite_sum (C_ps_term a (z - c)) (f z).
  Proof.
    pose proof (Rlt_le_incl _ _ hr) as hr0.
    assert (din : forall t, Cdisc c R0 (Ccircle c r t)).
    { intro t. unfold Cdisc. rewrite (Ccircle_dist c r t hr0). exact hrR. }
    exact (Ccircle_series_inside f c r hr
             (fun t _ _ => C_derivable_continuous _ _ _ (hf _ (din t))) a ha z hz _
             (cauchy_integral_formula f f' c R0 r hrR hf z hz)).
  Qed.
End Analytic.
