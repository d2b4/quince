(** The integral of [f w / (w - z)] around a circle with [z] outside it, for [f]
    continuous on the circle: a series in powers of [1 / (z - c)]
    ([Ccircle_series_outside]). This is the inner half of the Laurent series.

    Original. M. Beck, G. Marchesi, D. Pixton and L. Sabalka, A First Course in
    Complex Analysis, edition 1.6 (August 2025), proof of Theorem 8.3.5
    (pp. 130-131), read in the authors' PDF on the rendered pages. Beck expands
    [1 / (w - z)] as a geometric series and integrates termwise by uniform
    convergence. Here, as in Complex/CAnalytic, the geometric sum is finite with
    its remainder written out, and the bound of an integral along the circle
    does the rest.

    Contents:
    1. The circle stays away from [z]
    2. The geometric sum on the circle
    3. The expansion

    Layer: Complex/ (above Analysis/).

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations Power CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Pow Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Pi Complex ComplexModulus ComplexSeries ComplexPowerSeries.
From Quince.Complex Require Import CLimit CDerivative CIntegral CPathIntegral CCircle CWinding
  CSeriesAlgebra CAnalytic.
Local Open Scope hierarchy_scope.

Section Outside.

  (** * 1. The circle stays away from [z] *)

  Lemma Ccircle_outside_away `{lem : ExcludedMiddle} `{ua : Univalence}
    (c z : C) (r t : R) (hr : 0 ≤ r)
    : Cmod (z - c) - r ≤ Cmod (Ccircle c r t - z).
  Proof.
    pose proof (Cmod_triang_inv (z - c) (Ccircle c r t - c)) as T.
    assert (e : z - c - (Ccircle c r t - c) = - (Ccircle c r t - z)) by cring_paths.
    rewrite e, Cmod_neg, (Ccircle_dist c r t hr) in T. linarith.
  Qed.

  Lemma Cmod_outside_neq `{lem : ExcludedMiddle} `{ua : Univalence}
    (c z : C) (r : R) (hr : 0 ≤ r) (hz : r < Cmod (z - c)) : z - c <> 0.
  Proof.
    intro e. rewrite e, Cmod_0 in hz. linarith.
  Qed.

  (** * 2. The geometric sum on the circle *)

  (** One step, with [F = f w], [U = uᵏ], [J = (1 / v)ᵏ], [iv = 1 / v] and
      [W = 1 / (u - v)]. *)
  Lemma outside_step `{lem : ExcludedMiddle} `{ua : Univalence}
    (F U J u v iv W : C) (e1 : iv * v = 1) (e2 : W * (u - v) = 1)
    : F * (u * U * (iv * J) * W) = F * (U * J * W) + iv * J * (F * U).
  Proof.
    transitivity (F * U * J * (iv * (W * (u - v)) + iv * v * W)); [cring_paths |].
    rewrite e1, e2. cring_paths.
  Qed.

  Lemma outside_remainder_step `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : C -> C) (c z : C) (r : R) (hr : 0 ≤ r)
    (hz : r < Cmod (z - c)) (n : nat) (A V : C)
    (hA : has_path_integral (fun w => f w * npow (w - c) n) (Ccircle c r) (Ccircle' r)
            0 (2 * pi) A)
    (hV : has_path_integral (fun w => f w * (npow (w - c) n * npow (/ (z - c)) n * / (w - z)))
            (Ccircle c r) (Ccircle' r) 0 (2 * pi) V)
    : has_path_integral
        (fun w => f w * (npow (w - c) (S n) * npow (/ (z - c)) (S n) * / (w - z)))
        (Ccircle c r) (Ccircle' r) 0 (2 * pi) (V + / (z - c) * npow (/ (z - c)) n * A).
  Proof.
    refine (C_has_integral_ext _ _ 0 (2 * pi) _ (fun t => _)
              (path_integral_linear _ _ (/ (z - c) * npow (/ (z - c)) n) _ _ _ _ _ _ hV hA)).
    pose proof (Ccircle_outside_neq c z r t hr hz) as nw.
    pose proof (Cmod_outside_neq c z r hr hz) as nv.
    assert (e1 : / (z - c) * (z - c) = 1).
    { pose proof (Cdiv_mult_cancel 1 _ nv) as B. refine (_ @ B). cring_paths. }
    assert (e2 : / (Ccircle c r t - z) * ((Ccircle c r t - c) - (z - c)) = 1).
    { pose proof (Cdiv_mult_cancel 1 _ nw) as B. refine (_ @ B). cring_paths. }
    pose proof (outside_step (f (Ccircle c r t)) (npow (Ccircle c r t - c) n)
                  (npow (/ (z - c)) n) (Ccircle c r t - c) (z - c) _ _ e1 e2) as G.
    change (npow (Ccircle c r t - c) (S n)) with ((Ccircle c r t - c) * npow (Ccircle c r t - c) n).
    change (npow (/ (z - c)) (S n)) with (/ (z - c) * npow (/ (z - c)) n).
    rewrite G. reflexivity.
  Qed.

  Lemma outside_remainder `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : C -> C) (c z : C) (r : R) (hr : 0 ≤ r) (hz : r < Cmod (z - c))
    (b : nat -> C)
    (hb : forall k, has_path_integral (fun w => f w * npow (w - c) k) (Ccircle c r)
            (Ccircle' r) 0 (2 * pi) (C_of_R (2 * pi) * Ci * b k))
    (Y : C)
    (hI : has_path_integral (fun w => f w / (w - z)) (Ccircle c r) (Ccircle' r) 0 (2 * pi)
            (C_of_R (2 * pi) * Ci * Y))
    (n : nat)
    : has_path_integral
        (fun w => f w * (npow (w - c) (S n) * npow (/ (z - c)) (S n) * / (w - z)))
        (Ccircle c r) (Ccircle' r) 0 (2 * pi)
        (C_of_R (2 * pi) * Ci * (Y + / (z - c) * Csum (C_ps_term b (/ (z - c))) n)).
  Proof.
    induction n as [| n IH].
    - assert (B : has_path_integral
                    (fun w => f w * (npow (w - c) 0 * npow (/ (z - c)) 0 * / (w - z)))
                    (Ccircle c r) (Ccircle' r) 0 (2 * pi) (C_of_R (2 * pi) * Ci * Y)).
      { refine (C_has_integral_ext _ _ 0 (2 * pi) _ (fun t => _) hI).
        change (npow (Ccircle c r t - c) 0) with (1 : C).
        change (npow (/ (z - c)) 0) with (1 : C). cring_paths. }
      pose proof (outside_remainder_step f c z r hr hz 0 _ _ (hb 0%nat) B) as K.
      assert (e : C_of_R (2 * pi) * Ci * Y
                  + / (z - c) * npow (/ (z - c)) 0 * (C_of_R (2 * pi) * Ci * b 0%nat)
                  = C_of_R (2 * pi) * Ci * (Y + / (z - c) * Csum (C_ps_term b (/ (z - c))) 0)).
      { rewrite Csum_0, C_ps_term_0. cbn [npow]. cring_paths. }
      rewrite e in K. exact K.
    - pose proof (outside_remainder_step f c z r hr hz (S n) _ _ (hb (S n)) IH) as K.
      assert (e : C_of_R (2 * pi) * Ci * (Y + / (z - c) * Csum (C_ps_term b (/ (z - c))) n)
                  + / (z - c) * npow (/ (z - c)) (S n) * (C_of_R (2 * pi) * Ci * b (S n))
                  = C_of_R (2 * pi) * Ci
                    * (Y + / (z - c) * Csum (C_ps_term b (/ (z - c))) (S n))).
      { rewrite Csum_S.
        change (C_ps_term b (/ (z - c)) (S n)) with (b (S n) * npow (/ (z - c)) (S n)).
        cring_paths. }
      rewrite e in K. exact K.
  Qed.

  Lemma outside_bound `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : C -> C) (c z : C) (r M : R) (hr : 0 ≤ r) (hz : r < Cmod (z - c))
    (M0 : 0 ≤ M) (hM : forall t, 0 ≤ t -> t ≤ 2 * pi -> Cmod (f (Ccircle c r t)) ≤ M)
    (n : nat) (t : R) (t1 : 0 ≤ t) (t2 : t ≤ 2 * pi)
    : Cmod (f (Ccircle c r t) * (npow (Ccircle c r t - c) n * npow (/ (z - c)) n
                                 * / (Ccircle c r t - z)))
      ≤ M * (pow (r * / Cmod (z - c)) n * / (Cmod (z - c) - r)).
  Proof.
    pose proof (Cmod_outside_neq c z r hr hz) as nv.
    pose proof (Ccircle_outside_neq c z r t hr hz) as nw.
    assert (pd : 0 < Cmod (z - c) - r) by linarith.
    assert (Pv : 0 < Cmod (z - c)) by linarith.
    pose proof (Ccircle_outside_away c z r t hr) as A.
    assert (Pw : 0 < Cmod (Ccircle c r t - z)) by linarith.
    rewrite !Cmod_mult, (Cmod_inv _ nw), !Cmod_npow, (Cmod_inv _ nv), (Ccircle_dist c r t hr),
      <- pow_mult_distrib.
    pose proof (pow_le _ n (Rmult_le_pos _ _ hr (Rlt_le_incl _ _ (Rinv_pos _ Pv)))) as Pq.
    refine (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _
              (Rmult_le_pos _ _ Pq (Rlt_le_incl _ _ (Rinv_pos _ Pw))) (hM t t1 t2)) _).
    refine (Rmult_le_compat_l _ _ _ M0 (Rmult_le_compat_l _ _ _ Pq _)).
    exact (Rinv_le_contravar _ _ pd A).
  Qed.

  (** * 3. The expansion *)

  Theorem Ccircle_series_outside `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : C -> C) (c : C) (r : R) (hr : 0 < r)
    (hf : forall t, 0 ≤ t -> t ≤ 2 * pi -> C_continuous_at f (Ccircle c r t)) (b : nat -> C)
    (hb : forall k, has_path_integral (fun w => f w * npow (w - c) k) (Ccircle c r)
            (Ccircle' r) 0 (2 * pi) (C_of_R (2 * pi) * Ci * b k))
    (z : C) (hz : r < Cmod (z - c)) (Y : C)
    (hI : has_path_integral (fun w => f w / (w - z)) (Ccircle c r) (Ccircle' r) 0 (2 * pi)
            (C_of_R (2 * pi) * Ci * Y))
    : C_infinite_sum (C_ps_term b (/ (z - c))) (- ((z - c) * Y)).
  Proof.
    pose proof (Rlt_le_incl _ _ hr) as hr0.
    pose proof (Cmod_outside_neq c z r hr0 hz) as nv.
    assert (pd : 0 < Cmod (z - c) - r) by linarith.
    assert (Pv : 0 < Cmod (z - c)) by linarith.
    pose proof (Rlt_le_incl _ _ Pv) as Pv0.
    intros eps he.
    refine (Trunc_rec _ (Ccircle_bounded f c r hr hf)).
    intros [M [M0 HM]].
    assert (Pinv : 0 < / (Cmod (z - c) - r)) by exact (Rinv_pos _ pd).
    assert (Ka : 0 ≤ Cmod (z - c) * (M * (r * / (Cmod (z - c) - r))))
      by exact (Rmult_le_pos _ _ Pv0
                  (Rmult_le_pos _ _ M0 (Rmult_le_pos _ _ hr0 (Rlt_le_incl _ _ Pinv)))).
    assert (Prho : 0 ≤ r * / Cmod (z - c))
      by exact (Rmult_le_pos _ _ hr0 (Rlt_le_incl _ _ (Rinv_pos _ Pv))).
    assert (Lrho : r * / Cmod (z - c) < 1).
    { pose proof (Rmult_lt_compat_r _ _ _ (Rinv_pos _ Pv) hz) as Q.
      refine (Rlt_rewrite_r _ Q). cfield_lra. }
    refine (C_infinite_sum_of_bound _ _ _ _ Ka Prho Lrho (fun n => _) eps he).
    pose proof (outside_remainder f c z r hr0 hz b hb Y hI n) as Rm.
    pose proof (Ccircle_integral_bound _ c r _ hr0 _ Rm
                  (outside_bound f c z r M hr0 hz M0 HM (S n))) as Bd.
    pose proof pi_pos as Pp. pose proof Rlt_0_2 as P2.
    pose proof (Rmult_lt_0_compat _ _ P2 Pp) as Q.
    rewrite !Cmod_mult, Cmod_C_of_R, (Rabs_right _ (Rlt_le_incl _ _ Q)), Cmod_Ci in Bd.
    set (A := Y + / (z - c) * Csum (C_ps_term b (/ (z - c))) n) in *.
    assert (Bd' : Cmod A ≤ M * (r * / (Cmod (z - c) - r)) * pow (r * / Cmod (z - c)) (S n)).
    { refine (Rmult_le_reg_l _ _ _ Q _).
      refine (Rle_rewrite_l _ (Rle_rewrite_r _ Bd)); cring_paths. }
    assert (e1 : / (z - c) * (z - c) = 1).
    { pose proof (Cdiv_mult_cancel 1 _ nv) as B. refine (_ @ B). cring_paths. }
    assert (e : - ((z - c) * Y) - Csum (C_ps_term b (/ (z - c))) n = - ((z - c) * A)).
    { unfold A.
      transitivity (- ((z - c) * Y) - (/ (z - c) * (z - c)) * Csum (C_ps_term b (/ (z - c))) n);
        [rewrite e1; cring_paths | cring_paths]. }
    rewrite e, Cmod_neg, Cmod_mult.
    refine (Rle_rewrite_r _ (Rmult_le_compat_l _ _ _ Pv0 Bd')). cring_paths.
  Qed.
End Outside.

Example Ccircle_series_outside_zero `{lem : ExcludedMiddle} `{ua : Univalence}
  (c z : C) (r : R) (hr : 0 < r)
  (hz : r < Cmod (z - c)) : C_infinite_sum (C_ps_term (fun _ => 0) (/ (z - c))) 0.
Proof.
  intros eps he. apply tr. exists 0%nat. intros n _.
  assert (e : forall k, Csum (C_ps_term (fun _ => 0) (/ (z - c))) k = 0).
  { intro k. induction k as [| k IH].
    - rewrite Csum_0. unfold C_ps_term. cring_paths.
    - rewrite Csum_S, IH. unfold C_ps_term. cring_paths. }
  rewrite e.
  assert (z0 : (0 : C) - 0 = 0) by cring_paths.
  rewrite z0, Cmod_0. exact he.
Qed.
