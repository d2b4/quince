(** The winding number of a circle about a point inside it: the integral of
    [1 / (z - w)] around the circle of centre [c] and radius [r] is [2πi] for
    every [w] with [|w - c| < r], not only for [w = c] ([winding_circle]).

    Original. The value at the centre is CCircle's [Ccircle_integral_inv]. The
    argument for the other points is written here, and differs from the
    parameter derivative the hint proposed: since [1 / (z - w)²] has a primitive
    along the circle, two such integrals differ by at most a constant times
    [|w₁ - w₂|²] ([winding_quadratic]). The midpoint of [w₁] and [w₂] then halves
    the constant ([winding_halve]), so the difference is zero.

    Contents:
    1. Points of the circle are away from the points inside
    2. The integrals exist, and that of the square is zero
    3. The quadratic bound
    4. Halving the constant, and the winding number

    Layer: Complex/ (above Analysis/).

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import List Notations Field CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences TrigSeries TrigIdentities Pi Complex ComplexModulus.
From Quince.Complex Require Import CLimit CLimitAlgebra CDerivative CDerivativeRational CIntegral CPath
  CPathIntegral CPathPrimitive CCircle CGoursatNested.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

Section Winding.

  (** * 1. Points of the circle are away from the points inside *)

  Lemma Ccircle_dist `{lem : ExcludedMiddle} `{ua : Univalence}
    (c : C) (r t : R) (hr : 0 ≤ r) : Cmod (Ccircle c r t - c) = r.
  Proof.
    rewrite Ccircle_sub, Cmod_mult, Cmod_C_of_R, (Rabs_right r hr).
    assert (e : cos t * cos t + sin t * sin t = 1).
    { refine (_ @ sin2_cos2 t). cring_paths. }
    rewrite (Cmod_unit _ _ e). cring_paths.
  Qed.

  (** The circle misses a point at another distance from its centre; the centre,
      the points inside and the points outside are its cases. *)
  Lemma Ccircle_misses `{lem : ExcludedMiddle} `{ua : Univalence}
    (c p : C) (r t : R) (hr : 0 ≤ r) (hp : Cmod (p - c) <> r)
    : Ccircle c r t <> p.
  Proof.
    intro e. apply hp. rewrite <- e. exact (Ccircle_dist c r t hr).
  Qed.

  Lemma Ccircle_center_neq `{lem : ExcludedMiddle} `{ua : Univalence}
    (p : C) (s t : R) (hs : 0 < s) : Ccircle p s t <> p.
  Proof.
    refine (Ccircle_misses p p s t (Rlt_le_incl _ _ hs) _). rewrite Cmod_sub_self.
    intro e. rewrite e in hs. exact (Rlt_irrefl _ hs).
  Qed.

  Lemma Ccircle_away `{lem : ExcludedMiddle} `{ua : Univalence}
    (c w : C) (r rho t : R) (hr : 0 ≤ r) (hw : Cmod (w - c) ≤ rho)
    : r - rho ≤ Cmod (Ccircle c r t - w).
  Proof.
    pose proof (Cmod_triangle (Ccircle c r t - w) (w - c)) as T.
    assert (e : Ccircle c r t - w + (w - c) = Ccircle c r t - c) by cring_paths.
    rewrite e, (Ccircle_dist c r t hr) in T. linarith.
  Qed.

  Lemma Ccircle_sub_neq `{lem : ExcludedMiddle} `{ua : Univalence}
    (c w : C) (r t : R) (hw : Cmod (w - c) < r) : Ccircle c r t - w <> 0.
  Proof.
    pose proof (Cmod_nonneg (w - c)) as N. apply C_sub_neq.
    refine (Ccircle_misses c w r t _ _); [linarith | intro e; rewrite e in hw; exact (Rlt_irrefl _ hw)].
  Qed.

  Lemma Ccircle_outside_neq `{lem : ExcludedMiddle} `{ua : Univalence}
    (c z : C) (r t : R) (hr : 0 ≤ r) (hz : r < Cmod (z - c))
    : Ccircle c r t - z <> 0.
  Proof.
    apply C_sub_neq.
    refine (Ccircle_misses c z r t hr _). intro e. rewrite e in hz. exact (Rlt_irrefl _ hz).
  Qed.

  (** * 2. The integrals exist, and that of the square is zero *)

  Lemma winding_exists `{lem : ExcludedMiddle} `{ua : Univalence}
    (c w : C) (r : R) (hw : Cmod (w - c) < r)
    : {I : C & has_path_integral (fun z => / (z - w)) (Ccircle c r) (Ccircle' r) 0 (2 * pi) I}.
  Proof.
    pose proof (path_integrable (fun z => / (z - w)) (Ccircle c r) (Ccircle' r) nil 0 (2 * pi)
                  (Ccircle_piecewise c r)
                  (fun t _ _ => Cinv_sub_continuous w _ (Ccircle_sub_neq c w r t hw))) as pr.
    exact (C_RiemannInt _ 0 (2 * pi) pr; (pr; idpath)).
  Qed.

  Lemma Ccircle_integral_inv_square `{lem : ExcludedMiddle} `{ua : Univalence}
    (c w : C) (r : R) (hw : Cmod (w - c) < r)
    : has_path_integral (fun z => / (z - w) * / (z - w)) (Ccircle c r) (Ccircle' r) 0 (2 * pi) 0.
  Proof.
    refine (path_integral_primitive_closed (fun z => - / (z - w)) _ _ _ 0 (2 * pi) nil
              (Ccircle_piecewise c r) (Ccircle_closed c r) _ _).
    - intros t _ _.
      pose proof (Ccircle_sub_neq c w r t hw) as n.
      pose proof (C_derivable_pt_lim_minus _ _ _ _ _ (C_derivable_pt_lim_id (Ccircle c r t))
                    (C_derivable_pt_lim_const w (Ccircle c r t))) as D.
      pose proof (C_derivable_pt_lim_neg _ _ _
                    (C_derivable_pt_lim_comp _ _ _ _ _ D (C_derivable_pt_lim_inv_id _ n))) as K.
      refine (C_limit_value _ _ _ _ _ K). cring_paths.
    - intros t _ _.
      pose proof (Cinv_sub_continuous w _ (Ccircle_sub_neq c w r t hw)) as K.
      exact (C_limit_mult _ _ _ _ _ K K).
  Qed.

  (** * 3. The quadratic bound *)

  (** With [x = 1 / (z - w₁)] and [y = 1 / (z - w₂)], the difference of the two
      integrands less its first-order term in [w₁ - w₂]. *)
  Lemma winding_algebra `{lem : ExcludedMiddle} `{ua : Univalence}
    (x y d : C) (e : x - y = d * (x * y))
    : x + -1 * y + - d * (y * y) = d * d * (x * y * y).
  Proof.
    transitivity (d * (x * y) + - d * (y * y)); [rewrite <- e; cring_paths |].
    transitivity (d * y * (x - y)); [cring_paths | rewrite e; cring_paths].
  Qed.

  Lemma Rmult3_le `{ua : Univalence} (u v w e : R) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (he1 : u ≤ e) (he2 : v ≤ e) (he3 : w ≤ e) : u * v * w ≤ e * e * e.
  Proof.
    pose proof (Rle_trans _ _ _ hu he1) as he.
    refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ hu hv) he3) _).
    refine (Rmult_le_compat_r _ _ _ he _).
    refine (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ hv he1) _).
    exact (Rmult_le_compat_l _ _ _ he he2).
  Qed.

  Lemma winding_quadratic `{lem : ExcludedMiddle} `{ua : Univalence}
    (c w1 w2 : C) (r rho : R) (I1 I2 : C) (hrho : rho < r)
    (h1 : Cmod (w1 - c) ≤ rho) (h2 : Cmod (w2 - c) ≤ rho)
    (H1 : has_path_integral (fun z => / (z - w1)) (Ccircle c r) (Ccircle' r) 0 (2 * pi) I1)
    (H2 : has_path_integral (fun z => / (z - w2)) (Ccircle c r) (Ccircle' r) 0 (2 * pi) I2)
    : Cmod (I1 - I2) ≤ Cmod (w1 - w2) * Cmod (w1 - w2)
        * (/ (r - rho) * / (r - rho) * / (r - rho) * (r * (2 * pi))).
  Proof.
    assert (pd : 0 < r - rho) by linarith.
    pose proof (Cmod_nonneg (w1 - c)) as N.
    assert (hr : 0 ≤ r) by linarith.
    assert (l1 : Cmod (w1 - c) < r) by linarith.
    assert (l2 : Cmod (w2 - c) < r) by linarith.
    pose proof (path_integral_linear _ _ (- (w1 - w2)) _ _ _ _ _ _
                  (path_integral_linear _ _ (-1) _ _ _ _ _ _ H1 H2)
                  (Ccircle_integral_inv_square c w2 r l2)) as L.
    assert (B : forall t, 0 ≤ t -> t ≤ 2 * pi ->
      Cmod (/ (Ccircle c r t - w1) + -1 * / (Ccircle c r t - w2)
            + - (w1 - w2) * (/ (Ccircle c r t - w2) * / (Ccircle c r t - w2)))
      ≤ Cmod (w1 - w2) * Cmod (w1 - w2)
        * (/ (r - rho) * / (r - rho) * / (r - rho))).
    { intros t _ _.
      pose proof (Ccircle_sub_neq c w1 r t l1) as n1.
      pose proof (Ccircle_sub_neq c w2 r t l2) as n2.
      assert (e : / (Ccircle c r t - w1) - / (Ccircle c r t - w2)
                  = (w1 - w2) * (/ (Ccircle c r t - w1) * / (Ccircle c r t - w2))).
      { rewrite (Cinv_diff _ _ n1 n2). cring_paths. }
      rewrite (winding_algebra _ _ _ e), !Cmod_mult, (Cmod_inv _ n1), (Cmod_inv _ n2).
      pose proof (Ccircle_away c w1 r rho t hr h1) as A1.
      pose proof (Ccircle_away c w2 r rho t hr h2) as A2.
      assert (P1 : 0 < Cmod (Ccircle c r t - w1)) by linarith.
      assert (P2 : 0 < Cmod (Ccircle c r t - w2)) by linarith.
      pose proof (Rinv_le_contravar _ _ pd A1) as V1.
      pose proof (Rinv_le_contravar _ _ pd A2) as V2.
      pose proof (Rlt_le_incl _ _ (Rinv_pos _ P1)) as U1.
      pose proof (Rlt_le_incl _ _ (Rinv_pos _ P2)) as U2.
      refine (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ (Cmod_nonneg _) (Cmod_nonneg _)) _).
      exact (Rmult3_le _ _ _ _ U1 U2 U2 V1 V2 V2). }
    pose proof (Ccircle_integral_bound _ c r _ hr _ L B) as K.
    assert (e : I1 + -1 * I2 + - (w1 - w2) * 0 = I1 - I2) by cring_paths.
    rewrite e in K.
    refine (Rle_rewrite_r _ K). cring_paths.
  Qed.

  (** * 4. Halving the constant, and the winding number *)

  Lemma winding_halve `{lem : ExcludedMiddle} `{ua : Univalence}
    (c : C) (r rho K : R) (hrho : rho < r)
    (hq : forall w1 w2 I1 I2, Cmod (w1 - c) ≤ rho -> Cmod (w2 - c) ≤ rho
      -> has_path_integral (fun z => / (z - w1)) (Ccircle c r) (Ccircle' r) 0 (2 * pi) I1
      -> has_path_integral (fun z => / (z - w2)) (Ccircle c r) (Ccircle' r) 0 (2 * pi) I2
      -> Cmod (I1 - I2) ≤ Cmod (w1 - w2) * Cmod (w1 - w2) * K)
    (n : nat)
    : forall w1 w2 I1 I2, Cmod (w1 - c) ≤ rho -> Cmod (w2 - c) ≤ rho
      -> has_path_integral (fun z => / (z - w1)) (Ccircle c r) (Ccircle' r) 0 (2 * pi) I1
      -> has_path_integral (fun z => / (z - w2)) (Ccircle c r) (Ccircle' r) 0 (2 * pi) I2
      -> Cmod (I1 - I2) ≤ Cmod (w1 - w2) * Cmod (w1 - w2) * halve K n.
  Proof.
    induction n as [| n IH]; [exact hq |].
    intros w1 w2 I1 I2 h1 h2 H1 H2.
    pose proof Rlt_0_2 as P2.
    assert (Ph : 0 ≤ / 2) by exact (Rlt_le_incl _ _ (Rinv_pos _ P2)).
    assert (eh : C_of_R (/ 2) + C_of_R (/ 2) = 1).
    { apply path_C; cbn; [cfield_lra | cring_paths]. }
    assert (Mh : forall z, Cmod (C_of_R (/ 2) * z) = / 2 * Cmod z).
    { intro z. rewrite Cmod_mult, Cmod_C_of_R, (Rabs_right _ Ph). reflexivity. }
    pose (h := C_of_R (/ 2)). pose (m := h * (w1 + w2)).
    assert (em : m - c = h * ((w1 - c) + (w2 - c))).
    { transitivity (h * (w1 + w2) - 1 * c); [unfold m; cring_paths |].
      unfold h in *. rewrite <- eh. cring_paths. }
    assert (hm : Cmod (m - c) ≤ rho).
    { rewrite em. unfold h. rewrite Mh.
      pose proof (Cmod_triangle (w1 - c) (w2 - c)) as T.
      assert (T2 : Cmod ((w1 - c) + (w2 - c)) ≤ 2 * rho) by linarith.
      refine (Rle_rewrite_r _ (Rmult_le_compat_l _ _ _ Ph T2)). cfield_lra. }
    assert (e1 : w1 - m = h * (w1 - w2)).
    { transitivity (1 * w1 - h * (w1 + w2)); [unfold m; cring_paths |].
      unfold h in *. rewrite <- eh. cring_paths. }
    assert (e2 : m - w2 = h * (w1 - w2)).
    { transitivity (h * (w1 + w2) - 1 * w2); [unfold m; cring_paths |].
      unfold h in *. rewrite <- eh. cring_paths. }
    pose proof (Cmod_nonneg (w1 - c)) as N.
    destruct (winding_exists c m r (Rle_lt_trans _ _ _ hm hrho)) as [J HJ].
    pose proof (IH w1 m I1 J h1 hm H1 HJ) as A.
    pose proof (IH m w2 J I2 hm h2 HJ H2) as B.
    rewrite e1 in A. rewrite e2 in B. unfold h in A, B. rewrite Mh in A, B.
    pose proof (Cmod_triangle (I1 - J) (J - I2)) as T.
    assert (e : I1 - J + (J - I2) = I1 - I2) by cring_paths.
    rewrite e in T.
    refine (Rle_trans _ _ _ T _).
    refine (Rle_rewrite_r _ (Rplus_le_compat _ _ _ _ A B)).
    cbn [halve]. cfield_lra.
  Qed.

  Theorem winding_circle `{lem : ExcludedMiddle} `{ua : Univalence}
    (c w : C) (r : R) (hw : Cmod (w - c) < r)
    : has_path_integral (fun z => / (z - w)) (Ccircle c r) (Ccircle' r) 0 (2 * pi)
        (C_of_R (2 * pi) * Ci).
  Proof.
    pose proof (Cmod_nonneg (w - c)) as N.
    assert (hr : 0 < r) by linarith.
    destruct (winding_exists c w r hw) as [I HI].
    pose proof (Ccircle_integral_inv c r hr) as J.
    assert (h0 : Cmod (c - c) ≤ Cmod (w - c)) by (rewrite Cmod_sub_self; exact N).
    assert (pd : 0 < r - Cmod (w - c)) by linarith.
    assert (pK : 0 < / (r - Cmod (w - c)) * / (r - Cmod (w - c)) * / (r - Cmod (w - c))
                     * (r * (2 * pi))).
    { pose proof (Rinv_pos _ pd) as Q.
      pose proof pi_pos as Pp. pose proof Rlt_0_2 as P2.
      exact (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ Q Q) Q)
               (Rmult_lt_0_compat _ _ hr (Rmult_lt_0_compat _ _ P2 Pp))). }
    pose proof (winding_halve c r (Cmod (w - c)) _ hw
                  (fun w1 w2 I1 I2 h1 h2 H1 H2 => winding_quadratic c w1 w2 r _ I1 I2 hw h1 h2 H1 H2))
      as Hn.
    assert (Z : Cmod (I - C_of_R (2 * pi) * Ci) = 0).
    { apply Rle_antisym; [| exact (Cmod_nonneg _)].
      apply Rle_of_le_plus. intros eps heps.
      pose proof (Rmult_le_pos _ _ (Cmod_nonneg (w - c)) (Cmod_nonneg (w - c))) as D.
      assert (PA : 0 < Cmod (w - c) * Cmod (w - c) + 1) by (pose proof Rlt_0_1; linarith).
      refine (Trunc_rec _ (halve_small _ pK _ (Rdiv_pos _ _ heps PA))). intros [M HM].
      pose proof (Hn M w c I _ (Rle_refl _) h0 HI J) as Q.
      pose proof (halve_pos _ pK M) as PH.
      pose proof (Rmult_lt_compat_l _ _ _ PA HM) as L.
      assert (e : (Cmod (w - c) * Cmod (w - c) + 1) * (eps / (Cmod (w - c) * Cmod (w - c) + 1)) = eps)
        by cfield_lra.
      rewrite e in L.
      assert (W : Cmod (w - c) * Cmod (w - c) ≤ Cmod (w - c) * Cmod (w - c) + 1)
        by (pose proof Rlt_0_1; linarith).
      pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ PH) W) as M1.
      linarith. }
    assert (e : I = C_of_R (2 * pi) * Ci).
    { transitivity ((I - C_of_R (2 * pi) * Ci) + C_of_R (2 * pi) * Ci); [cring_paths |].
      rewrite (Cmod_zero_eq _ Z). cring_paths. }
    rewrite <- e. exact HI.
  Qed.
End Winding.

Example winding_circle_at_center `{lem : ExcludedMiddle} `{ua : Univalence}
  (c : C) (r : R) (hr : 0 < r)
  : has_path_integral (fun z => / (z - c)) (Ccircle c r) (Ccircle' r) 0 (2 * pi)
      (C_of_R (2 * pi) * Ci).
Proof.
  refine (winding_circle c c r _). rewrite Cmod_sub_self. exact hr.
Qed.
