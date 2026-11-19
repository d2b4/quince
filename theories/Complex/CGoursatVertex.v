(** Goursat's theorem for a triangle with the exceptional point [p] as a vertex,
    where [f] is holomorphic on a disc except at [p] and continuous at [p]. Away
    from [p] the triangle lies in a half ball missing [p], where
    Complex/CGoursatConvex applies. So a small triangle is cut off at [p], whose
    integral is at most its perimeter times a bound of [f]. If the three points
    are collinear the integral is zero already.

    Original. Cutting the point out is the row's hint's suggestion; T. Tao, Math
    246A, Notes 3 (2016-10-02), Theorem 8, read in the page's text, has no
    exceptional point. The collinear case and the half ball are written here.

    Contents:
    1. Away from [p]
    2. The collinear case
    3. Cutting off a small triangle

    Layer: Complex.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Complex ComplexModulus.
From Quince.Complex Require Import CLimit CDerivative CSegment CSegmentSplit CTriangle
  CGoursatConvex CHalfBall.
Local Open Scope hierarchy_scope.

Section Exceptional.
  Context (f f' : C -> C) (c p : C) (r : R).

  Local Notation D := (Cdisc c r).

  Lemma disc_continuous `{lem : ExcludedMiddle} `{ua : Univalence}
      (hf : forall z, Cdisc c r z -> z <> p -> C_derivable_pt_lim f z (f' z))
      (hp : C_continuous_at f p) (z : C) (hz : D z) : C_continuous_at f z.
  Proof.
    destruct (C_decpaths z p) as [q | n].
    - rewrite q. exact hp.
    - exact (C_derivable_continuous f z _ (hf z hz n)).
  Qed.

  Let conv `{lem : ExcludedMiddle} `{ua : Univalence} := fun a b t ha hb t0 t1 => Cdisc_convex c a b r t ha hb t0 t1.

  (** * 1. Away from [p] *)

  (** Inside a ball smaller than the disc, on one side of a line missing [p]. *)
  Lemma goursat_off `{lem : ExcludedMiddle} `{ua : Univalence}
      (hf : forall z, Cdisc c r z -> z <> p -> C_derivable_pt_lim f z (f' z))
      (rho al ga ka : R) (hrho : rho < r)
    (hsep : forall z, ball_side c p rho al ga ka z -> z <> p)
    (a b e I : C) (ha : ball_side c p rho al ga ka a) (hb : ball_side c p rho al ga ka b)
    (he : ball_side c p rho al ga ka e) (hI : has_triangle_integral f a b e I) : I = 0.
  Proof.
    refine (goursat_convex f (ball_side c p rho al ga ka)
              (fun a b t ha hb t0 t1 => ball_side_convex c p rho al ga ka a b t ha hb t0 t1)
              (fun u l hu hl => ball_side_closed c p rho al ga ka u l hu hl)
              (fun z hz => (f' z; hf z _ (hsep z hz))) a b e I ha hb he hI).
    exact (Rle_lt_trans _ _ _ (fst hz) hrho).
  Qed.

  Local Notation hcD hf hp := (disc_continuous hf hp).

  (** * 2. The collinear case *)

  Lemma vertex_collinear `{lem : ExcludedMiddle} `{ua : Univalence}
      (hf : forall z, Cdisc c r z -> z <> p -> C_derivable_pt_lim f z (f' z))
      (hp : C_continuous_at f p) (v w I1 I2 I3 : C) (dp : D p) (dv : D v) (dw : D w)
    (h1 : has_segment_integral f p v I1) (h2 : has_segment_integral f v w I2)
    (h3 : has_segment_integral f w p I3)
    (cross : Re (v - p) * Im (w - p) - Im (v - p) * Re (w - p) = 0)
    : I1 + I2 + I3 = 0.
  Proof.
    destruct (C_decpaths (v - p) 0) as [z | nz].
    - refine (segment_collinear_at f D conv (hcD hf hp) p v w (w - p) 0 1 _ _ _ dp dv dw _ _ h1 h2 h3).
      + rewrite (line_0 p w).
        transitivity (v - p + p); [cring_paths | rewrite z; cring_paths].
      + exact (line_1 p w)^.
    - pose proof (Cmod_pos _ nz) as Pm.
      pose proof (Rmult_lt_0_compat _ _ Pm Pm) as Pn. rewrite Cmod_sq in Pn.
      destruct (collinear_param _ _ _ _ _ Pn idpath cross) as [ex ey].
      set (t := (Re (v - p) * Re (w - p) + Im (v - p) * Im (w - p)) / C_norm_sq (v - p)) in ex, ey.
      refine (segment_collinear_at f D conv (hcD hf hp) p v w (v - p) 1 t _ _ _ dp dv dw (line_1 p v)^ _
                h1 h2 h3).
      apply path_C.
      + transitivity (Re p + Re (w - p)); [cbn; cring_paths |].
        transitivity (Re p + t * Re (v - p)); [rewrite ex; reflexivity | cbn; cring_paths].
      + transitivity (Im p + Im (w - p)); [cbn; cring_paths |].
        transitivity (Im p + t * Im (v - p)); [rewrite ey; reflexivity | cbn; cring_paths].
  Qed.

  (** * 3. Cutting off a small triangle *)

  Lemma vertex_cut `{lem : ExcludedMiddle} `{ua : Univalence}
      (hf : forall z, Cdisc c r z -> z <> p -> C_derivable_pt_lim f z (f' z))
      (hp : C_continuous_at f p) (v w I1 I2 I3 : C) (dp : D p) (dv : D v) (dw : D w)
    (h1 : has_segment_integral f p v I1) (h2 : has_segment_integral f v w I2)
    (h3 : has_segment_integral f w p I3)
    (cross : Re (v - p) * Im (w - p) - Im (v - p) * Re (w - p) <> 0)
    : I1 + I2 + I3 = 0.
  Proof.
    apply Cmod_zero_eq. apply Rle_antisym; [| exact (Cmod_nonneg _)].
    apply Rle_of_le_plus. intros eps heps.
    (* [f] is bounded near [p] *)
    refine (Trunc_rec _ (hp 1 Rlt_0_1)). intros [del [Pdel Hdel]].
    pose (M := Cmod (f p) + 1).
    assert (PM : 0 < M) by exact (Cmod_plus_1_pos (f p)).
    assert (bdd : forall z, Cmod (z - p) < del -> Cmod (f z) ≤ M).
    { intros z hz. destruct (C_decpaths z p) as [q | n].
      - rewrite q. unfold M. pose proof Rlt_0_1. linarith.
      - pose proof (Hdel z n hz) as A. cbn beta in A.
        pose proof (Cmod_triang_inv (f z) (f p)) as B. unfold M. linarith. }
    pose (B := v - p). pose (W := w - p).
    pose proof (Cmod_nonneg B) as nB. pose proof (Cmod_nonneg W) as nW.
    pose proof (Cmod_nonneg (W - B)) as nWB.
    pose (Q := Cmod B + Cmod W + 1).
    assert (PQ : 0 < Q) by (unfold Q; pose proof Rlt_0_1; linarith).
    pose (L := Cmod B + Cmod (W - B) + Cmod W).
    assert (nL : 0 ≤ L) by (unfold L; linarith).
    pose (K := M * L + 1).
    assert (PK : 0 < K).
    { unfold K. pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ PM) nL). pose proof Rlt_0_1. linarith. }
    pose proof (Rhalf_pos _ Pdel) as Pd2. pose proof Rlt_0_2 as P2.
    pose (s := Rmin 1 (Rmin (del / 2 / Q) (eps / K))).
    assert (Ps : 0 < s).
    { exact (Rmin_pos _ _ Rlt_0_1 (Rmin_pos _ _ (Rdiv_pos _ _ Pd2 PQ) (Rdiv_pos _ _ heps PK))). }
    assert (s0 : 0 ≤ s) by exact (Rlt_le_incl _ _ Ps).
    assert (s1 : s ≤ 1) by exact (Rmin_l _ _).
    assert (s2 : s * Q ≤ del / 2).
    { pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ PQ)
                    (Rle_trans _ _ _ (Rmin_r _ _) (Rmin_l _ _) : s ≤ del / 2 / Q)) as A.
      assert (e : del / 2 / Q * Q = del / 2) by cfield_lra.
      rewrite e in A. exact A. }
    assert (s3 : s * K ≤ eps).
    { pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ PK)
                    (Rle_trans _ _ _ (Rmin_r _ _) (Rmin_r _ _) : s ≤ eps / K)) as A.
      assert (e : eps / K * K = eps) by cfield_lra.
      rewrite e in A. exact A. }
    (* the small triangle's corners *)
    pose (x := Csegment p v s). pose (y := Csegment w p (1 - s)).
    assert (t0 : 0 ≤ 1 - s) by linarith.
    assert (t1 : 1 - s ≤ 1) by linarith.
    assert (dx : D x) by exact (conv _ _ _ dp dv s0 s1).
    assert (dy : D y) by exact (conv _ _ _ dw dp t0 t1).
    assert (ex : x - p = C_of_R s * B).
    { apply path_C; unfold x, B; cbn; cring_paths. }
    assert (ey : y - p = C_of_R s * W).
    { apply path_C; unfold y, W; cbn; cring_paths. }
    assert (exy : y - x = C_of_R s * (W - B)).
    { apply path_C; unfold x, y, W, B; cbn; cring_paths. }
    assert (ms : forall z, Cmod (C_of_R s * z) = s * Cmod z).
    { intro z. rewrite Cmod_mult, Cmod_C_of_R, (Rabs_pos_eq _ s0). reflexivity. }
    (* the half ball *)
    destruct (line_coeffs _ _ _ _ _ idpath cross) as [lB lW].
    set (al := (Im (w - p) - Im (v - p)) / (Re (v - p) * Im (w - p) - Im (v - p) * Re (w - p))) in lB, lW.
    set (ga := (Re (v - p) - Re (w - p)) / (Re (v - p) * Im (w - p) - Im (v - p) * Re (w - p))) in lB, lW.
    pose (rho := Rmax (Cmod (p - c)) (Rmax (Cmod (v - c)) (Cmod (w - c)))).
    assert (hrho : rho < r) by exact (Rmax_lub_lt _ _ _ dp (Rmax_lub_lt _ _ _ dv dw)).
    assert (rp : Cmod (p - c) ≤ rho) by exact (Rmax_l _ _).
    assert (rv : Cmod (v - c) ≤ rho) by exact (Rle_trans _ _ _ (Rmax_l _ _) (Rmax_r _ _)).
    assert (rw : Cmod (w - c) ≤ rho) by exact (Rle_trans _ _ _ (Rmax_r _ _) (Rmax_r _ _)).
    pose (X := ball_side c p rho al ga s).
    assert (scale : forall z, al * Re (C_of_R s * z) + ga * Im (C_of_R s * z)
                              = s * (al * Re z + ga * Im z)).
    { intro z. cbn. cring_paths. }
    assert (Xv : X v).
    { refine (rv, _). rewrite lB. exact s1. }
    assert (Xw : X w).
    { refine (rw, _). rewrite lW. exact s1. }
    assert (Xx : X x).
    { refine (Csegment_mod_le _ _ _ _ _ s0 s1 rp rv, _).
      rewrite ex, scale. change (s ≤ s * (al * Re (v - p) + ga * Im (v - p))). rewrite lB.
      apply Rle_of_eq. cring_paths. }
    assert (Xy : X y).
    { refine (Csegment_mod_le _ _ _ _ _ t0 t1 rw rp, _).
      rewrite ey, scale. change (s ≤ s * (al * Re (w - p) + ga * Im (w - p))). rewrite lW.
      apply Rle_of_eq. cring_paths. }
    assert (sep : forall z, X z -> z <> p).
    { intros z [_ hz] q. rewrite q in hz.
      assert (e0 : al * Re (p - p) + ga * Im (p - p) = 0) by (cbn; cring_paths).
      rewrite e0 in hz. exact (Rlt_irrefl 0 (Rlt_le_trans _ _ _ Ps hz)). }
    (* the integrals *)
    pose (ex' := convex_segment_exists f D conv (hcD hf hp)).
    destruct (ex' p x dp dx) as [Jpx hpx]. destruct (ex' x y dx dy) as [Jxy hxy].
    destruct (ex' y p dy dp) as [Jyp hyp]. destruct (ex' x v dx dv) as [Jxv hxv].
    destruct (ex' w x dw dx) as [Jwx hwx]. destruct (ex' x w dx dw) as [Jxw hxw].
    destruct (ex' w y dw dy) as [Jwy hwy]. destruct (ex' y x dy dx) as [Jyx hyx].
    pose proof (segment_split f D conv (hcD hf hp) p v s _ _ _ dp dv s0 s1 hpx hxv h1) as E1.
    pose proof (segment_split f D conv (hcD hf hp) w p (1 - s) _ _ _ dw dp t0 t1 hwy hyp h3) as E3.
    pose proof (segment_reverse f D conv (hcD hf hp) x w _ _ dx dw hxw hwx) as R1.
    pose proof (segment_reverse f D conv (hcD hf hp) x y _ _ dx dy hxy hyx) as R2.
    pose proof (goursat_off hf rho al ga s hrho sep x v w _ Xx Xv Xw
                  (Jxv; (I2; (Jwx; (hxv, h2, hwx, idpath))))) as T1.
    pose proof (goursat_off hf rho al ga s hrho sep x w y _ Xx Xw Xy
                  (Jxw; (Jwy; (Jyx; (hxw, hwy, hyx, idpath))))) as T2.
    assert (e : I1 + I2 + I3 = (Jxv + I2 + Jwx) + (Jxw + Jwy + Jyx) + (Jpx + Jxy + Jyp)).
    { rewrite E1, E3, R1, R2. cring_paths. }
    rewrite e, T1, T2.
    assert (e0 : 0 + 0 + (Jpx + Jxy + Jyp) = Jpx + Jxy + Jyp) by cring_paths.
    rewrite e0.
    (* the small triangle's integral *)
    assert (sQ : s * Q < del).
    { pose proof (Rhalf_sum del). linarith. }
    assert (small : forall a b J, Cmod (a - p) ≤ s * Q -> Cmod (b - p) ≤ s * Q
                    -> has_segment_integral f a b J -> Cmod J ≤ M * Cmod (b - a)).
    { intros a b J ha hb hJ.
      exact (segment_bound f a b J M hJ (fun t t2 t3 =>
               bdd _ (Rle_lt_trans _ _ _ (Csegment_mod_le a b p _ t t2 t3 ha hb) sQ))). }
    assert (B1 : Cmod B ≤ Q) by (unfold Q; pose proof Rlt_0_1; linarith).
    assert (B2 : Cmod W ≤ Q) by (unfold Q; pose proof Rlt_0_1; linarith).
    assert (np : Cmod (p - p) ≤ s * Q).
    { rewrite Cmod_sub_self. exact (Rmult_le_pos _ _ s0 (Rlt_le_incl _ _ PQ)). }
    assert (nx : Cmod (x - p) ≤ s * Q).
    { rewrite ex, ms. exact (Rmult_le_compat_l _ _ _ s0 B1). }
    assert (ny : Cmod (y - p) ≤ s * Q).
    { rewrite ey, ms. exact (Rmult_le_compat_l _ _ _ s0 B2). }
    pose proof (small _ _ _ np nx hpx) as A1. rewrite ex, ms in A1.
    pose proof (small _ _ _ nx ny hxy) as A2. rewrite exy, ms in A2.
    pose proof (small _ _ _ ny np hyp) as A3. rewrite Cmod_swap, ey, ms in A3.
    pose proof (Cmod_triangle (Jpx + Jxy) Jyp) as T3.
    pose proof (Cmod_triangle Jpx Jxy) as T4.
    assert (eK : M * (s * Cmod B) + M * (s * Cmod (W - B)) + M * (s * Cmod W) + s = s * K).
    { unfold K, L. cring_paths. }
    linarith.
  Qed.

  Lemma vertex_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      (hf : forall z, Cdisc c r z -> z <> p -> C_derivable_pt_lim f z (f' z))
      (hp : C_continuous_at f p) (v w I1 I2 I3 : C) (dp : D p) (dv : D v) (dw : D w)
    (h1 : has_segment_integral f p v I1) (h2 : has_segment_integral f v w I2)
    (h3 : has_segment_integral f w p I3) : I1 + I2 + I3 = 0.
  Proof.
    destruct (R_decpaths (Re (v - p) * Im (w - p) - Im (v - p) * Re (w - p)) 0) as [q | q].
    - exact (vertex_collinear hf hp v w I1 I2 I3 dp dv dw h1 h2 h3 q).
    - exact (vertex_cut hf hp v w I1 I2 I3 dp dv dw h1 h2 h3 q).
  Qed.
End Exceptional.
