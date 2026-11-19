(** The core of Goursat's theorem: on a closed convex set where [f] has a
    derivative at every point, the integral round a triangle is zero. The
    nested triangles of Complex/CGoursatNested converge to a point of the set;
    near it [f] is its linear part up to [ε] times the distance, and the linear
    part has a primitive. So [|I| ≤ K ε] for every [ε > 0], with no contradiction.

    Original. T. Tao, Math 246A, Notes 3 (2016-10-02), Theorem 8, read in the
    page's text, for the argument.

    Contents:
    1. Near the limit point
    2. The theorem

    Layer: Complex.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Complex ComplexModulus ComplexCauchy.
From Quince.Complex Require Import CLimit CDerivative CPathIntegral CSegment CSegmentSplit
  CTriangle CGoursatNested.
Local Open Scope hierarchy_scope.

(** * 1. Near the limit point *)

Lemma derivative_near `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : C -> C) (z0 l : C) (eps : R) (heps : 0 < eps)
  (hd : C_derivable_pt_lim f z0 l)
  : merely {r : R & prod (0 < r) (forall z, Cmod (z - z0) < r
      -> Cmod (f z - (f z0 + l * (z - z0))) ≤ eps * Cmod (z - z0))}.
Proof.
  refine (Trunc_rec _ (hd eps heps)). intros [r [Hr H]].
  apply tr. exists r. refine (Hr, fun z Hz => _).
  destruct (C_decpaths z z0) as [p | n].
  - destruct p.
    assert (e : z - (z + l * (z - z)) = 0 - l * (z - z)) by cring_paths.
    assert (e0 : z - z = 0) by cring_paths.
    assert (e1 : f z - (f z + l * (z - z)) = 0).
    { rewrite e0. cring_paths. }
    rewrite e1, e0, Cmod_0. assert (k : eps * Cmod 0 = 0) by (rewrite Cmod_0; cring_paths).
    rewrite Cmod_0 in k. rewrite k. exact (Rle_refl 0).
  - assert (nh : z - z0 <> 0).
    { intro e. apply n. transitivity (z - z0 + z0); [cring_paths | rewrite e; cring_paths]. }
    assert (ez : z0 + (z - z0) = z) by cring_paths.
    assert (h0 : z - z0 - 0 = z - z0) by cring_paths.
    pose proof (H (z - z0) nh ltac:(rewrite h0; exact Hz)) as Q.
    cbn beta in Q. rewrite ez in Q.
    assert (e : f z - (f z0 + l * (z - z0)) = ((f z - f z0) / (z - z0) - l) * (z - z0)).
    { transitivity ((f z - f z0) / (z - z0) * (z - z0) - l * (z - z0));
        [rewrite (Cdiv_mult_cancel _ _ nh); cring_paths | cring_paths]. }
    rewrite e, Cmod_mult.
    exact (Rmult_le_compat_r _ _ _ (Cmod_nonneg _) (Rlt_le_incl _ _ Q)).
Qed.

(** The linear part has a primitive. *)
Definition linear_primitive `{lem : ExcludedMiddle} `{ua : Univalence} (c l z0 z : C) : C
  := c * z + l * (C_of_R (1 / 2) * ((z - z0) * (z - z0))).

Example linear_primitive_at `{lem : ExcludedMiddle} `{ua : Univalence}
    (c l z0 : C) : linear_primitive c l z0 z0 = c * z0.
Proof. apply path_C; cbn; cring_paths. Qed.

Lemma linear_primitive_derivable `{lem : ExcludedMiddle} `{ua : Univalence} (c l z0 z : C)
  : C_derivable_pt_lim (linear_primitive c l z0) z (c + l * (z - z0)).
Proof.
  pose proof (C_derivable_pt_lim_minus _ _ z _ _ (C_derivable_pt_lim_id z)
                (C_derivable_pt_lim_const z0 z)) as L.
  pose proof (C_derivable_pt_lim_plus _ _ z _ _
                (C_derivable_pt_lim_scal c _ z _ (C_derivable_pt_lim_id z))
                (C_derivable_pt_lim_scal l _ z _ (C_derivable_pt_lim_scal (C_of_R (1 / 2)) _ z _
                   (C_derivable_pt_lim_mult _ _ z _ _ L L)))) as Q.
  refine (C_limit_value _ _ _ _ _ Q).
  pose proof Rlt_0_2 as P2.
  apply path_C; cbn; cfield_lra.
Qed.

Lemma linear_part_continuous `{lem : ExcludedMiddle} `{ua : Univalence} (c l z0 z : C)
  : C_continuous_at (fun w => c + l * (w - z0)) z.
Proof.
  refine (C_derivable_continuous _ z _ (C_derivable_pt_lim_plus _ _ z _ _
            (C_derivable_pt_lim_const c z)
            (C_derivable_pt_lim_scal l _ z _ (C_derivable_pt_lim_minus _ _ z _ _
               (C_derivable_pt_lim_id z) (C_derivable_pt_lim_const z0 z))))).
Qed.

Section Near.
  Context (f : C -> C) (z0 l : C) (eps e r : R) (heps : 0 < eps) (he : 3 * e < r).

  Let A `{lem : ExcludedMiddle} `{ua : Univalence} : C -> C := linear_primitive (f z0) l z0.

  Lemma segment_near `{lem : ExcludedMiddle} `{ua : Univalence}
      (Hr : forall z, Cmod (z - z0) < r
          -> Cmod (f z - (f z0 + l * (z - z0))) ≤ eps * Cmod (z - z0))
      (x y J : C) (hx : Cmod (x - z0) ≤ 3 * e) (hy : Cmod (y - z0) ≤ 3 * e)
    (hxy : Cmod (y - x) ≤ e) (hJ : has_segment_integral f x y J)
    : Cmod (J - (A y - A x)) ≤ eps * (3 * e) * e.
  Proof.
    pose proof (segment_primitive A (fun w => f z0 + l * (w - z0)) x y
                  (fun t _ _ => linear_primitive_derivable _ _ _ _)
                  (fun t _ _ => linear_part_continuous _ _ _ _)) as LP.
    pose proof (path_integral_linear f (fun w => f z0 + l * (w - z0)) (- 1) _ _ 0 1 _ _ hJ LP) as G.
    assert (eJ : J + - 1 * (A y - A x) = J - (A y - A x)) by cring_paths.
    rewrite eJ in G.
    assert (He : 0 ≤ e) by exact (Rle_trans _ _ _ (Cmod_nonneg _) hxy).
    assert (Pe : 0 ≤ eps * (3 * e)).
    { refine (Rmult_le_pos _ _ (Rlt_le_incl _ _ heps) _). linarith. }
    refine (Rle_trans _ _ _ (segment_bound _ _ _ _ (eps * (3 * e)) G (fun t t0 t1 => _)) _).
    - pose proof (Csegment_mod_le x y z0 _ t t0 t1 hx hy) as D.
      cbn beta.
      assert (ek : forall w v : C, w + - 1 * v = w - v) by (intros; cring_paths).
      rewrite ek.
      refine (Rle_trans _ _ _ (Hr _ (Rle_lt_trans _ _ _ D he)) _).
      exact (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ heps) D).
    - exact (Rmult_le_compat_l _ _ _ Pe hxy).
  Qed.

  Lemma triangle_near `{lem : ExcludedMiddle} `{ua : Univalence}
      (Hr : forall z, Cmod (z - z0) < r
          -> Cmod (f z - (f z0 + l * (z - z0))) ≤ eps * Cmod (z - z0))
      (a b c I : C)
    (ha : Cmod (a - z0) ≤ 3 * e) (hb : Cmod (b - z0) ≤ 3 * e) (hc : Cmod (c - z0) ≤ 3 * e)
    (hs : sides_le a b c e) (hI : has_triangle_integral f a b c I)
    : Cmod I ≤ eps * (9 * (e * e)).
  Proof.
    destruct hI as [I1 [I2 [I3 [[[h1 h2] h3] eI]]]].
    destruct hs as [[sab sbc] sca].
    rewrite Cmod_swap in sab. rewrite Cmod_swap in sbc. rewrite Cmod_swap in sca.
    pose proof (segment_near Hr a b I1 ha hb sab h1) as B1.
    pose proof (segment_near Hr b c I2 hb hc sbc h2) as B2.
    pose proof (segment_near Hr c a I3 hc ha sca h3) as B3.
    assert (e0 : I = (I1 - (A b - A a)) + (I2 - (A c - A b)) + (I3 - (A a - A c))).
    { rewrite eI. cring_paths. }
    rewrite e0.
    pose proof (Cmod_triangle ((I1 - (A b - A a)) + (I2 - (A c - A b))) (I3 - (A a - A c))) as T1.
    pose proof (Cmod_triangle (I1 - (A b - A a)) (I2 - (A c - A b))) as T2.
    assert (e9 : eps * (9 * (e * e)) = eps * (3 * e) * e + eps * (3 * e) * e + eps * (3 * e) * e).
    { assert (e3 : (3 : R) = 1 + 1 + 1) by cring_paths.
      cring_paths. }
    rewrite e9. linarith.
  Qed.
End Near.

(** * 2. The theorem *)

Section Main.
  Context (f : C -> C) (X : C -> Type)
    (conv : forall a b t, X a -> X b -> 0 ≤ t -> t ≤ 1 -> X (Csegment a b t)).

  Theorem goursat_convex `{lem : ExcludedMiddle} `{ua : Univalence}
      (closed : forall (u : nat -> C) (l : C), (forall n, X (u n)) -> C_cv u l -> X l)
      (hd : forall z, X z -> {l : C & C_derivable_pt_lim f z l})
      (a b c I : C) (ha : X a) (hb : X b) (hc : X c)
    (hI : has_triangle_integral f a b c I) : I = 0.
  Proof.
    pose (hc' := fun z (hz : X z) => C_derivable_continuous f z _ (hd z hz).2).
    pose (d := Cmod (a - b) + Cmod (b - c) + Cmod (c - a) + 1).
    pose proof (Cmod_nonneg (a - b)) as n1. pose proof (Cmod_nonneg (b - c)) as n2.
    pose proof (Cmod_nonneg (c - a)) as n3. pose proof Rlt_0_1 as n4.
    assert (Pd : 0 < d) by (unfold d; linarith).
    assert (sd : sides_le a b c d) by (refine (_, _, _); unfold d; linarith).
    pose (s0 := Build_GState f X d a b c I ha hb hc hI sd).
    pose (gq := gseq f X conv hc' d s0).
    pose (z0 := glimit f X conv hc' d Pd s0).
    assert (Xz : X z0).
    { exact (closed _ _ (fun n => gSa (gq n)) (guide_cv f X conv hc' d Pd s0)). }
    destruct (hd z0 Xz) as [l hl].
    apply Cmod_zero_eq. apply Rle_antisym; [| exact (Cmod_nonneg _)].
    (* every [eps] *)
    assert (key : forall eps, 0 < eps -> Cmod I ≤ eps * (9 * (d * d))).
    { intros eps heps.
      refine (Trunc_rec _ (derivative_near f z0 l eps heps hl)). intros [r [Pr Hr]].
      assert (P3 : 0 < r / 3).
      { refine (Rdiv_pos _ _ Pr _). pose proof Rlt_0_2. linarith. }
      refine (Trunc_rec _ (halve_small d Pd (r / 3) P3)). intros [N HN].
      pose proof (halve_pos d Pd N) as Pe.
      assert (he : 3 * halve d N < r).
      { assert (P33 : 0 < 3) by (pose proof Rlt_0_2; linarith).
        pose proof (Rmult_lt_compat_l _ _ _ P33 HN) as K.
        assert (e3 : 3 * (r / 3) = r).
        { assert (Pq : 0 < 1 + (1 + 1)) by (pose proof Rlt_0_2; linarith).
          pose proof Rlt_0_2 as P2. cfield_lra. }
        rewrite e3 in K. exact K. }
      destruct (vertices_near f X conv hc' d Pd s0 N) as [[va vb] vc].
      pose proof (triangle_near f z0 l eps (halve d N) r heps he Hr _ _ _ _ va vb vc
                    (gsides (gq N)) (gT (gq N))) as Near.
      pose proof (integral_scale f X conv hc' d Pd s0 N) as Sc.
      change (Cmod I * (halve d N * halve d N) ≤ Cmod (gI (gq N)) * (d * d)) in Sc.
      pose proof (Rmult_lt_0_compat _ _ Pe Pe) as Pee.
      pose proof (Rmult_lt_0_compat _ _ Pd Pd) as Pdd.
      refine (Rmult_le_reg_r _ _ _ Pee _).
      refine (Rle_trans _ _ _ Sc _).
      refine (Rle_rewrite_r _ (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ Pdd) Near)).
      cring_paths. }
    apply Rle_of_le_plus. intros eps heps.
    assert (Pn : 0 < 9 * (d * d)).
    { refine (Rmult_lt_0_compat _ _ _ (Rmult_lt_0_compat _ _ Pd Pd)).
      pose proof Rlt_0_2. linarith. }
    pose proof (key (eps / (9 * (d * d))) (Rdiv_pos _ _ heps Pn)) as K.
    assert (e : forall k : R, 0 < k -> eps / k * k = eps) by (intros k pk; cfield_lra).
    rewrite (e _ Pn) in K. linarith.
  Qed.
End Main.
