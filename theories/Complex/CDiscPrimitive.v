(** A map holomorphic on a disc, except that at one point [p] it need only be
    continuous, has a primitive there: the integral along the segment from the
    centre ([disc_primitive]). So its integral round every closed piecewise C¹
    path in the disc is zero ([cauchy_disc]).

    Original. T. Tao, Math 246A, Notes 3 (2016-10-02), Corollary 13, read in the
    page's text, for the argument on a convex set, here the disc. Of its
    statement, here are the primitive and the zero integral round a closed
    path, for piecewise C¹ paths where Tao has rectifiable curves; equal
    integrals along two paths with the same ends are not stated. M. Beck,
    G. Marchesi, D. Pixton and L. Sabalka, A First Course in Complex Analysis,
    edition 1.6 (August 2025), Theorem 4.3.4 (p. 68), read in the authors' PDF,
    states Cauchy's theorem for homotopic paths; the disc case is what follows
    here, by the primitive.

    Contents:
    1. The primitive
    2. Cauchy's theorem on a disc

    Layer: Complex.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import List Notations Field CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Complex ComplexModulus.
From Quince.Complex Require Import CLimit CDerivative CPath CPathIntegral CPathPrimitive CSegment
  CSegmentSplit CGoursatVertex CGoursat.
Local Open Scope hierarchy_scope.

Section Primitive.
  Context (f f' : C -> C) (c p : C) (r : R).

  Local Notation D := (Cdisc c r).

  Let conv `{lem : ExcludedMiddle} `{ua : Univalence} := fun a b t ha hb t0 t1 => Cdisc_convex c a b r t ha hb t0 t1.
  Local Notation hcD hf hp := (disc_continuous f f' c p r hf hp).

  (** * 1. The primitive *)

  Lemma disc_center `{lem : ExcludedMiddle} `{ua : Univalence} (z : C) (hz : D z) : D c.
  Proof.
    unfold Cdisc in *. rewrite Cmod_sub_self.
    exact (Rle_lt_trans _ _ _ (Cmod_nonneg _) hz).
  Qed.

  (** The integral from the centre, and [0] off the disc. *)
  Definition disc_integral `{lem : ExcludedMiddle} `{ua : Univalence}
      (hf : forall z, Cdisc c r z -> z <> p -> C_derivable_pt_lim f z (f' z))
      (hp : C_continuous_at f p) (z : C) : C :=
    match Rle_lt_dec r (Cmod (z - c)) with
    | inl _ => 0
    | inr hz => (convex_segment_exists f D conv (hcD hf hp) c z (disc_center z hz) hz).1
    end.

  Lemma disc_integral_spec `{lem : ExcludedMiddle} `{ua : Univalence}
      (hf : forall z, Cdisc c r z -> z <> p -> C_derivable_pt_lim f z (f' z))
      (hp : C_continuous_at f p)
      (z : C) (hz : D z) : has_segment_integral f c z (disc_integral hf hp z).
  Proof.
    unfold disc_integral. destruct (Rle_lt_dec r (Cmod (z - c))) as [q | q].
    - destruct (Rlt_irrefl _ (Rlt_le_trans _ _ _ hz q)).
    - exact (convex_segment_exists f D conv (hcD hf hp) c z (disc_center z q) q).2.
  Qed.

  (** The integral from [z] to [w] is the difference of the values, by Goursat. *)
  Lemma disc_integral_diff `{lem : ExcludedMiddle} `{ua : Univalence}
      (hf : forall z, Cdisc c r z -> z <> p -> C_derivable_pt_lim f z (f' z))
      (hp : C_continuous_at f p) (z w J : C) (hz : D z) (hw : D w)
    (hJ : has_segment_integral f z w J) : J = (disc_integral hf hp) w - (disc_integral hf hp) z.
  Proof.
    pose proof (disc_center z hz) as dc.
    destruct (convex_segment_exists f D conv (hcD hf hp) w c hw dc) as [K hK].
    pose proof (goursat f f' c p r hf hp c z w _ _ _ dc hz hw (disc_integral_spec hf hp z hz) hJ hK) as G.
    pose proof (segment_reverse f D conv (hcD hf hp) c w _ _ dc hw (disc_integral_spec hf hp w hw) hK) as R.
    rewrite R in G.
    transitivity (disc_integral hf hp z + J + - (disc_integral hf hp) w + (disc_integral hf hp w - (disc_integral hf hp) z));
      [cring_paths | rewrite G; cring_paths].
  Qed.

  Theorem disc_integral_derivable `{lem : ExcludedMiddle} `{ua : Univalence}
      (hf : forall z, Cdisc c r z -> z <> p -> C_derivable_pt_lim f z (f' z))
      (hp : C_continuous_at f p) (z : C) (hz : D z)
    : C_derivable_pt_lim (disc_integral hf hp) z (f z).
  Proof.
    intros eps heps.
    pose proof (Rhalf_pos _ heps) as P2. pose proof (Rhalf_sum eps) as S2.
    refine (Trunc_rec _ ((hcD hf hp) z hz _ P2)). intros [d1 [Pd1 H1]].
    assert (Pd2 : 0 < r - Cmod (z - c)) by (unfold Cdisc in hz; linarith).
    apply tr. exists (Rmin d1 (r - Cmod (z - c))).
    refine (Rmin_pos _ _ Pd1 Pd2, fun h nh Hh => _).
    assert (eh : h - 0 = h) by cring_paths.
    rewrite eh in Hh.
    pose proof (Rlt_le_trans _ _ _ Hh (Rmin_l _ _)) as Hh1.
    pose proof (Rlt_le_trans _ _ _ Hh (Rmin_r _ _)) as Hh2.
    pose (w := z + h).
    assert (ewz : w - z = h) by (unfold w; cring_paths).
    assert (hw : D w).
    { unfold Cdisc. assert (e : w - c = h + (z - c)) by (unfold w; cring_paths).
      rewrite e. refine (Rle_lt_trans _ _ _ (Cmod_triangle _ _) _). linarith. }
    destruct (convex_segment_exists f D conv (hcD hf hp) z w hz hw) as [J hJ].
    pose proof (disc_integral_diff hf hp z w J hz hw hJ) as E.
    pose proof (segment_const (f z) z w) as Kc.
    pose proof (path_integral_linear f (fun _ => f z) (- 1) _ _ 0 1 _ _ hJ Kc) as G.
    assert (eG : J + - 1 * (f z * w - f z * z) = J - f z * h).
    { rewrite <- ewz. cring_paths. }
    rewrite eG in G.
    assert (B : Cmod (J - f z * h) ≤ eps / 2 * Cmod (w - z)).
    { refine (segment_bound _ z w _ _ G (fun t t0 t1 => _)).
      assert (ek : f (Csegment z w t) + - 1 * f z = f (Csegment z w t) - f z) by cring_paths.
      cbn beta. rewrite ek.
      destruct (C_decpaths (Csegment z w t) z) as [q | n].
      - rewrite q, Cmod_sub_self. exact (Rlt_le_incl _ _ P2).
      - refine (Rlt_le_incl _ _ (H1 _ n _)).
        refine (Rle_lt_trans _ _ _ (Csegment_mod_le z w z (Cmod h) t t0 t1 _ _) Hh1).
        + rewrite Cmod_sub_self. exact (Cmod_nonneg _).
        + rewrite ewz. exact (Rle_refl _). }
    rewrite ewz in B.
    cbn beta.
    assert (eq : (disc_integral hf hp (z + h) - (disc_integral hf hp) z) / h - f z = (J - f z * h) / h).
    { change (z + h) with w. rewrite <- E.
      transitivity (J / h - f z * (h / h)).
      - rewrite (decfield_mult_inv h nh). cring_paths.
      - cring_paths. }
    rewrite eq, Cmod_mult, (Cmod_inv _ nh).
    pose proof (Cmod_pos _ nh) as Ph.
    pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ Ph)) B) as A.
    assert (e2 : eps / 2 * Cmod h * / Cmod h = eps / 2) by (pose proof Rlt_0_2; cfield_lra).
    rewrite e2 in A. linarith.
  Qed.

  (** * 2. Cauchy's theorem on a disc *)

  Corollary disc_primitive `{lem : ExcludedMiddle} `{ua : Univalence}
      (hf : forall z, Cdisc c r z -> z <> p -> C_derivable_pt_lim f z (f' z))
      (hp : C_continuous_at f p) : {F : C -> C & forall z, D z -> C_derivable_pt_lim F z (f z)}.
  Proof. exact (disc_integral hf hp; (disc_integral_derivable hf hp)). Qed.

  Theorem cauchy_disc `{lem : ExcludedMiddle} `{ua : Univalence}
      (hf : forall z, Cdisc c r z -> z <> p -> C_derivable_pt_lim f z (f' z))
      (hp : C_continuous_at f p)
      (g g' : R -> C) (a b : R) (ts : list R) (hg : IsPiecewiseC1 g g' a ts b)
    (hcl : g b = g a) (hin : forall t, a ≤ t -> t ≤ b -> D (g t))
    : has_path_integral f g g' a b 0.
  Proof.
    exact (path_integral_primitive_closed (disc_integral hf hp) f g g' a b ts hg hcl
             (fun t t0 t1 => (disc_integral_derivable hf hp) _ (hin t t0 t1))
             (fun t t0 t1 => (hcD hf hp) _ (hin t t0 t1))).
  Qed.
End Primitive.

(** The integral of [z] round a triangle in any disc is zero. *)
Example goursat_id `{lem : ExcludedMiddle} `{ua : Univalence} (c a b e I1 I2 I3 : C) (r : R)
  (da : Cdisc c r a) (db : Cdisc c r b) (de : Cdisc c r e)
  (h1 : has_segment_integral (fun z => z) a b I1) (h2 : has_segment_integral (fun z => z) b e I2)
  (h3 : has_segment_integral (fun z => z) e a I3) : I1 + I2 + I3 = 0
  := goursat (fun z => z) (fun _ => 1) c c r (fun z _ _ => C_derivable_pt_lim_id z)
       (C_limit_id c) a b e I1 I2 I3 da db de h1 h2 h3.
