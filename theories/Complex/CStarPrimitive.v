(** Cauchy's theorem on a star-shaped open set. Let [U ⊆ C] be open and star-shaped about
    [c], and [f] holomorphic on [U]. Then [F(z) = ∫_{[c, z]} f] has [F' = f] on [U]
    ([star_integral_derivable], [star_primitive]), so [∫_γ f = 0] along every closed
    piecewise C¹ path in [U] ([cauchy_star]), and two piecewise C¹ paths in [U] with the
    same ends give the same integral ([star_path_independent]).

    Near [z ∈ U], the triangle [c], [z], [w] lies in a closed tube about the segment from [c]
    to [z] on which Goursat's theorem holds (Complex/CStarTube), so
    [F(w) - F(z) = ∫_{[z, w]} f]; then [F' z = f z] by [primitive_of_segments]: if the
    integral along each short segment from [z] is [F w - F z] and [f] is continuous at [z],
    [|F(z + h) - F(z) - f(z) h| ≤ ε |h|]. [F] is [0] off [U], by excluded middle on
    [merely (U z)].

    Written here, following T. Tao, Math 246A Notes 3, "Cauchy's theorem and its
    consequences" (2016, the web page, read 2026-11-20), Corollary 13, there for a convex
    open set and rectifiable curves, here for a star-shaped open set (Exercise 16) and
    piecewise C¹ paths; and M. Beck, G. Marchesi, D. Pixton and L. Sabalka, *A First Course
    in Complex Analysis*, edition 1.6 (August 2025), Theorem 4.2.9 and its proof, p. 66
    (rendered 2026-11-20), whose last step, (4.2), is [primitive_of_segments]. Beck's
    [F] integrates along any path from [z₀], given that closed paths integrate to [0]; here
    [F] integrates along the segment from the centre.

    Contents:
    1. A primitive from segment integrals
    2. The integral from the centre
    3. Cauchy's theorem on a star-shaped open set

    Layer: Complex.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics Truncations.Core ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import List Notations Field CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Inequalities MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Complex ComplexModulus.
From Quince.Complex Require Import CLimit CDerivative CIntegral CPath CPathIntegral CPathPrimitive
  CSegment CSegmentSplit CStarTube.

Local Open Scope hierarchy_scope.

(** * 1. A primitive from segment integrals *)

(** If the integral of [f] along each short segment from [z] is [F w − F z] and [f] is
    continuous at [z], then [F' z = f z]. *)
Lemma primitive_of_segments `{lem : ExcludedMiddle} `{ua : Univalence} (F f : C -> C) (z : C)
    (rho : R) (prho : 0 < rho) (hc : C_continuous_at f z)
    (hseg : forall w, Cmod (w - z) < rho -> has_segment_integral f z w (F w - F z))
  : C_derivable_pt_lim F z (f z).
Proof.
  intros eps heps.
  pose proof (Rhalf_pos _ heps) as P2.
  refine (Trunc_rec _ (hc _ P2)). intros [d1 [Pd1 H1]].
  apply tr. exists (Rmin d1 rho).
  refine (Rmin_pos _ _ Pd1 prho, fun h nh Hh => _).
  assert (eh : h - 0 = h) by cring_paths. rewrite eh in Hh.
  pose proof (Rlt_le_trans _ _ _ Hh (Rmin_l _ _)) as Hh1.
  pose proof (Rlt_le_trans _ _ _ Hh (Rmin_r _ _)) as Hh2.
  pose (w := z + h).
  assert (ewz : w - z = h) by (unfold w; cring_paths).
  pose proof (hseg w ltac:(rewrite ewz; exact Hh2)) as hJ.
  pose proof (segment_const (f z) z w) as Kc.
  pose proof (path_integral_linear f (fun _ => f z) (- 1) _ _ 0 1 _ _ hJ Kc) as G.
  assert (eG : F w - F z + - 1 * (f z * w - f z * z) = F w - F z - f z * h).
  { rewrite <- ewz. cring_paths. }
  rewrite eG in G.
  assert (B : Cmod (F w - F z - f z * h) ≤ eps / 2 * Cmod (w - z)).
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
  assert (eq : (F (z + h) - F z) / h - f z = (F w - F z - f z * h) / h).
  { change (z + h) with w.
    transitivity ((F w - F z) / h - f z * (h / h)).
    - rewrite (decfield_mult_inv h nh). cring_paths.
    - cring_paths. }
  rewrite eq, Cmod_mult, (Cmod_inv _ nh).
  pose proof (Cmod_pos _ nh) as Ph.
  pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ Ph)) B) as A.
  assert (e2 : eps / 2 * Cmod h * / Cmod h = eps / 2) by (pose proof Rlt_0_2; cfield_lra).
  rewrite e2 in A. pose proof (Rhalf_lt_self eps heps). linarith.
Qed.

(** * 2. The integral from the centre *)

Section Star.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}
    (U : C -> Type) (f f' : C -> C) (c : C)
    (hopen : C_open U) (hstar : C_star_shaped U c) (hf : holomorphic_on U f f').

  Lemma star_continuous (z : C) (hz : merely (U z)) : C_continuous_at f z.
  Proof.
    exact (Trunc_rec (fun u => C_derivable_continuous f z (f' z) (hf z u)) hz).
  Qed.

  (** Near [z], the integrals from the centre to [z] and [w] differ by the one from [z] to
      [w], by Goursat's theorem on a tube about the segment from [c] to [z]. *)
  Lemma star_triangle (z : C) (hz : U z)
    : merely {rho : R & prod (0 < rho)
        (prod (forall w, Cmod (w - z) < rho -> U w)
           (forall w I1 I2 I3, Cmod (w - z) < rho
            -> has_segment_integral f c z I1 -> has_segment_integral f z w I2
            -> has_segment_integral f c w I3 -> I1 + I2 = I3))}.
  Proof.
    refine (Trunc_functor (-1) _ (star_tube U c hopen hstar z hz)). intros [d [pd hd]].
    pose proof (Rhalf_pos _ pd) as p2. pose proof (Rhalf_lt_self d pd) as hlt.
    pose (T := Ctube c z (d / 2)).
    assert (inT : forall x, Cmod (x - z) ≤ d / 2 -> T x).
    { intros x hx. refine (Ctube_near c z x (d / 2) 1 (Rlt_le_incl _ _ Rlt_0_1) (Rle_refl 1) _).
      rewrite Csegment_1. exact hx. }
    assert (cT : T c).
    { refine (Ctube_near c z c (d / 2) 0 (Rle_refl 0) (Rlt_le_incl _ _ Rlt_0_1) _).
      rewrite Csegment_0, Cmod_sub_self. exact (Rlt_le_incl _ _ p2). }
    assert (contT : forall x, T x -> C_continuous_at f x).
    { intros x hx. refine (star_continuous x (Trunc_functor (-1) _ (Ctube_inside c z x _ d hlt hx))).
      intros [t [[t0 t1] k]]. exact (hd t x t0 t1 k). }
    pose (conv := fun p q s hp hq s0 s1 => Ctube_convex c z (d / 2) p q s hp hq s0 s1).
    assert (inU : forall w, Cmod (w - z) < d / 2 -> U w).
    { intros w hw. refine (hd 1 w (Rlt_le_incl _ _ Rlt_0_1) (Rle_refl 1) _).
      rewrite Csegment_1. linarith. }
    refine (d / 2; (p2, (inU, fun w I1 I2 I3 hw h1 h2 h3 => _))).
    pose proof (inT w (Rlt_le_incl _ _ hw)) as hwT.
    assert (hzT : T z) by (apply inT; rewrite Cmod_sub_self; exact (Rlt_le_incl _ _ p2)).
    destruct (convex_segment_exists f T conv contT w c hwT cT) as [K hK].
    pose proof (goursat_tube U f f' hf c z (d / 2) d hlt hd c z w (I1 + I2 + K) cT hzT hwT
                  (I1; (I2; (K; (h1, h2, hK, idpath))))) as G.
    pose proof (segment_reverse f T conv contT c w I3 K cT hwT h3 hK) as Rv.
    rewrite Rv in G.
    transitivity (I1 + I2 + - I3 + I3); [cring_paths | rewrite G; cring_paths].
  Qed.

  (** [∫_{[c, z]} f] on [U], and [0] off it. *)
  Definition star_integral (z : C) : C :=
    match LEM (merely (U z)) _ with
    | inl u => (segment_integral_exists f c z (fun t t0 t1 =>
                  star_continuous _ (Trunc_functor (-1) (fun v => hstar z t v t0 t1) u))).1
    | inr _ => 0
    end.

  Lemma star_integral_spec (z : C) (hz : merely (U z))
    : has_segment_integral f c z (star_integral z).
  Proof.
    unfold star_integral. destruct (LEM (merely (U z)) _) as [u | nu].
    - exact (segment_integral_exists f c z _).2.
    - destruct (nu hz).
  Qed.

  Theorem star_integral_derivable (z : C) (hz : U z)
    : C_derivable_pt_lim star_integral z (f z).
  Proof.
    intros eps peps. refine (Trunc_rec _ (star_triangle z hz)). intros [rho [prho [inU H]]].
    refine (primitive_of_segments star_integral f z rho prho (star_continuous z (tr hz)) _
              eps peps).
    intros w hw.
    assert (seg : forall t, 0 ≤ t -> t ≤ 1 -> C_continuous_at f (Csegment z w t)).
    { intros t t0 t1. apply star_continuous, tr, inU.
      refine (Rle_lt_trans _ _ _ (Csegment_mod_le z w z (Cmod (w - z)) t t0 t1 _ (Rle_refl _)) hw).
      rewrite Cmod_sub_self. exact (Cmod_nonneg _). }
    destruct (segment_integral_exists f z w seg) as [J hJ].
    pose proof (H w _ J _ hw (star_integral_spec z (tr hz)) hJ
                  (star_integral_spec w (tr (inU w hw)))) as E.
    assert (eJ : J = star_integral w - star_integral z) by (rewrite <- E; cring_paths).
    rewrite <- eJ. exact hJ.
  Qed.

  (** Off [U] the integral from the centre is [0]. *)
  Example star_integral_off (z : C) (nz : ~ merely (U z)) : star_integral z = 0.
  Proof.
    unfold star_integral. destruct (LEM (merely (U z)) _) as [u | _];
      [destruct (nz u) | reflexivity].
  Qed.

  (** * 3. Cauchy's theorem on a star-shaped open set *)

  Corollary star_primitive : {F : C -> C & holomorphic_on U F f}.
  Proof. exact (star_integral; star_integral_derivable). Qed.

  Theorem cauchy_star (g g' : R -> C) (a b : R) (ts : list R) (hg : IsPiecewiseC1 g g' a ts b)
      (hcl : g b = g a) (hin : forall t, a ≤ t -> t ≤ b -> U (g t))
    : has_path_integral f g g' a b 0.
  Proof.
    exact (path_integral_primitive_closed star_integral f g g' a b ts hg hcl
             (fun t t0 t1 => star_integral_derivable _ (hin t t0 t1))
             (fun t t0 t1 => star_continuous _ (tr (hin t t0 t1)))).
  Qed.

  Theorem star_path_independent (g g' k k' : R -> C) (a b a2 b2 : R) (ts ts2 : list R)
      (hg : IsPiecewiseC1 g g' a ts b) (hk : IsPiecewiseC1 k k' a2 ts2 b2)
      (hgin : forall t, a ≤ t -> t ≤ b -> U (g t)) (hkin : forall t, a2 ≤ t -> t ≤ b2 -> U (k t))
      (e0 : g a = k a2) (e1 : g b = k b2) (I J : C)
      (hI : has_path_integral f g g' a b I) (hJ : has_path_integral f k k' a2 b2 J)
    : I = J.
  Proof.
    pose proof (path_integral_primitive star_integral f g g' a b ts hg
                  (fun t t0 t1 => star_integral_derivable _ (hgin t t0 t1))
                  (fun t t0 t1 => star_continuous _ (tr (hgin t t0 t1)))) as pg.
    pose proof (path_integral_primitive star_integral f k k' a2 b2 ts2 hk
                  (fun t t0 t1 => star_integral_derivable _ (hkin t t0 t1))
                  (fun t t0 t1 => star_continuous _ (tr (hkin t t0 t1)))) as pk.
    rewrite (C_has_integral_unique _ a b I _ hI pg), (C_has_integral_unique _ a2 b2 J _ hJ pk).
    rewrite e0, e1. reflexivity.
  Qed.

End Star.
