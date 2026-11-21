(** Open and star-shaped subsets of [C], and a tube about each segment from the centre of a
    star-shaped open set, on which Goursat's theorem holds. [C_open U] gives a disc about
    each point of [U]; [C_star_shaped U c] says [U] holds the segment from [c] to each of its
    points (the same notion as Analysis/RadialIntegral's [IsStarShaped], here for
    [C -> Type] with [Csegment]). The closed tube [Ctube a b ρ] holds the points within
    [ρ + e] of the segment from [a] to [b] for every [e > 0]; it is convex
    ([Ctube_convex]), closed under limits of sequences ([Ctube_closed]), and inside every
    open tube of radius [d > ρ] ([Ctube_inside]). An open set star-shaped about [c] holds
    an open tube about the segment from [c] to each of its points ([star_tube]): near [c]
    by its disc about [c], and farther out by rescaling its disc about the end point
    ([star_rescale]). Goursat's theorem for convex sets (Complex/CGoursatConvex) then holds
    on the closed tube of half the radius ([goursat_tube]).

    Written here, following T. Tao, Math 246A Notes 3, "Cauchy's theorem and its
    consequences" (2016, the web page, read 2026-11-20), Exercise 16 (star-shaped sets) and
    Corollary 13 (Cauchy's theorem on a convex open set, through Goursat's theorem); the
    tube, which carries Corollary 13's argument from a convex set to a star-shaped one, is
    not in Tao.

    Contents:
    1. Open and star-shaped sets
    2. The closed tube about a segment
    3. A tube about each segment from the centre
    4. Goursat's theorem on a tube
    5. Example

    Layer: Complex.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics Truncations.Core ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Complex ComplexModulus ComplexCauchy.
From Quince.Complex Require Import CDerivative CSegment CTriangle CGoursatConvex.

Local Open Scope hierarchy_scope.

(** * 1. Open and star-shaped sets *)

(** Each point of [U] has a disc about it in [U]. *)
Definition C_open `{lem : ExcludedMiddle} `{ua : Univalence} (U : C -> Type) : Type
  := forall z, U z -> merely {e : R & ((0 < e) * (forall w, Cmod (w - z) < e -> U w))%type}.

(** [U] holds the segment from [c] to each of its points. *)
Definition C_star_shaped (U : C -> Type) (c : C) : Type
  := forall z t, U z -> 0 ≤ t -> t ≤ 1 -> U (Csegment c z t).

(** A disc is star-shaped about its centre, and open. *)
Example C_star_shaped_disc `{lem : ExcludedMiddle} `{ua : Univalence} (c : C) (r : R)
  : C_star_shaped (Cdisc c r) c.
Proof.
  intros z t hz t0 t1. refine (Cdisc_convex c c z r t _ hz t0 t1).
  unfold Cdisc in *. rewrite Cmod_sub_self. exact (Rle_lt_trans _ _ _ (Cmod_nonneg _) hz).
Qed.

Example C_open_disc `{lem : ExcludedMiddle} `{ua : Univalence} (c : C) (r : R)
  : C_open (Cdisc c r).
Proof.
  intros z hz. change (Cmod (z - c) < r) in hz. apply tr.
  assert (p : 0 < r - Cmod (z - c)) by linarith.
  refine (r - Cmod (z - c); (p, fun w hw => _)).
  change (Cmod (w - c) < r). assert (e : w - c = (w - z) + (z - c)) by cring_paths.
  rewrite e. refine (Rle_lt_trans _ _ _ (Cmod_triangle _ _) _). linarith.
Qed.

(** * 2. The closed tube about a segment *)

(** The points within [ρ + e] of the segment from [a] to [b], for every [e > 0]. *)
Definition Ctube `{lem : ExcludedMiddle} `{ua : Univalence} (a b : C) (rho : R) (x : C) : Type
  := forall e : R, 0 < e
     -> merely {t : R & ((0 ≤ t) * (t ≤ 1) * (Cmod (x - Csegment a b t) < rho + e))%type}.

Section Tube.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  Lemma Ctube_near (a b x : C) (rho t : R) (t0 : 0 ≤ t) (t1 : t ≤ 1)
      (hx : Cmod (x - Csegment a b t) ≤ rho)
    : Ctube a b rho x.
  Proof.
    intros e pe. apply tr. refine (t; (t0, t1, _)). linarith.
  Qed.

  Lemma Ctube_convex (a b : C) (rho : R) (x y : C) (s : R) (hx : Ctube a b rho x)
      (hy : Ctube a b rho y) (s0 : 0 ≤ s) (s1 : s ≤ 1)
    : Ctube a b rho (Csegment x y s).
  Proof.
    intros e pe. pose proof (Rhalf_pos _ pe) as p2.
    pose proof (hx _ p2) as kx. pose proof (hy _ p2) as ky. strip_truncations.
    destruct kx as [tx [[tx0 tx1] kx]], ky as [ty [[ty0 ty1] ky]].
    destruct (between_affine 0 1 tx ty s tx0 tx1 ty0 ty1 s0 s1) as [u0 u1].
    apply tr. refine (tx + s * (ty - tx); (u0, u1, _)).
    assert (e1 : Csegment x y s - Csegment a b (tx + s * (ty - tx))
                 = Csegment (x - Csegment a b tx) (y - Csegment a b ty) s - 0)
      by (apply path_C; cbn; cring_paths).
    rewrite e1. refine (Rle_lt_trans _ _ _ (Csegment_mod _ _ 0 s s0 s1) _).
    assert (z0 : forall w : C, w - 0 = w) by (intro; cring_paths). rewrite !z0.
    pose proof (Rmult_le_compat_l _ _ _ (ltac:(linarith) : 0 ≤ 1 - s) (Rlt_le_incl _ _ kx)).
    pose proof (Rmult_le_compat_l _ _ _ s0 (Rlt_le_incl _ _ ky)).
    assert (q3 : (1 - s) * (rho + e / 2) + s * (rho + e / 2) = rho + e / 2) by cring_paths.
    linarith.
  Qed.

  Lemma Ctube_closed (a b : C) (rho : R) (u : nat -> C) (l : C)
      (hu : forall n, Ctube a b rho (u n)) (hl : C_cv u l)
    : Ctube a b rho l.
  Proof.
    intros e pe. pose proof (Rhalf_pos _ pe) as p2. pose proof (Rhalf_sum e) as s2.
    pose proof (hl _ p2) as h. strip_truncations. destruct h as [N hN].
    pose proof (hu N _ p2) as k. strip_truncations. destruct k as [t [[t0 t1] k]].
    apply tr. refine (t; (t0, t1, _)).
    pose proof (hN N (Core.leq_refl N)) as kn.
    assert (e1 : l - Csegment a b t = (u N - Csegment a b t) + - (u N - l)) by cring_paths.
    rewrite e1. refine (Rle_lt_trans _ _ _ (Cmod_triangle _ _) _). rewrite Cmod_neg. linarith.
  Qed.

  Lemma Ctube_inside (a b x : C) (rho d : R) (hd : rho < d) (hx : Ctube a b rho x)
    : merely {t : R & ((0 ≤ t) * (t ≤ 1) * (Cmod (x - Csegment a b t) < d))%type}.
  Proof.
    refine (Trunc_functor (-1) _ (hx (d - rho) ltac:(linarith))).
    intros [t [[t0 t1] k]]. refine (t; (t0, t1, _)). linarith.
  Qed.

  (** * 3. A tube about each segment from the centre *)

  (** Far from the centre, [w = c + t (y − c)] for a [y] within [e] of [z] once
      [|w − (c + t (z − c))| < t e]. *)
  Lemma star_rescale (U : C -> Type) (c : C) (hstar : C_star_shaped U c) (z : C) (e : R)
      (he : forall w, Cmod (w - z) < e -> U w) (t : R) (pt : 0 < t) (t1 : t ≤ 1) (w : C)
      (hw : Cmod (w - Csegment c z t) < t * e)
    : U w.
  Proof.
    pose (y := z + C_of_R (/ t) * (w - Csegment c z t)).
    assert (hy : U y).
    { apply he. assert (e4 : y - z = C_of_R (/ t) * (w - Csegment c z t)) by (unfold y; cring_paths).
      rewrite e4, Cmod_mult, Cmod_C_of_R, (Rabs_pos_eq _ (Rlt_le_incl _ _ (Rinv_pos _ pt))).
      pose proof (Rmult_lt_compat_l _ _ _ (Rinv_pos _ pt) hw) as k2.
      assert (e5 : / t * (t * e) = e) by cfield_lra. linarith. }
    assert (e6 : Csegment c y t = w).
    { unfold y, Csegment. apply path_C; cbn. all: cfield_lra. }
    exact (transport U e6 (hstar y t hy (Rlt_le_incl _ _ pt) t1)).
  Qed.

  Lemma star_tube (U : C -> Type) (c : C) (hopen : C_open U) (hstar : C_star_shaped U c)
      (z : C) (hz : U z)
    : merely {d : R & ((0 < d)
        * (forall t w, 0 ≤ t -> t ≤ 1 -> Cmod (w - Csegment c z t) < d -> U w))%type}.
  Proof.
    pose proof (transport U (Csegment_0 c z) (hstar z 0 hz (Rle_refl 0) (Rlt_le_incl _ _ Rlt_0_1)))
      as hc.
    pose proof (hopen c hc) as h1. pose proof (hopen z hz) as h2. strip_truncations.
    destruct h1 as [e1 [pe1 he1]], h2 as [e2 [pe2 he2]].
    pose proof (Cmod_nonneg (z - c)) as nz. pose proof (Rhalf_pos _ pe1) as p1.
    assert (pz : 0 < Cmod (z - c) + 1) by linarith.
    set (s0 := e1 / 2 / (Cmod (z - c) + 1)).
    assert (ps0 : 0 < s0) by exact (Rdiv_pos _ _ p1 pz).
    assert (es0 : s0 * Cmod (z - c) = e1 / 2 - s0)
      by (unfold s0; cfield_lra; exact (Rlt_neq _ Rlt_0_2)).
    pose proof (Rmult_lt_0_compat _ _ ps0 pe2) as pse.
    apply tr. refine (Rmin (e1 / 2) (s0 * e2); (Rmin_pos _ _ p1 pse, fun t w t0 t1 hw => _)).
    pose proof (Rmin_l (e1 / 2) (s0 * e2)) as m1. pose proof (Rmin_r (e1 / 2) (s0 * e2)) as m2.
    destruct (Rle_lt_dec t s0) as [ts | ts].
    - apply he1.
      assert (e3 : w - c = (w - Csegment c z t) + C_of_R t * (z - c))
        by (unfold Csegment; cring_paths).
      rewrite e3. refine (Rle_lt_trans _ _ _ (Cmod_triangle _ _) _).
      rewrite Cmod_mult, Cmod_C_of_R, (Rabs_pos_eq t t0).
      pose proof (Rmult_le_compat_r _ _ _ nz ts). linarith.
    - refine (star_rescale U c hstar z e2 he2 t ltac:(linarith) t1 w _).
      pose proof (Rmult_lt_compat_r _ _ _ pe2 ts). linarith.
  Qed.

  (** * 4. Goursat's theorem on a tube *)

  Lemma goursat_tube (U : C -> Type) (f f' : C -> C) (hf : holomorphic_on U f f') (a b : C)
      (rho d : R) (hd : rho < d)
      (htube : forall t w, 0 ≤ t -> t ≤ 1 -> Cmod (w - Csegment a b t) < d -> U w)
      (x y z I : C) (hx : Ctube a b rho x) (hy : Ctube a b rho y) (hz : Ctube a b rho z)
      (hI : has_triangle_integral f x y z I)
    : I = 0.
  Proof.
    refine (goursat_convex f (Ctube a b rho)
              (fun p q s hp hq s0 s1 => Ctube_convex a b rho p q s hp hq s0 s1)
              (Ctube_closed a b rho) (fun w hw => (f' w; _)) x y z I hx hy hz hI).
    intros eps peps. refine (Trunc_rec _ (Ctube_inside a b w rho d hd hw)).
    intros [t [[t0 t1] k]]. exact (hf w (htube t w t0 t1 k) eps peps).
  Qed.

End Tube.

(** * 5. Example *)

(** The start of a segment lies in its tube of radius [0]. *)
Example Ctube_start `{lem : ExcludedMiddle} `{ua : Univalence} (a b : C) : Ctube a b 0 a.
Proof.
  refine (Ctube_near a b a 0 0 (Rle_refl 0) (Rlt_le_incl _ _ Rlt_0_1) _).
  rewrite Csegment_0, Cmod_sub_self. exact (Rle_refl 0).
Qed.
