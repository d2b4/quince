(** Michor's Lemma 3.6 on a Hausdorff manifold: through each point an integral curve on some
    [(-ε, ε)] ([integral_curve_exists]), and two integral curves on an interval that meet at one
    of its points agree on all of it ([integral_curve_unique]).

    About a point [q], a chart [i] at [q], a closed ball [B̄(φᵢ q, r) ⊆ Vcᵢ] and the chart field
    [F] of Differential/ChartField give a ball [B_d(φᵢ q)] on which Picard–Lindelöf on an open
    region applies to [y' = F(y)] ([chart_setup], by Differential/LipschitzC1). Existence:
    its solution through [φᵢ p], carried back by [ψᵢ] (Differential/IntegralCurve). Uniqueness:
    where two integral curves meet, both stay where the chart bump is positive and within [d]
    of the centre for a while, so their chart coordinates solve [y' = F(y)] there and agree by
    Differential/PicardLocal's [ivp_agree_near] ([integral_curves_agree_near]); at the end of an
    interval of agreement they still agree, since a bump in one of two disjoint open sets would
    otherwise be positive at one curve and [0] at the other ([integral_curves_agree_limit]);
    continuous induction (Differential/IntervalInduction) spreads the agreement both ways. A
    manifold with an atlas is a set ([ishset_atlas]), so agreement at a point is a proposition.

    Written here, following Michor, *Topics in Differential Geometry* (2008), author's PDF,
    Lemma 3.6 and its proof, p. 23 (rendered 2026-11-20), where the statement is for a maximal
    interval and the proof cites Picard–Lindelöf in a chart; here uniqueness is stated on any
    open interval, the uniqueness that maximality rests on, and the domain is [(-ε, ε)].

    Contents:
    1. A manifold with an atlas is a set
    2. The chart field about a point
    3. Existence
    4. Uniqueness

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Universes.TruncType.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid Orders Subsets CRingTactic.
From Quince.Reals Require Import Axioms Laws Derived Ring Order Inequalities Abs Dist MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Analysis Require Import FunctionLimits Continuity Derivatives OpenVec.
From Quince.Topology Require Import Space FilterLimit Compact InnerNorm.
From Quince.Differential Require Import Chart Atlas SmoothBump ClosedBall ChartBump BumpCover
  VectorField PicardBox PicardGlobal PicardLocal IntervalInduction InverseFunctionRn CurveChain
  LipschitzC1 ChartField IntegralCurve.

Local Open Scope hierarchy_scope.

(** * 1. A manifold with an atlas is a set *)

(** A path read through a chart at its start is a path of [Rⁿ], which is a set. *)
Theorem ishset_atlas `{lem : ExcludedMiddle} `{ua : Univalence} {M : Type} `{Open M} {n : nat}
    {I : Type} (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n)
  (psi : I -> fvec (R := R) n -> M) (Vc : I -> fvec (R := R) n -> HProp)
  `{A : !IsSmoothAtlas Uc phi psi Vc}
  : IsHSet M.
Proof.
  apply istrunc_S. intros x y.
  pose proof (atlas_cover x) as cx. strip_truncations. destruct cx as [i u].
  pose proof (chart_left (IsChart := atlas_chart i)) as cl.
  assert (key : forall (z : M) (p : x = z),
             p = (cl x u)^ @ ap (psi i) (ap (phi i) p) @ cl z (transport (Uc i) p u)).
  { intros z p. destruct p. cbn. rewrite concat_p1. exact (concat_Vp _)^. }
  apply hprop_allpath. intros p q.
  rewrite (key y p), (key y q).
  rewrite (path_ishprop (ap (phi i) p) (ap (phi i) q)).
  rewrite (path_ishprop (transport (Uc i) p u) (transport (Uc i) q u)).
  reflexivity.
Qed.

Section IntegralCurveExists.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} `{PropResizing} {M : Type} `{IsTopology M}
    `{!IsHausdorff M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
    (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
    (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}.

  Local Notation V := (fvec (R := R) n).
  Local Notation nV := (inner_norm (dot (n := n))).

  (** * 2. The chart field about a point *)

  Lemma chart_setup (X : vector_field psi Vc) (q : M)
    : merely {i : I & {u : Uc i q & {r : R & {sB : subset (vec_closed_ball (phi i q) r) (Vc i)
              & {d : R & (0 < r) * (0 < d)
                 * (forall z, nV (z - phi i q) < d -> vec_open_ball (phi i q) r z)
                 * IsOpenRegion (ball_region (phi i q) d)
                 * (forall t y, ball_region (phi i q) d t y
                    -> IsContinuousFieldAt (fun _ => chart_field Uc phi psi Vc X i (phi i q) r sB) t y)
                 * IsLocallyLipschitzField (ball_region (phi i q) d)
                     (fun _ => chart_field Uc phi psi Vc X i (phi i q) r sB)}}}}}%type.
  Proof.
    refine (Trunc_rec _ (atlas_cover q)). intros [i u].
    pose proof (chart_maps_to (IsChart := atlas_chart i) q u) as vc.
    refine (Trunc_rec _ (atlas_open_cod Uc phi psi Vc i _ vc)). intros [r0 [pr0 hr0]].
    destruct (small_radius r0 pr0) as [r [pr rr]].
    assert (sB : subset (vec_closed_ball (phi i q) r) (Vc i)).
    { intros y hy. assert (e : phi i q + (y - phi i q) = y).
      { apply path_forall; intro k. change (phi i q k + (y k + - phi i q k) = y k). cring_paths. }
      rewrite <- e. apply hr0. exact (Rle_lt_trans _ _ _ hy rr). }
    refine (Trunc_functor (-1) _
              (c1_region (vec_open_ball (phi i q) r) (isopenvec_open_ball _ r) _
                 (chart_field_c1 Uc phi psi Vc X i (phi i q) r sB) (phi i q)
                 (open_ball_center (phi i q) r pr))).
    intros [d [[[[pd sW] oU] cf] lf]].
    exact (i; (u; (r; (sB; (d; (pr, pd, sW, oU, cf, lf)))))).
  Qed.

  (** * 3. Existence *)

  (** Michor's Lemma 3.6, existence: an integral curve through [p] on some [(-ε, ε)]. *)
  Theorem integral_curve_exists (X : vector_field psi Vc) (p : M)
    : merely {eps : R & {gam : R -> M
              & (0 < eps) * (gam 0 = p) * IsIntegralCurve psi Vc X (- eps) eps gam}}%type.
  Proof.
    refine (Trunc_rec _ (chart_setup X p)).
    intros [i [u [r [sB [d [[[[[pr pd] sW] oU] cf] lf]]]]]].
    refine (Trunc_functor (-1) _
              (picard_lindelof_local _ oU _ cf lf 0 (phi i p) (ball_region_center _ d 0 pd))).
    intros [T0 [Y [[pT [Y0 dY]] gY]]].
    refine (T0; ((fun s => psi i (Y s)); (pT, _, _))).
    - cbn beta. rewrite Y0. exact (chart_left (IsChart := atlas_chart i) p u).
    - refine (integral_curve_of_chart Uc phi psi Vc X i (phi i p) r sB (- T0) T0 Y
                (fun t t1 t2 => sW _ (gY t ltac:(linarith) ltac:(linarith))) _).
      intros t j t1 t2. exact (dY t j ltac:(linarith) ltac:(linarith)).
  Qed.

  (** * 4. Uniqueness *)

  Lemma dist_lt_of_bounds (w s h : R) (h1 : s - h < w) (h2 : w < s + h) : Rdist w s < h.
  Proof. unfold Rdist. apply Rabs_def1; linarith. Qed.

  Context (X : vector_field psi Vc) (a b : R).

  (** Along an integral curve through the centre of the chart field's ball, for a while the
      chart bump stays positive and the coordinates stay within [d] of the centre. *)
  Lemma chart_stay (g : R -> M) (hg : IsIntegralCurve psi Vc X a b g) (i : I) (c : V) (r : R)
      (sB : subset (vec_closed_ball c r) (Vc i)) (d : R) (pd : 0 < d) (s : R) (sa : a < s)
    (sb : s < b) (pos : 0 < (chart_bump_sf Uc phi psi Vc i c r sB).1 (g s)) (ec : phi i (g s) = c)
    : merely {k : R & prod (0 < k)
                (forall w, Rdist w s < k
                 -> (a < w) * (w < b) * (0 < (chart_bump_sf Uc phi psi Vc i c r sB).1 (g w))
                    * (nV (phi i (g w) - c) < d))}%type.
  Proof.
    refine (Trunc_rec _ (integral_curve_pos psi Vc X a b g hg s sa sb _ pos)).
    intros [k1 [pk1 hk1]].
    pose proof (curve_near (fun w => phi i (g w)) s _
                  (fun j => chart_of_integral_curve Uc phi psi Vc X a b g hg i c r sB s sa sb pos j)
                  (d * d) (Rmult_lt_0_compat _ _ pd pd)) as hn.
    refine (Trunc_functor (-1) _ hn). intros [k2 [pk2 hk2]].
    pose proof (Rmin_l k1 k2) as m1. pose proof (Rmin_r k1 k2) as m2.
    refine (Rmin k1 k2; (Rmin_glb_lt _ _ 0 pk1 pk2, fun w hw => _)).
    destruct (hk1 w (Rlt_le_trans _ _ _ hw m1)) as [[wa wb] pw].
    refine (wa, wb, pw, _). rewrite <- ec.
    destruct (R_decidable_paths w s) as [p | np].
    - rewrite p. exact (ball_region_center (phi i (g s)) d 0 pd).
    - exact (norm_lt_of_dot_lt _ d pd (hk2 w np (Rlt_le_trans _ _ _ hw m2))).
  Qed.

  Context (g1 g2 : R -> M) (h1 : IsIntegralCurve psi Vc X a b g1)
    (h2 : IsIntegralCurve psi Vc X a b g2).

  (** Two integral curves that meet at [s] agree near [s]. *)
  Lemma integral_curves_agree_near (s : R) (sa : a < s) (sb : s < b) (e : g1 s = g2 s)
    : merely {h : R & prod (0 < h) (forall w, Rdist w s < h -> g1 w = g2 w)}.
  Proof.
    refine (Trunc_rec _ (chart_setup X (g1 s))).
    intros [i [u [r [sB [d [[[[[pr pd] sW] oU] cf] lf]]]]]].
    set (c := phi i (g1 s)) in *.
    set (bt := chart_bump_sf Uc phi psi Vc i c r sB).
    assert (b1 : 0 < bt.1 (g1 s)) by exact (chart_bump_pos Uc phi i (g1 s) u r pr).
    assert (b2 : 0 < bt.1 (g2 s)) by (rewrite <- e; exact b1).
    refine (Trunc_rec _ (chart_stay g1 h1 i c r sB d pd s sa sb b1 idpath)). intros [k1 [pk1 hk1]].
    refine (Trunc_rec _ (chart_stay g2 h2 i c r sB d pd s sa sb b2 (ap (phi i) e^))).
    intros [k2 [pk2 hk2]].
    pose proof (Rmin_glb_lt _ _ 0 pk1 pk2) as pm. pose proof (Rhalf_lt_self _ pm) as hm.
    pose proof (Rdiv_pos _ 2 pm Rlt_0_2) as pH.
    pose proof (Rmin_l k1 k2) as m1. pose proof (Rmin_r k1 k2) as m2.
    set (Hh := Rmin k1 k2 / 2) in *.
    assert (inI : forall w, s - Hh ≤ w -> w ≤ s + Hh -> prod (Rdist w s < k1) (Rdist w s < k2)).
    { intros w w1 w2. split; apply dist_lt_of_bounds; linarith. }
    assert (dX : forall (gk : R -> M) (hk : IsIntegralCurve psi Vc X a b gk) (kk : R)
                   (hkk : forall w, Rdist w s < kk
                          -> (a < w) * (w < b) * (0 < bt.1 (gk w)) * (nV (phi i (gk w) - c) < d))
                   (w : R) (j : Fin n), Rdist w s < kk
                 -> derivable_pt_lim (fun v => phi i (gk v) j) w
                      ((fun _ => chart_field Uc phi psi Vc X i c r sB) w (phi i (gk w)) j)).
    { intros gk hk kk hkk w j hw. destruct (hkk w hw) as [[[wa wb] pw] _].
      exact (chart_of_integral_curve Uc phi psi Vc X a b gk hk i c r sB w wa wb pw j). }
    refine (Trunc_functor (-1) _
              (ivp_agree_near _ oU _ cf lf (s - Hh) (s + Hh) s ltac:(linarith) ltac:(linarith)
                 (fun v => phi i (g1 v)) (fun v => phi i (g2 v))
                 (fun w j w1 w2 => dX g1 h1 k1 hk1 w j (fst (inI w w1 w2)))
                 (fun w j w1 w2 => dX g2 h2 k2 hk2 w j (snd (inI w w1 w2)))
                 (ap (phi i) e) (snd (hk1 s (dist_lt_of_bounds s s k1 ltac:(linarith) ltac:(linarith)))))).
    intros [h' [ph' hh']].
    refine (Rmin Hh h'; (Rmin_glb_lt _ _ 0 pH ph', fun w hw => _)).
    pose proof (Rmin_l Hh h') as n1. pose proof (Rmin_r Hh h') as n2.
    unfold Rdist in hw. destruct (Rabs_def2 _ _ hw) as [w1 w2].
    pose proof (hh' w ltac:(linarith) ltac:(linarith) (Rlt_le_incl _ _ (Rlt_le_trans _ _ _ hw n2)))
      as ew.
    destruct (inI w ltac:(linarith) ltac:(linarith)) as [q1 q2].
    destruct (hk1 w q1) as [[[_ _] p1] _]. destruct (hk2 w q2) as [[[_ _] p2] _].
    exact (chart_phi_inj (Uc i) (phi i) (psi i) (Vc i) (IsChart0 := atlas_chart i) _ _
             (chart_bump_pos_dom Uc phi i c r _ p1) (chart_bump_pos_dom Uc phi i c r _ p2) ew).
  Qed.

  (** Two integral curves that agree at points arbitrarily near [t] agree at [t]. *)
  Lemma integral_curves_agree_limit (t : R) (ta : a < t) (tb : t < b)
      (hn : forall dl, 0 < dl -> merely {w : R & prod (Rdist w t < dl) (g1 w = g2 w)})
    : g1 t = g2 t.
  Proof.
    pose proof (ishset_atlas Uc phi psi Vc) as hs.
    destruct (LEM (g1 t = g2 t) _) as [e | ne]; [exact e|]. apply Empty_rec.
    refine (Trunc_rec _ (hausdorff (g1 t) (g2 t) ne)). intros [O1 [O2 [[[[o1 o2] i1] i2] dj]]].
    refine (Trunc_rec _ (bump_at Uc phi psi Vc O1 o1 (g1 t) i1)). intros [f [[[sf f0] hK] pf]].
    refine (Trunc_rec _ hK). intros [K [[cK sK] zK]].
    assert (z2 : f (g2 t) = 0) by (apply zK; intro k; exact (dj _ (sK _ k) i2)).
    set (ff := (f; sf) : smooth_function psi Vc).
    pose proof (derivable_continuous_pt _ _ _ (h1 t ta tb ff)) as c1.
    pose proof (derivable_continuous_pt _ _ _ (h2 t ta tb ff)) as c2.
    assert (zz : f (g1 t) - f (g2 t) = 0).
    { refine (zero_of_near (fun w => f (g1 w) - f (g2 w)) t (continuity_pt_minus _ _ t c1 c2)
                (fun dl pd => Trunc_functor (-1) _ (hn dl pd))).
      intros [w [hw ew]]. refine (w; (hw, _)). cbn beta. rewrite ew. cring_paths. }
    assert (e0 : f (g1 t) = 0) by (refine (_ @ zz); rewrite z2; cring_paths).
    rewrite e0 in pf. exact (Rlt_irrefl _ pf).
  Qed.

  (** Michor's Lemma 3.6, uniqueness: two integral curves on [(a, b)] that meet at one of its
      points agree on all of it. *)
  Theorem integral_curve_unique (t0 : R) (at0 : a < t0) (t0b : t0 < b) (e0 : g1 t0 = g2 t0)
    : forall t, a < t -> t < b -> g1 t = g2 t.
  Proof.
    pose proof (ishset_atlas Uc phi psi Vc) as hs.
    intros t ta tb. destruct (Rle_lt_dec t0 t) as [ht | ht].
    - refine (interval_induction (fun s => g1 s = g2 s) t0 t ht e0 _ _ t ht (Rle_refl t)).
      + intros s s0 s1 es.
        refine (Trunc_functor (-1) _ (integral_curves_agree_near s ltac:(linarith) ltac:(linarith) es)).
        intros [h [ph hh]]. pose proof (Rhalf_lt_self h ph) as hh2.
        refine (h / 2; (Rdiv_pos _ 2 ph Rlt_0_2, fun w w0 w1 _ => hh w _)).
        apply dist_lt_of_bounds; linarith.
      + intros s s0 s1 hb. apply integral_curves_agree_limit; [linarith | linarith|].
        intros dl pd. pose proof (Rhalf_lt_self dl pd). pose proof (Rdiv_pos dl 2 pd Rlt_0_2).
        pose proof (Rmax_l t0 (s - dl / 2)). pose proof (Rmax_r t0 (s - dl / 2)).
        assert (q : s - dl / 2 < s) by linarith.
        pose proof (Rmax_lub_lt _ _ _ s0 q).
        refine (tr (Rmax t0 (s - dl / 2); (_, hb _ (Rmax_l _ _) _))); [|assumption].
        apply dist_lt_of_bounds; linarith.
    - assert (ht' : t ≤ t0) by linarith.
      refine (interval_induction_back (fun s => g1 s = g2 s) t t0 ht' e0 _ _ t (Rle_refl t) ht').
      + intros s s0 s1 es.
        refine (Trunc_functor (-1) _ (integral_curves_agree_near s ltac:(linarith) ltac:(linarith) es)).
        intros [h [ph hh]]. pose proof (Rhalf_lt_self h ph) as hh2.
        refine (h / 2; (Rdiv_pos _ 2 ph Rlt_0_2, fun w w0 w1 _ => hh w _)).
        apply dist_lt_of_bounds; linarith.
      + intros s s0 s1 hb. apply integral_curves_agree_limit; [linarith | linarith|].
        intros dl pd. pose proof (Rhalf_lt_self dl pd). pose proof (Rdiv_pos dl 2 pd Rlt_0_2).
        pose proof (Rmin_l t0 (s + dl / 2)). pose proof (Rmin_r t0 (s + dl / 2)).
        assert (q : s < s + dl / 2) by linarith.
        pose proof (Rmin_glb_lt _ _ _ s1 q).
        refine (tr (Rmin t0 (s + dl / 2); (_, hb _ _ (Rmin_l _ _)))); [|assumption].
        apply dist_lt_of_bounds; linarith.
  Qed.

End IntegralCurveExists.
