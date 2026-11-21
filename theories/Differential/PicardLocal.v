(** Picard–Lindelöf on an open region, Teschl's Theorem 2.2 as stated. Let [f] be continuous at
    the points of an open [U ⊆ R × Rⁿ] ([IsOpenRegion]: a closed box around each point lies in
    [U]) and Lipschitz in [x] on every closed box [[c, d] × B̄_ρ(z)] inside [U]
    ([IsLocallyLipschitzField]). Then through each [(t₀, x₀) ∈ U] a solution exists on some
    [[t₀ - T₀, t₀ + T₀]] with its graph in [U] ([picard_lindelof_local]), and two solutions on
    an interval [[c, d] ∋ t₀] through [(t₀, x₀)] agree on all of it as soon as one graph lies
    in [U] ([ivp_unique_local]).

    Near a point [(t₁, y₁)] of [U] where two solutions meet, both stay in a box inside [U] for a
    while, where they solve the box field of Differential/PicardBox, which is Lipschitz on all
    of [Rⁿ]; so [ivp_unique_on] makes them agree there ([ivp_agree_near]). Continuous
    induction (Differential/IntervalInduction) spreads the agreement forward and backward of
    [t₀]; at the end of an agreement interval the solutions still agree, being continuous
    ([agree_of_near]). For existence, continuity of [f] at [(t₀, x₀)] bounds [|f|] by
    [|f(t₀, x₀)| + 1] on a small box, and [picard_lindelof_box] applies with [T₀ = min {ρ, ρ/M}].

    Written here, following G. Teschl, *Ordinary Differential Equations and Dynamical Systems*,
    the author's preliminary version of the AMS book (preface dated April 2012), Theorem 2.2,
    p. 38, with "locally Lipschitz continuous in the second argument, uniformly with respect to
    the first" as defined on p. 37 ((2.18) finite on every compact [V₀ ⊂ U]) asked on closed
    boxes only, which are compact, so Teschl's hypothesis implies this one. Continuity of [f]
    is asked at the points of [U] for a total [f]. Teschl's proof shows uniqueness only among
    solutions in the ball [B̄_δ(x₀)]; here it is among all solutions on an interval whose graph
    lies in [U].

    Contents:
    1. Open regions and the local Lipschitz condition
    2. Agreement near a point
    3. Uniqueness
    4. Existence
    5. Examples

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs AbsTriangle Dist MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Analysis Require Import Continuity Derivatives.
From Quince.Topology Require Import InnerNorm.
From Quince.Differential Require Import PicardGlobal PicardUnique IvpTwoSided
  CurveNormBound PicardBox IntervalInduction.

Local Open Scope hierarchy_scope.

#[local] Existing Instance isinnerproduct_dot.

Section Local.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}.

  Local Notation V := (fvec (R := R) n).
  Local Notation nV := (inner_norm (dot (n := n))).

  (** * 1. Open regions and the local Lipschitz condition *)

  (** Around each point of [U] a closed box [[t - r, t + r] × B̄_r(y)] lies in [U]. *)
  Definition IsOpenRegion (U : R -> V -> Type) : Type
    := forall t y, U t y
       -> merely {r : R & (0 < r) * (forall s z, Rabs (s - t) ≤ r -> nV (z - y) ≤ r -> U s z)}%type.

  (** [f] is Lipschitz in [x] on every closed box inside [U]. *)
  Definition IsLocallyLipschitzField (U : R -> V -> Type) (f : R -> V -> V) : Type
    := forall (c d : R) (z : V) (rho : R),
       (forall t y, c ≤ t -> t ≤ d -> nV (y - z) ≤ rho -> U t y)
       -> merely {L : R & (0 ≤ L)
            * (forall t y w, c ≤ t -> t ≤ d -> nV (y - z) ≤ rho -> nV (w - z) ≤ rho
               -> nV (f t y - f t w) ≤ L * nV (y - w))}%type.

  (** * 2. Agreement near a point *)

  (** A solution stays within [r] of its value at [t₁] for a while. *)
  Lemma solution_near (c d t1 : R) (ct1 : c ≤ t1) (t1d : t1 ≤ d) (f : R -> V -> V) (X : R -> V)
      (hX : forall t i, c ≤ t -> t ≤ d -> derivable_pt_lim (fun s => X s i) t (f t (X t) i))
      (r : R) (pr : 0 < r)
    : merely {h : R & (0 < h) * (forall t, Rabs (t - t1) < h -> nV (X t - X t1) ≤ r)}%type.
  Proof.
    refine (Trunc_functor (-1) _ (coords_continuous 0 0 (Rle_refl 0) X t1
              (fun i => derivable_continuous_pt _ _ _ (hX t1 i ct1 t1d)) r pr)).
    intros [h [ph hh]]. refine (h; (ph, fun t ht => _)).
    rewrite norm_minus_sym. apply Rlt_le_incl. apply hh.
    unfold Rdist. rewrite Rabs_minus_sym. exact ht.
  Qed.

  (** Two solutions through [(t₁, y₁)] that stay in a box where [f] is continuous and
      Lipschitz agree on the box's interval. *)
  Lemma ivp_agree_box (f : R -> V -> V) (a b t1 : R) (at1 : a ≤ t1) (t1b : t1 ≤ b) (y1 : V)
      (r L : R) (pr : 0 < r) (L0 : 0 ≤ L)
      (cf : forall t y, a ≤ t -> t ≤ b -> nV (y - y1) ≤ r -> IsContinuousFieldAt f t y)
      (hL : forall t y z, a ≤ t -> t ≤ b -> nV (y - y1) ≤ r -> nV (z - y1) ≤ r
            -> nV (f t y - f t z) ≤ L * nV (y - z))
      (X Y : R -> V)
      (hX : forall t i, a ≤ t -> t ≤ b -> derivable_pt_lim (fun s => X s i) t (f t (X t) i))
      (hY : forall t i, a ≤ t -> t ≤ b -> derivable_pt_lim (fun s => Y s i) t (f t (Y t) i))
      (X1 : X t1 = y1) (Y1 : Y t1 = y1)
      (bX : forall t, a ≤ t -> t ≤ b -> nV (X t - y1) ≤ r)
      (bY : forall t, a ≤ t -> t ≤ b -> nV (Y t - y1) ≤ r)
    : forall t, a ≤ t -> t ≤ b -> X t = Y t.
  Proof.
    assert (hab : a ≤ b) by linarith.
    assert (L2 : 0 ≤ 2 * L) by (apply Rmult_le_pos; [linarith | exact L0]).
    assert (sol : forall Z : R -> V, Z t1 = y1 -> (forall t, a ≤ t -> t ≤ b -> nV (Z t - y1) ≤ r)
                  -> (forall t i, a ≤ t -> t ≤ b
                      -> derivable_pt_lim (fun s => Z s i) t (f t (Z t) i))
                  -> solves_ivp_on (box_field f a b y1 r) a b t1 y1 Z).
    { intros Z Z1 bZ hZ. refine (Z1, fun t i t1' t2 => _).
      rewrite (box_field_eq f a b y1 r pr t (Z t) t1' t2 (bZ t t1' t2)). exact (hZ t i t1' t2). }
    exact (ivp_unique_on a b (box_field f a b y1 r) (box_field_continuous f a b hab y1 r pr cf)
             (2 * L) L2 (fun t y z _ _ => box_field_lipschitz f a b hab y1 r pr L L0 hL t y z)
             t1 at1 t1b y1 X Y (sol X X1 bX hX) (sol Y Y1 bY hY)).
  Qed.

  (** Two continuous maps that agree at points arbitrarily near [t] agree at [t]. *)
  Lemma agree_of_near (X Y : R -> V) (t : R)
      (cX : forall i, continuity_pt (fun s => X s i) t)
      (cY : forall i, continuity_pt (fun s => Y s i) t)
      (hn : forall dl, 0 < dl -> merely {s : R & (Rdist s t < dl) * (X s = Y s)}%type)
    : X t = Y t.
  Proof.
    apply path_forall. intro i.
    assert (z : X t i - Y t i = 0).
    { refine (zero_of_near (fun s => X s i - Y s i) t
                (continuity_pt_minus _ _ t (cX i) (cY i)) (fun dl pd => _)).
      refine (Trunc_functor (-1) _ (hn dl pd)). intros [s [hs e]].
      refine (s; (hs, _)). cbn beta. rewrite e. cring_paths. }
    assert (e : X t i = (X t i - Y t i) + Y t i) by cring_paths.
    rewrite e, z. cring_paths.
  Qed.

  Context (U : R -> V -> Type) (oU : IsOpenRegion U) (f : R -> V -> V)
    (cf : forall t y, U t y -> IsContinuousFieldAt f t y) (lf : IsLocallyLipschitzField U f).

  (** Two solutions that meet at a point of [U] agree near it. *)
  Lemma ivp_agree_near (c d t1 : R) (ct1 : c ≤ t1) (t1d : t1 ≤ d) (X Y : R -> V)
      (hX : forall t i, c ≤ t -> t ≤ d -> derivable_pt_lim (fun s => X s i) t (f t (X t) i))
      (hY : forall t i, c ≤ t -> t ≤ d -> derivable_pt_lim (fun s => Y s i) t (f t (Y t) i))
      (e : X t1 = Y t1) (u1 : U t1 (X t1))
    : merely {h : R & (0 < h)
                      * (forall t, c ≤ t -> t ≤ d -> Rabs (t - t1) ≤ h -> X t = Y t)}%type.
  Proof.
    refine (Trunc_rec _ (oU t1 (X t1) u1)). intros [r [pr hr]].
    assert (inU : forall t y, t1 - r ≤ t -> t ≤ t1 + r -> nV (y - X t1) ≤ r -> U t y).
    { intros t y a b k. refine (hr t y (Rabs_le _ _ _ _) k); linarith. }
    refine (Trunc_rec _ (lf (t1 - r) (t1 + r) (X t1) r inU)). intros [L [L0 hL]].
    refine (Trunc_rec _ (solution_near c d t1 ct1 t1d f X hX r pr)). intros [hx [phx bx]].
    refine (Trunc_rec _ (solution_near c d t1 ct1 t1d f Y hY r pr)). intros [hy [phy by']].
    set (h := Rmin r (Rmin hx hy) / 2).
    pose proof (Rmin_pos _ _ pr (Rmin_pos _ _ phx phy)) as pm.
    assert (ph : 0 < h) by exact (Rdiv_pos _ 2 pm Rlt_0_2).
    assert (hlt : h < Rmin r (Rmin hx hy)) by exact (Rhalf_lt_self _ pm).
    pose proof (Rmin_l r (Rmin hx hy)) as m1. pose proof (Rmin_r r (Rmin hx hy)) as m2.
    pose proof (Rmin_l hx hy) as m3. pose proof (Rmin_r hx hy) as m4.
    refine (tr (h; (ph, fun t t1' t2 ht => _))).
    pose proof (Rabs_le_bounds _ _ ht) as [k1 k2].
    set (a := Rmax c (t1 - h)). set (b := Rmin d (t1 + h)).
    assert (win : forall s, a ≤ s -> s ≤ b -> (t1 - h ≤ s) * (s ≤ t1 + h) * (c ≤ s) * (s ≤ d)).
    { intros s s1 s2. pose proof (Rmax_l c (t1 - h)). pose proof (Rmax_r c (t1 - h)).
      pose proof (Rmin_l d (t1 + h)). pose proof (Rmin_r d (t1 + h)).
      refine (((_, _), _), _); unfold a, b in *; linarith. }
    assert (near : forall s, a ≤ s -> s ≤ b -> Rabs (s - t1) < Rmin hx hy).
    { intros s s1 s2. destruct (win s s1 s2) as [[[w1 w2] _] _].
      refine (Rle_lt_trans _ _ _ (Rabs_le _ h _ _) _); linarith. }
    refine (ivp_agree_box f a b t1 _ _ (X t1) r L pr L0 _ _ X Y _ _ idpath e^ _ _ t _ _).
    - assert (q1 : t1 - h ≤ t1) by linarith. exact (Rmax_lub _ _ _ ct1 q1).
    - assert (q1 : t1 ≤ t1 + h) by linarith. exact (Rmin_glb _ _ _ t1d q1).
    - intros s y s1 s2 k. destruct (win s s1 s2) as [[[w1 w2] _] _].
      assert (q1 : t1 - r ≤ s) by linarith. assert (q2 : s ≤ t1 + r) by linarith.
      exact (cf s y (inU s y q1 q2 k)).
    - intros s y z s1 s2. destruct (win s s1 s2) as [[[w1 w2] _] _].
      assert (q1 : t1 - r ≤ s) by linarith. assert (q2 : s ≤ t1 + r) by linarith.
      exact (hL s y z q1 q2).
    - intros s i s1 s2. destruct (win s s1 s2) as [[_ w3] w4]. exact (hX s i w3 w4).
    - intros s i s1 s2. destruct (win s s1 s2) as [[_ w3] w4]. exact (hY s i w3 w4).
    - intros s s1 s2. exact (bx s (Rlt_le_trans _ _ _ (near s s1 s2) m3)).
    - intros s s1 s2. rewrite e. exact (by' s (Rlt_le_trans _ _ _ (near s s1 s2) m4)).
    - assert (q1 : t1 - h ≤ t) by linarith. exact (Rmax_lub _ _ _ t1' q1).
    - assert (q1 : t ≤ t1 + h) by linarith. exact (Rmin_glb _ _ _ t2 q1).
  Qed.

  (** * 3. Uniqueness *)

  (** Two solutions through [(t₀, x₀)] on [[c, d]] agree there when the graph of one lies in
      [U]. *)
  Theorem ivp_unique_local (c d t0 : R) (x0 : V) (X Y : R -> V)
      (hX : solves_ivp_on f c d t0 x0 X) (hY : solves_ivp_on f c d t0 x0 Y)
      (gX : forall t, c ≤ t -> t ≤ d -> U t (X t)) (ct : c ≤ t0) (td : t0 ≤ d)
    : forall t, c ≤ t -> t ≤ d -> X t = Y t.
  Proof.
    destruct hX as [X0 dX]. destruct hY as [Y0 dY].
    assert (start : X t0 = Y t0) by exact (X0 @ Y0^).
    assert (cont : forall Z : R -> V,
              (forall t i, c ≤ t -> t ≤ d -> derivable_pt_lim (fun s => Z s i) t (f t (Z t) i))
              -> forall t, c ≤ t -> t ≤ d -> forall i, continuity_pt (fun s => Z s i) t)
      by (intros Z dZ t t1 t2 i; exact (derivable_continuous_pt _ _ _ (dZ t i t1 t2))).
    assert (step : forall s, c ≤ s -> s ≤ d -> X s = Y s
              -> merely {h : R & (0 < h) * (forall u, c ≤ u -> u ≤ d -> - h ≤ u - s -> u - s ≤ h
                                             -> X u = Y u)}%type).
    { intros s s0 s1 a.
      refine (Trunc_functor (-1) _ (ivp_agree_near c d s s0 s1 X Y dX dY a (gX s s0 s1))).
      intros [h [ph hh]]. exact (h; (ph, fun u u0 u1 u2 u3 => hh u u0 u1 (Rabs_le _ _ u2 u3))). }
    intros t t1 t2. destruct (Rle_lt_dec t0 t) as [h0 | h0].
    - refine (interval_induction (fun s => X s = Y s) t0 d td start _ _ t h0 t2).
      + intros s s0 s1 a. refine (Trunc_functor (-1) _ (step s ltac:(linarith) ltac:(linarith) a)).
        intros [h [ph hh]]. refine (h; (ph, fun u u0 u1 u2 => hh u _ u2 _ _)); linarith.
      + intros s s0 s1 hb.
        refine (agree_of_near X Y s (cont X dX s ltac:(linarith) s1) (cont Y dY s ltac:(linarith) s1)
                  (fun dl pd => tr (Rmax t0 (s - dl / 2); (_, hb _ (Rmax_l _ _) _)))).
        * pose proof (Rhalf_lt_self dl pd). pose proof (Rmax_r t0 (s - dl / 2)).
          pose proof (Rmax_lub t0 (s - dl / 2) s ltac:(linarith) ltac:(linarith)).
          unfold Rdist. refine (Rle_lt_trans _ _ _ (Rabs_le _ (dl / 2) _ _) _); linarith.
        * pose proof (Rdiv_pos dl 2 pd Rlt_0_2).
          assert (q : s - dl / 2 < s) by linarith. exact (Rmax_lub_lt _ _ _ s0 q).
    - assert (ht : t ≤ t0) by linarith.
      refine (interval_induction_back (fun s => X s = Y s) c t0 ct start _ _ t t1 ht).
      + intros s s0 s1 a. refine (Trunc_functor (-1) _ (step s ltac:(linarith) ltac:(linarith) a)).
        intros [h [ph hh]]. refine (h; (ph, fun u u0 u1 u2 => hh u u2 _ _ _)); linarith.
      + intros s s0 s1 hb.
        assert (sd : s ≤ d) by linarith.
        refine (agree_of_near X Y s (cont X dX s s0 sd) (cont Y dY s s0 sd)
                  (fun dl pd => tr (Rmin t0 (s + dl / 2); (_, hb _ _ (Rmin_l _ _))))).
        * pose proof (Rhalf_lt_self dl pd). pose proof (Rmin_r t0 (s + dl / 2)).
          pose proof (Rdiv_pos dl 2 pd Rlt_0_2).
          assert (q1 : s ≤ t0) by linarith. assert (q2 : s ≤ s + dl / 2) by linarith.
          pose proof (Rmin_glb t0 (s + dl / 2) s q1 q2).
          unfold Rdist. refine (Rle_lt_trans _ _ _ (Rabs_le _ (dl / 2) _ _) _); linarith.
        * pose proof (Rdiv_pos dl 2 pd Rlt_0_2).
          assert (q : s < s + dl / 2) by linarith. exact (Rmin_glb_lt _ _ _ s1 q).
  Qed.

  (** * 4. Existence *)

  (** Through each point of [U] a solution on some [[t₀ - T₀, t₀ + T₀]] with its graph in [U]. *)
  Theorem picard_lindelof_local (t0 : R) (x0 : V) (u0 : U t0 x0)
    : merely {T0 : R & {X : R -> V & (0 < T0) * solves_ivp_on f (t0 - T0) (t0 + T0) t0 x0 X
                 * (forall t, t0 - T0 ≤ t -> t ≤ t0 + T0 -> U t (X t))}}%type.
  Proof.
    refine (Trunc_rec _ (oU t0 x0 u0)). intros [r [pr hr]].
    refine (Trunc_rec _ (cf t0 x0 u0 1 Rlt_0_1)). intros [r1 [pr1 hr1]].
    pose proof (Rmin_l r r1) as m1. pose proof (Rmin_r r r1) as m2.
    pose proof (Rmin_glb_lt r r1 0 pr pr1) as m0.
    pose proof (Rhalf_lt_self _ m0) as m3. pose proof (Rdiv_pos _ 2 m0 Rlt_0_2) as m4.
    set (rho := Rmin r r1 / 2) in *.
    assert (inU : forall s z, t0 - rho ≤ s -> s ≤ t0 + rho -> nV (z - x0) ≤ rho -> U s z).
    { intros s z s1 s2 k. refine (hr s z (Rabs_le _ _ _ _) _); linarith. }
    refine (Trunc_rec _ (lf (t0 - rho) (t0 + rho) x0 rho inU)). intros [L [L0 hL]].
    pose proof (inner_norm_nonneg dot (f t0 x0)) as n0.
    assert (M0 : 0 < nV (f t0 x0) + 1) by linarith.
    set (M := nV (f t0 x0) + 1) in *.
    pose proof (teschl_time_ball rho rho M M0) as tb.
    pose proof (Rmin_l rho (rho / M)) as T1.
    pose proof (Rmin_glb_lt rho (rho / M) 0 m4 (Rdiv_pos _ _ m4 M0)) as T2.
    set (T0 := Rmin rho (rho / M)) in *.
    assert (box : forall s z, t0 - T0 ≤ s -> s ≤ t0 + T0 -> nV (z - x0) ≤ rho -> U s z)
      by (intros s z s1 s2 k; refine (inU s z _ _ k); linarith).
    assert (hM : forall s z, t0 - T0 ≤ s -> s ≤ t0 + T0 -> nV (z - x0) ≤ rho -> nV (f s z) ≤ M).
    { intros s z s1 s2 k.
      assert (d1 : Rdist t0 s < r1).
      { unfold Rdist. refine (Rle_lt_trans _ _ _ (Rabs_le _ rho _ _) _); linarith. }
      assert (d2 : nV (x0 - z) < r1) by (rewrite norm_minus_sym; linarith).
      pose proof (hr1 s z d1 d2) as k1. rewrite norm_minus_sym in k1.
      assert (e : f s z = f t0 x0 + (f s z - f t0 x0)).
      { apply path_forall. intro i. change (f s z i = f t0 x0 i + (f s z i - f t0 x0 i)).
        cring_paths. }
      rewrite e. pose proof (inner_norm_triangle dot (f t0 x0) (f s z - f t0 x0)). unfold M.
      linarith. }
    assert (hd : M * (t0 + T0 - t0) ≤ rho).
    { assert (e : M * (t0 + T0 - t0) = M * T0) by cring_paths. rewrite e. exact tb. }
    assert (hc : M * (t0 - (t0 - T0)) ≤ rho).
    { assert (e : M * (t0 - (t0 - T0)) = M * T0) by cring_paths. rewrite e. exact tb. }
    assert (ct : t0 - T0 ≤ t0) by linarith. assert (td : t0 ≤ t0 + T0) by linarith.
    destruct (picard_lindelof_box f (t0 - T0) (t0 + T0) t0 x0 rho M L ct td m4
                (Rlt_le_incl _ _ M0) L0
                (fun s z s1 s2 k => cf s z (box s z s1 s2 k)) hM
                (fun s y z s1 s2 k1 k2 => hL s y z ltac:(linarith) ltac:(linarith) k1 k2) hd hc)
      as [X [hX bX]].
    exact (tr (T0; (X; ((T2, hX), fun t t1 t2 => box t (X t) t1 t2 (bX t t1 t2))))).
  Qed.

End Local.

(** * 5. Examples *)

(** All of [R × Rⁿ] is an open region. *)
Example isopenregion_full `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
  : IsOpenRegion (n := n) (fun _ _ => Unit)
  := fun _ _ _ => tr (1; (Rlt_0_1, fun _ _ _ _ => tt)).

(** A constant field is locally Lipschitz on any region, with [L = 0]. *)
Example islocallylipschitz_const `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
    (U : R -> fvec (R := R) n -> Type) (v : fvec (R := R) n)
  : IsLocallyLipschitzField U (fun _ _ => v).
Proof.
  intros c d z rho _. refine (tr (0; (Rle_refl _, fun t y w _ _ _ _ => _))).
  assert (e : v - v = (0 : fvec (R := R) n))
    by (apply path_forall; intro i; change (v i - v i = 0); cring_paths).
  rewrite e, (inner_norm_zero dot).
  assert (k : 0 * inner_norm dot (y - w) = 0) by cring_paths.
  rewrite k. exact (Rle_refl _).
Qed.
