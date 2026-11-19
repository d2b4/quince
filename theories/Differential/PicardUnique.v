(** Uniqueness in Picard–Lindelöf: a solution of [x' = f (t, x)], [x a = x₀] that stays in the
    closed ball [B̄_δ (x₀)] on [[a, b]] is the fixed point of Differential/PicardLindelof.

    A solution [X] has a two-sided derivative in each coordinate at each point of [[a, b]], so
    each coordinate is continuous there, and so is [X] in the Euclidean norm
    ([coords_continuous]): the norm is at most the sum of the coordinates' absolute values,
    and finitely many radii have a positive common lower bound ([fin_common_radius]). So [X]
    restricted to [[a, b]] is a point of [C([a, b], Rⁿ)] ([sol_cmap]). On [[a, b]] its Picard
    integrand is [f (s, X s)], the derivative of [X], so by the fundamental theorem of calculus,
    one coordinate at a time, the Picard map fixes it ([sol_fixed]). When the Picard map is a
    contraction of the ball, its fixed point there is unique, so the solution is the one built
    from the fixed point ([picard_unique]), and two solutions in the ball agree on [[a, b]]
    ([ivp_unique], [picard_lindelof_unique] with the time [T₀] of Differential/PicardLindelof).
    Teschl's uniqueness has no ball: this file proves uniqueness only among solutions that stay
    in it, for [f] continuous on all of [R × Rⁿ].

    Original; G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, the author's
    preliminary version of the AMS book (preface dated April 2012), section 2.2, Theorem 2.2
    (Picard–Lindelöf), p. 38, uniqueness, and (2.11), p. 36, the equivalence of the initial
    value problem with the integral equation.

    Contents:
    1. Continuity from the coordinates
    2. A solution as a point of [C([a, b], Rⁿ)]
    3. A solution is a fixed point
    4. Uniqueness
    5. Examples

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Notations OrderedRing OrderedField CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs Dist MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import FiniteSumRing FiniteTypes.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import Continuity Derivatives Primitive FTC.
From Quince.Topology Require Import Space Metric RealMetric CompactInterval CompactSubspace
  ContinuousMap InnerNorm Hilbert Contraction.
From Quince.Functional Require Import Normed NormedInstances ContinuousNormed
  ContinuousMaps NormBall.
From Quince.Differential Require Import PicardMap PicardBounds PicardLindelof.

Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. Continuity from the coordinates *)

(** Finitely many positive radii have a positive common lower bound. *)
Lemma fin_common_radius (k : nat) (r : Fin k -> R) (hr : forall i, 0 < r i)
  : {q : R & (0 < q) * (forall i, q ≤ r i)}%type.
Proof.
  induction k as [|k IH].
  - exact (1; (Rlt_0_1, fun i => Empty_rec i)).
  - destruct (IH (fun i => r (inl i)) (fun i => hr (inl i))) as [q [q0 hq]].
    refine (Rmin q (r (inr tt)); (Rmin_pos _ _ q0 (hr (inr tt)), _)).
    intros [i | []].
    + exact (Rle_trans _ _ _ (Rmin_l _ _) (hq i)).
    + exact (Rmin_r _ _).
Qed.

Section PicardUnique.

  Context `{Funext} {n : nat} (a b : R) (hab : a ≤ b).

  Local Notation V := (fvec (R := R) n).
  Local Notation nV := (inner_norm (dot (n := n))).
  Local Notation I := {s : R & closed_interval a b s}.
  Local Notation dI := (sub_dist Rdist (closed_interval a b)).
  Local Notation C := (CMap dI nV).

  #[local] Instance isnormed_V : IsNormed V nV := isnormed_inner dot.

  Lemma coords_continuous (X : R -> V) (t : R) (hX : forall i, continuity_pt (fun s => X s i) t)
    (e : R) (he : 0 < e)
    : merely {r : R & (0 < r) * (forall s, Rdist t s < r -> nV (X t - X s) < e)}%type.
  Proof.
    pose proof (of_nat_nonneg (A := R) n) as n0.
    pose (e' := e / (of_nat n + 1)).
    assert (he' : 0 < e') by exact (Rdiv_pos _ _ he (ltac:(linarith) : 0 < of_nat n + 1)).
    pose proof (finite_choice _ (fun _ => tt) (fun i => continuity_pt_full _ t (hX i) e' he'))
      as h.
    strip_truncations.
    destruct (fin_common_radius n (fun i => (h i).1) (fun i => fst (h i).2)) as [r [r0 hr]].
    refine (tr (r; (r0, fun s hs => _))). rewrite Rdist_sym in hs.
    assert (k1 : nV (X t - X s) ≤ of_nat n * e').
    { refine (Rle_trans _ _ _ (norm_le_sum_coord _) _).
      rewrite <- (sum_fin_const e' n). apply sum_fin_le. intro i.
      pose proof (snd (h i).2 s (Rlt_le_trans _ _ _ hs (hr i))) as q.
      unfold Rdist in q. rewrite Rabs_minus_sym in q. exact (Rlt_le_incl _ _ q). }
    assert (k2 : (of_nat n + 1) * e' = e).
    { unfold e'. cfield_paths. repeat split; positivity. }
    assert (k3 : of_nat n * e' < (of_nat n + 1) * e').
    { refine (Rmult_lt_compat_r _ _ _ he' _). linarith. }
    linarith.
  Qed.

  (** * 2. A solution as a point of [C([a, b], Rⁿ)] *)

  Context (f : R -> V -> V) (cf : IsContinuousField f) (x0 : V).

  Local Notation K := (picard a b hab f x0 cf).

  Section Solution.

    Context (X : R -> V) (hX : solves_ivp f a b x0 X).

    Definition sol_fun (t : I) : V := X t.1.

    Lemma continuous_sol_fun
      : @IsContinuous I V (open_metric dI) (open_metric (norm_dist nV)) sol_fun.
    Proof.
      apply (snd (continuous_normed_iff Rabs dI nV _)). intros [t [t1 t2]] e he.
      pose proof (coords_continuous X t
                    (fun i => derivable_continuous_pt _ _ _ (snd hX t i t1 t2)) e he) as h.
      strip_truncations. destruct h as [r [r0 h]].
      refine (tr (r; (r0, fun u hu => h u.1 hu))).
    Qed.

    (** [X] on [[a, b]]. *)
    Definition sol_cmap : C := Build_ContinuousMap I V _ _ sol_fun continuous_sol_fun.

    (** * 3. A solution is a fixed point *)

    Lemma sol_integrand (s : R) (s1 : a ≤ s) (s2 : s ≤ b)
      : integrand a b hab f sol_cmap s = f s (X s).
    Proof.
      change (f s (X (clamp a b s)) = f s (X s)). rewrite (clamp_id a b s s1 s2). reflexivity.
    Qed.

    (** Teschl's (2.11): a solution solves the integral equation. *)
    Theorem sol_fixed : K sol_cmap = sol_cmap.
    Proof.
      apply path_cmap; [exact _ .. | ]. intros [t [t1 t2]].
      change (x0 + picard_int a b hab f cf sol_cmap t = X t).
      apply path_forall. intro i.
      change (x0 i + picard_int a b hab f cf sol_cmap t i = X t i).
      pose proof (cont_integrable _ (integrand_coord_continuous a b hab f cf sol_cmap i) a t t1)
        as pr.
      assert (hd : forall s, a ≤ s -> s ≤ t
                   -> derivable_pt_lim (fun s => X s i) s (integrand a b hab f sol_cmap s i)).
      { intros s h1 h2. rewrite (sol_integrand s h1 (Rle_trans _ _ _ h2 t2)).
        exact (snd hX s i h1 (Rle_trans _ _ _ h2 t2)). }
      rewrite (picard_int_riemann a b hab f cf sol_cmap i t t1 pr).
      rewrite (FTC_Riemann (fun s => X s i) _ a t pr hd), (fst hX). cring_paths.
    Qed.

  End Solution.

  (** * 4. Uniqueness *)

  Context (delta : R) (delta0 : 0 ≤ delta) (M L : R) (M0 : 0 ≤ M) (L0 : 0 ≤ L)
    (hM : forall t y, a ≤ t -> t ≤ b -> nV (y - x0) ≤ delta -> nV (f t y) ≤ M)
    (hL : forall t y z, a ≤ t -> t ≤ b -> nV (y - x0) ≤ delta -> nV (z - x0) ≤ delta
          -> nV (f t y - f t z) ≤ L * nV (y - z))
    (hT : of_nat n * (M * (b - a)) ≤ delta) (hk : of_nat n * (L * (b - a)) < 1).

  Local Notation Kb := (picard_ball a b hab f cf x0 delta delta0 M L M0 L0 hM hT).

  (** A fixed point in the ball is a point of [cball], fixed by [Kb]. *)
  Lemma fixed_in_ball (x : C) (hx : K x = x) (bx : InBall a b x0 delta x)
    : {p : cball _ (picard_center a b x0) delta & (p.1 = x) * (Kb p = p)}%type.
  Proof.
    refine ((x; snd (cball_pred_iff _ (picard_center a b x0) delta x)
                  (fst (inball_cball a b x0 delta delta0 x) bx)); (idpath, _)).
    apply path_sigma_hprop. exact hx.
  Qed.

  Theorem picard_unique (X : R -> V) (hX : solves_ivp f a b x0 X)
    (bX : forall t, a ≤ t -> t ≤ b -> nV (X t - x0) ≤ delta)
    (x : C) (hx : K x = x) (bx : InBall a b x0 delta x)
    (t : R) (t1 : a ≤ t) (t2 : t ≤ b)
    : X t = picard_sol a b hab f x0 cf x t.
  Proof.
    destruct (fixed_in_ball (sol_cmap X hX) (sol_fixed X hX)
                (fun s => bX s.1 (fst s.2) (snd s.2))) as [p [ep fp]].
    destruct (fixed_in_ball x hx bx) as [q [eq fq]].
    pose proof (ap pr1 (fixed_point_unique (cball_dist _ (picard_center a b x0) delta) _ Kb
                          (IsContraction0 := iscontraction_picard_ball a b hab f cf x0 delta
                                               delta0 M L M0 L0 hM hL hT hk) p q fp fq)) as e.
    rewrite (picard_sol_at a b hab f x0 cf x hx (t; (t1, t2))), <- eq, <- e, ep.
    reflexivity.
  Qed.

  (** Two solutions in the ball agree on [[a, b]]. *)
  Corollary ivp_unique (X Y : R -> V) (hX : solves_ivp f a b x0 X)
    (hY : solves_ivp f a b x0 Y)
    (bX : forall t, a ≤ t -> t ≤ b -> nV (X t - x0) ≤ delta)
    (bY : forall t, a ≤ t -> t ≤ b -> nV (Y t - x0) ≤ delta)
    (t : R) (t1 : a ≤ t) (t2 : t ≤ b)
    : X t = Y t.
  Proof.
    destruct (picard_fixed_point a b hab f cf x0 delta delta0 M L M0 L0 hM hL hT hk)
      as [x [hx bx]].
    exact (picard_unique X hX bX x hx bx t t1 t2 @ (picard_unique Y hY bY x hx bx t t1 t2)^).
  Qed.

End PicardUnique.

(** The uniqueness part of Teschl's Theorem 2.2, as the contraction gives it: under the
    hypotheses of [picard_lindelof], two solutions on [[t₀, t₀ + T₀]] that stay in [B̄_δ (x₀)]
    agree there. The theorem's unique local solution needs no ball; here both solutions are
    assumed to stay in it, [T₀] is [picard_time], and [f] is continuous on all of [R × Rⁿ].
    Differential/PicardDependence's [ivp_unique_lipschitz] drops the ball for a field
    Lipschitz on all of [[a, b] × Rⁿ]. *)
Theorem picard_lindelof_unique `{Funext} {n : nat}
  (f : R -> fvec (R := R) n -> fvec (R := R) n) (cf : IsContinuousField f) (t0 : R)
  (x0 : fvec (R := R) n) (T delta M L : R) (T0 : 0 < T) (delta0 : 0 < delta) (M0 : 0 ≤ M)
  (L0 : 0 ≤ L)
  (hM : forall t y, t0 ≤ t -> t ≤ t0 + T -> inner_norm dot (y - x0) ≤ delta
        -> inner_norm dot (f t y) ≤ M)
  (hL : forall t y z, t0 ≤ t -> t ≤ t0 + T -> inner_norm dot (y - x0) ≤ delta
        -> inner_norm dot (z - x0) ≤ delta
        -> inner_norm dot (f t y - f t z) ≤ L * inner_norm dot (y - z))
  (X Y : R -> fvec (R := R) n)
  (hX : solves_ivp f t0 (t0 + picard_time (n := n) T delta M L) x0 X)
  (hY : solves_ivp f t0 (t0 + picard_time (n := n) T delta M L) x0 Y)
  (bX : forall t, t0 ≤ t -> t ≤ t0 + picard_time (n := n) T delta M L
        -> inner_norm dot (X t - x0) ≤ delta)
  (bY : forall t, t0 ≤ t -> t ≤ t0 + picard_time (n := n) T delta M L
        -> inner_norm dot (Y t - x0) ≤ delta)
  (t : R) (t1 : t0 ≤ t) (t2 : t ≤ t0 + picard_time (n := n) T delta M L)
  : X t = Y t.
Proof.
  pose proof (picard_time_pos (n := n) T delta M L T0 delta0 M0 L0) as p0.
  pose proof (picard_time_le (n := n) T delta M L) as p1.
  assert (e : t0 + picard_time (n := n) T delta M L - t0 = picard_time (n := n) T delta M L)
    by cring_paths.
  assert (hab : t0 ≤ t0 + picard_time (n := n) T delta M L) by linarith.
  refine (ivp_unique t0 _ hab f cf x0 delta (Rlt_le_incl _ _ delta0) M L M0 L0
            (fun s y s1 s2 => hM s y s1 _) (fun s y z s1 s2 => hL s y z s1 _) _ _
            X Y hX hY bX bY t t1 t2).
  - linarith.
  - linarith.
  - rewrite e. apply (picard_time_ball T delta M L); assumption.
  - rewrite e. apply (picard_time_contraction T delta M L); assumption.
Qed.

(** * 5. Examples *)

Example sol_fun_at `{Funext} {n : nat} (a b : R) (X : R -> fvec (R := R) n)
  (t : {s : R & closed_interval a b s})
  : sol_fun a b X t = X t.1
  := idpath.

End Classical.
