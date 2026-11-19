(** Lipschitz dependence on the initial value: for [f] [L]-Lipschitz in its second argument on
    [[a, b] × Rⁿ], two solutions of [x' = f (t, x)] on [[a, b]], from [x₀] and [y₀], satisfy
    [‖X t - Y t‖ ≤ ‖x₀ - y₀‖ e^{n L (t - a)}] ([lipschitz_dependence]).

    By Differential/PicardUnique each solution, restricted to [[a, b]], is a fixed point of its
    Picard map, so [X t - Y t = (x₀ - y₀) + ∫ₐᵗ (f (s, X s) - f (s, Y s)) ds], coordinatewise.
    Each coordinate of the integral is at most [L ∫ₐᵗ ‖X s - Y s‖ ds] in absolute value, and the
    Euclidean norm is at most the sum of the [n] coordinates, so [φ t = ‖X t - Y t‖] satisfies
    [φ t ≤ ‖x₀ - y₀‖ + n L ∫ₐᵗ φ] ([sol_dist_le]). Section 5's integral needs [φ] continuous on
    all of [R], so [φ] is taken through Differential/PicardMap's extension [ext]
    ([ext_dist]). Analysis/Gronwall then gives the bound, and equal initial values give equal
    solutions, with no ball ([ivp_unique_lipschitz]).

    Original; G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, the author's
    preliminary version of the AMS book (preface dated April 2012), section 2.4, (2.43), p. 44,
    the case [f = g] of Theorem 2.8, p. 43, here with [n L] for Teschl's [L].

    Contents:
    1. The distance of two solutions
    2. The integral estimate
    3. Lipschitz dependence
    4. Examples

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Monoid OrderedRing
  OrderedField CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum FiniteSumRing.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import Exp Continuity Integral IntegralLinear ParamContinuity Primitive
  Gronwall.
From Quince.Topology Require Import RealMetric CompactInterval CompactSubspace
  ContinuousMap InnerNorm Hilbert.
From Quince.Functional Require Import Normed NormedInstances ContinuousMaps.
From Quince.Differential Require Import PicardMap PicardBounds PicardUnique.

Local Open Scope hierarchy_scope.

Section PicardDependence.

  Context `{Funext} {n : nat} (a b : R) (hab : a ≤ b).

  Local Notation V := (fvec (R := R) n).
  Local Notation nV := (inner_norm (dot (n := n))).
  Local Notation dI := (sub_dist Rdist (closed_interval a b)).
  Local Notation C := (CMap dI nV).

  #[local] Instance isnormed_V `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsNormed V nV := isnormed_inner dot.

  (** * 1. The distance of two solutions *)

  (** [s ↦ ‖x s - y s‖], extended to [R] as constant outside [[a, b]]. *)
  Definition ext_dist `{lem : ExcludedMiddle} `{ua : Univalence}
      (x y : C) (s : R) : R := nV (ext a b hab (x - y) s).

  Lemma ext_dist_continuous `{lem : ExcludedMiddle} `{ua : Univalence}
      (x y : C) (s : R) : continuity_pt (ext_dist x y) s.
  Proof.
    apply continuity_pt_of_full. intros e he.
    pose proof (ext_continuous a b hab (x - y) s e he) as h. strip_truncations.
    destruct h as [r [r0 h]].
    refine (tr (r; (r0, fun s' hs => _))). rewrite Rdist_sym in hs.
    refine (Rle_lt_trans _ _ _ _ (h s' hs)).
    unfold Rdist. rewrite Rabs_minus_sym.
    exact (normed_triangle_inv Rabs nV _ _).
  Qed.

  Lemma ext_dist_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (x y : C) (t : R) (t1 : a ≤ t) (t2 : t ≤ b)
    : ext_dist x y t = nV (x (t; (t1, t2)) - y (t; (t1, t2))).
  Proof. unfold ext_dist. rewrite (ext_at a b hab (x - y) (t; (t1, t2))). reflexivity. Qed.

  (** * 2. The integral estimate *)

  Context (f : R -> V -> V) (L : R) (L0 : 0 ≤ L).

  Local Notation G := (integrand a b hab f).
  Local Notation P cf := (picard_int a b hab f cf).

  Lemma picard_int_diff_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (cf : IsContinuousField f)
      (hL : forall t y z, a ≤ t -> t ≤ b -> nV (f t y - f t z) ≤ L * nV (y - z))
      (x y : C) (t : R) (t1 : a ≤ t) (t2 : t ≤ b)
    : nV ((P cf) x t - (P cf) y t) ≤ of_nat n * L * primitive (ext_dist x y) (ext_dist_continuous x y) a t.
  Proof.
    refine (Rle_trans _ _ _ (norm_le_sum_coord _) _).
    pose proof (cont_integrable _ (ext_dist_continuous x y) a t t1) as pd.
    rewrite (primitive_le _ _ a t t1 pd).
    assert (q : of_nat n * L * RiemannInt _ a t pd
                = sum_fin n (fun _ => L * RiemannInt (ext_dist x y) a t pd)).
    { rewrite sum_fin_const. cring_paths. }
    rewrite q. apply sum_fin_le. intro i.
    change (Rabs ((P cf) x t i - (P cf) y t i) ≤ L * RiemannInt (ext_dist x y) a t pd).
    pose proof (cont_integrable _ (integrand_coord_continuous a b hab f cf x i) a t t1) as px.
    pose proof (cont_integrable _ (integrand_coord_continuous a b hab f cf y i) a t t1) as py.
    pose proof (cont_integrable _ (fun s => continuity_pt_scal L _ s (ext_dist_continuous x y s))
                  a t t1) as pL.
    rewrite (picard_int_riemann a b hab f cf x i t t1 px),
      (picard_int_riemann a b hab f cf y i t t1 py), <- (RiemannInt_scal L _ a t pd pL).
    assert (hb : forall s, a ≤ s -> s ≤ t -> Rabs (G x s i - G y s i) ≤ L * ext_dist x y s).
    { intros s s1 s2. refine (Rle_trans _ _ _ (coord_le_norm (G x s - G y s) i) _).
      exact (hL s _ _ s1 (Rle_trans _ _ _ s2 t2)). }
    pose proof (RiemannInt_le _ _ a t (Riemann_integrable_minus _ _ a t px py) pL
                  (fun s s1 s2 => Rle_trans _ _ _ (Rle_abs _) (hb s s1 s2))) as k1.
    pose proof (RiemannInt_le _ _ a t (Riemann_integrable_minus _ _ a t py px) pL
                  (fun s s1 s2 => Rle_trans _ _ _ (Rle_abs _)
                                    (Rle_rewrite_l (Rabs_minus_sym _ _) (hb s s1 s2)))) as k2.
    rewrite (RiemannInt_minus _ _ a t px py) in k1.
    rewrite (RiemannInt_minus _ _ a t py px) in k2.
    apply Rabs_le; linarith.
  Qed.

  Context (x0 y0 : V) (X Y : R -> V).

  Local Notation xX hX := (sol_cmap a b hab f x0 X hX).
  Local Notation xY hY := (sol_cmap a b hab f y0 Y hY).

  Lemma sol_dist_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (cf : IsContinuousField f)
      (hL : forall t y z, a ≤ t -> t ≤ b -> nV (f t y - f t z) ≤ L * nV (y - z))
      (hX : solves_ivp f a b x0 X) (hY : solves_ivp f a b y0 Y) (t : R) (t1 : a ≤ t) (t2 : t ≤ b)
    : ext_dist (xX hX) (xY hY) t
      ≤ nV (x0 - y0) + of_nat n * L * primitive (ext_dist (xX hX) (xY hY)) (ext_dist_continuous (xX hX) (xY hY)) a t.
  Proof.
    rewrite (ext_dist_at (xX hX) (xY hY) t t1 t2).
    pose proof (picard_sol_at a b hab f x0 cf (xX hX) (sol_fixed a b hab f cf x0 X hX) (t; (t1, t2)))
      as eX.
    pose proof (picard_sol_at a b hab f y0 cf (xY hY) (sol_fixed a b hab f cf y0 Y hY) (t; (t1, t2)))
      as eY.
    rewrite <- eX, <- eY. unfold picard_sol. cbn.
    assert (e : x0 + (P cf) (xX hX) t - (y0 + (P cf) (xY hY) t) = (x0 - y0) + ((P cf) (xX hX) t - (P cf) (xY hY) t)).
    { apply path_forall. intro i.
      change (x0 i + (P cf) (xX hX) t i + - (y0 i + (P cf) (xY hY) t i) = x0 i + - y0 i + ((P cf) (xX hX) t i + - (P cf) (xY hY) t i)).
      cring_paths. }
    rewrite e. refine (Rle_trans _ _ _ (inner_norm_triangle dot _ _) _).
    pose proof (picard_int_diff_le cf hL (xX hX) (xY hY) t t1 t2). linarith.
  Qed.

  (** * 3. Lipschitz dependence *)

  (** Teschl's (2.43), with [n L], for [f] [L]-Lipschitz on all of [[a, b] × Rⁿ]: his set [V]
      containing the graphs is [[a, b] × Rⁿ]. *)
  Theorem lipschitz_dependence `{lem : ExcludedMiddle} `{ua : Univalence}
      (cf : IsContinuousField f)
      (hL : forall t y z, a ≤ t -> t ≤ b -> nV (f t y - f t z) ≤ L * nV (y - z))
      (hX : solves_ivp f a b x0 X) (hY : solves_ivp f a b y0 Y) (t : R) (t1 : a ≤ t) (t2 : t ≤ b)
    : nV (X t - Y t) ≤ nV (x0 - y0) * exp (of_nat n * L * (t - a)).
  Proof.
    pose proof (gronwall (ext_dist (xX hX) (xY hY)) a b (nV (x0 - y0)) (of_nat n * L)
                  (Rmult_le_pos _ _ (of_nat_nonneg n) L0) (ext_dist_continuous (xX hX) (xY hY)) (sol_dist_le cf hL hX hY) t t1 t2)
      as g.
    rewrite (ext_dist_at (xX hX) (xY hY) t t1 t2) in g. exact g.
  Qed.

End PicardDependence.

(** For [f] Lipschitz on all of [[a, b] × Rⁿ], a solution is unique on [[a, b]]. *)
Corollary ivp_unique_lipschitz `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {n : nat} (a b : R) (hab : a ≤ b)
  (f : R -> fvec (R := R) n -> fvec (R := R) n) (cf : IsContinuousField f) (L : R) (L0 : 0 ≤ L)
  (hL : forall t y z, a ≤ t -> t ≤ b
        -> inner_norm dot (f t y - f t z) ≤ L * inner_norm dot (y - z))
  (x0 : fvec (R := R) n) (X Y : R -> fvec (R := R) n) (hX : solves_ivp f a b x0 X)
  (hY : solves_ivp f a b x0 Y) (t : R) (t1 : a ≤ t) (t2 : t ≤ b)
  : X t = Y t.
Proof.
  pose proof (lipschitz_dependence a b hab f L L0 x0 x0 X Y cf hL hX hY t t1 t2) as k.
  assert (z : inner_norm dot (x0 - x0) * exp (of_nat n * L * (t - a)) = 0).
  { rewrite (group_inv_r (op := plus) x0), (inner_norm_zero dot). cring_paths. }
  rewrite z in k.
  pose proof (inner_norm_zero_eq dot _ (Rle_antisym _ _ k (inner_norm_nonneg dot (X t - Y t))))
    as e.
  apply path_forall. intro i. pose proof (ap10 e i) as ei.
  change (X t i + - Y t i = 0) in ei. linarith.
Qed.

(** * 4. Examples *)

Example ext_dist_at_clamp `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {n : nat} (a b : R) (hab : a ≤ b)
  (x y : CMap (sub_dist Rdist (closed_interval a b)) (inner_norm (dot (n := n)))) (s : R)
  : ext_dist a b hab x y s = inner_norm dot (x (clamp_pt a b hab s) - y (clamp_pt a b hab s))
  := idpath.
