(** The winding integral [W = ∫_γ dz / (z - c)] of a path that follows a circle about [c]
    and leaves it only inside an open star-shaped set [V] that misses [c]: [W = 2πi]
    ([winding_circle_notch]). Along an arc of the circle from angle [u] to angle [v] the
    integrand is the constant [i], so the arc gives [i (v - u)]
    ([Ccircle_arc_integral_inv]); [1 / (z - c)] is holomorphic on [V], so a path in [V]
    with the arc's ends gives the same integral when the arc lies in [V]
    ([winding_arc_replace], by Cauchy's theorem on [V]). The circle on [[θ, 2π - θ]],
    followed by a path in [V] to the circle's point at [2π + θ], which is its point at [θ]
    ([Ccircle_period]), gives [i (2π - 2θ) + i · 2θ = 2πi].

    The open half-plane [Re z > x₀] ([Chalf_right]) is a set to use for [V]: it is open,
    star-shaped about each of its points, and misses [0] when [x₀ ≥ 0].

    Written here, for T. Tao, Math 246A Notes 3, "Cauchy's theorem and its consequences"
    (2016, the web page, read 2026-11-20), Definition 40 and the remark after it, that
    [W_γ(z₀) = 1] when [γ] is homotopic to a circle about [z₀] in [C ∖ {z₀}]. Here [W] is
    the integral itself, so the value is [2πi]; the homotopy is replaced by an arc of the
    circle and Cauchy's theorem on a star-shaped open set ([star_path_independent]); and
    the case is the one worked out here, a path that leaves the circle only inside such
    a set.

    Contents:
    1. Arcs of the circle
    2. Replacing an arc
    3. The circle with a notch
    4. A half-plane

    Layer: Complex.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics Truncations.Core ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import List Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities MinMax AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity Derivatives TrigSeries TrigDerivative TrigIdentities
  Pi Tan Complex ComplexModulus.
From Quince.Complex Require Import CLimit CDerivative CDerivativeRational CIntegral CPath
  CPathIntegral CCircle CSegment CStarTube CStarPrimitive CLaurent.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Arcs of the circle *)

Lemma Ccircle_period `{lem : ExcludedMiddle} `{ua : Univalence} (c : C) (r t : R)
  : Ccircle c r (t + 2 * pi) = Ccircle c r t.
Proof.
  assert (e2 : 2 * pi = pi + pi) by cring_paths.
  destruct (sin_cos_plus pi pi) as [es ec].
  assert (s2 : sin (2 * pi) = 0).
  { rewrite e2, es, sin_pi. cring_paths. }
  assert (c2 : cos (2 * pi) = 1).
  { rewrite e2, ec, sin_pi, cos_pi. cring_paths. }
  destruct (sin_cos_plus t (2 * pi)) as [est ect].
  unfold Ccircle. rewrite est, ect, s2, c2.
  apply ap. apply ap. apply path_C; cbn; cring_paths.
Qed.

(** [Ccircle_C1] on any interval [[u, v]], not only [[0, 2π]]. *)
Lemma Ccircle_arc_C1 `{lem : ExcludedMiddle} `{ua : Univalence} (c : C) (r u v : R)
  : IsC1On (Ccircle c r) (Ccircle' r) u v.
Proof.
  refine ((fun t _ _ => Ccircle_deriv c r t), _).
  pose proof (fun t => derivable_continuous_pt _ _ _ (derivable_pt_lim_sin t)) as cs.
  pose proof (fun t => derivable_continuous_pt _ _ _ (derivable_pt_lim_cos t)) as cc.
  split; intros t _ _.
  - exact (continuity_pt_minus _ _ t
             (continuity_pt_mult _ _ t (continuity_pt_const r t) (continuity_pt_opp _ t (cs t)))
             (continuity_pt_mult _ _ t (continuity_pt_const 0 t) (cc t))).
  - exact (continuity_pt_plus _ _ t
             (continuity_pt_mult _ _ t (continuity_pt_const r t) (cc t))
             (continuity_pt_mult _ _ t (continuity_pt_const 0 t) (continuity_pt_opp _ t (cs t)))).
Qed.

Lemma Ccircle_arc_piecewise `{lem : ExcludedMiddle} `{ua : Univalence} (c : C) (r u v : R)
  (huv : u ≤ v) : IsPiecewiseC1 (Ccircle c r) (Ccircle' r) u nil v.
Proof. exact (IsC1On_piece _ _ u v huv (Ccircle_arc_C1 c r u v)). Qed.

Lemma Ccircle_arc_integral_inv `{lem : ExcludedMiddle} `{ua : Univalence} (c : C) (r u v : R)
  (hr : 0 < r) (huv : u ≤ v)
  : has_path_integral (fun z => / (z - c)) (Ccircle c r) (Ccircle' r) u v (C_of_R (v - u) * Ci).
Proof.
  pose proof (C_has_integral_const Ci u v huv) as H0.
  assert (e : Ci * C_of_R (v - u) = C_of_R (v - u) * Ci) by cring_paths.
  rewrite e in H0.
  exact (C_has_integral_ext _ _ u v _ (fun t => (Ccircle_integrand c r t hr)^) H0).
Qed.

(** At [u = 0] and [v = 2π] it is [Ccircle_integral_inv]. *)
Example Ccircle_arc_integral_full `{lem : ExcludedMiddle} `{ua : Univalence} (c : C) (r : R)
  (hr : 0 < r)
  : has_path_integral (fun z => / (z - c)) (Ccircle c r) (Ccircle' r) 0 (2 * pi)
      (C_of_R (2 * pi) * Ci).
Proof.
  pose proof (Ccircle_arc_integral_inv c r 0 (2 * pi) hr two_pi_nonneg) as H.
  assert (e : 2 * pi - 0 = 2 * pi) by cring_paths.
  rewrite e in H. exact H.
Qed.

(** * 2. Replacing an arc *)

Lemma holomorphic_inv_sub `{lem : ExcludedMiddle} `{ua : Univalence} (V : C -> Type) (c : C)
  (hc : V c -> Empty)
  : holomorphic_on V (fun z => / (z - c)) (fun z => - (1 / ((z - c) * (z - c)))).
Proof.
  intros z hz.
  assert (n : z <> c) by (intro e; destruct e; exact (hc hz)).
  exact (C_derivable_pt_lim_inv _ z 1 (C_sub_neq z c n) (C_derivable_sub c z)).
Qed.

(** A path in [V] from the circle's point at [u] to its point at [v], with the arc
    between them in [V], has winding integral [i (v - u)]. *)
Lemma winding_arc_replace `{lem : ExcludedMiddle} `{ua : Univalence} (V : C -> Type) (p : C)
  (hopen : C_open V) (hstar : C_star_shaped V p) (c : C) (hc : V c -> Empty) (r u v : R)
  (hr : 0 < r) (huv : u ≤ v) (harc : forall t, u ≤ t -> t ≤ v -> V (Ccircle c r t))
  (g g' : R -> C) (a b : R) (ts : list R) (hg : IsPiecewiseC1 g g' a ts b)
  (hin : forall t, a ≤ t -> t ≤ b -> V (g t))
  (ea : g a = Ccircle c r u) (eb : g b = Ccircle c r v)
  : has_path_integral (fun z => / (z - c)) g g' a b (C_of_R (v - u) * Ci).
Proof.
  assert (cont : forall t, a ≤ t -> t ≤ b -> C_continuous_at (fun z => / (z - c)) (g t)).
  { intros t t0 t1. refine (Cinv_sub_continuous c (g t) (C_sub_neq _ _ _)).
    intro e. apply hc. rewrite <- e. exact (hin t t0 t1). }
  destruct (path_integral_exists _ g g' a b ts hg cont) as [I HI].
  pose proof (star_path_independent V _ _ p hopen hstar (holomorphic_inv_sub V c hc)
                g g' (Ccircle c r) (Ccircle' r) a b u v ts nil hg
                (Ccircle_arc_piecewise c r u v huv) hin harc ea eb I _ HI
                (Ccircle_arc_integral_inv c r u v hr huv)) as e.
  rewrite <- e. exact HI.
Qed.

(** * 3. The circle with a notch *)

(** A path that is the circle on [[θ, 2π - θ]], with derivative the circle's off the two
    ends, and then runs inside [V] to the circle's point at [2π + θ], has winding integral
    [2πi]. *)
Theorem winding_circle_notch `{lem : ExcludedMiddle} `{ua : Univalence} (V : C -> Type) (p : C)
  (hopen : C_open V) (hstar : C_star_shaped V p) (c : C) (hc : V c -> Empty) (r th T : R)
  (hr : 0 < r) (h0 : 0 ≤ th) (hpi : th ≤ pi)
  (harc : forall t, 2 * pi - th ≤ t -> t ≤ 2 * pi + th -> V (Ccircle c r t))
  (g g' : R -> C) (ts : list R)
  (eg : forall t, th ≤ t -> t ≤ 2 * pi - th -> g t = Ccircle c r t)
  (eg' : forall t, th < t -> t < 2 * pi - th -> g' t = Ccircle' r t)
  (hg : IsPiecewiseC1 g g' (2 * pi - th) ts T)
  (hin : forall t, 2 * pi - th ≤ t -> t ≤ T -> V (g t))
  (eT : g T = Ccircle c r (2 * pi + th))
  : has_path_integral (fun z => / (z - c)) g g' th T (C_of_R (2 * pi) * Ci).
Proof.
  assert (hth : th ≤ 2 * pi - th) by linarith.
  assert (H1 : has_path_integral (fun z => / (z - c)) g g' th (2 * pi - th)
                 (C_of_R ((2 * pi - th) - th) * Ci)).
  { refine (C_has_integral_agree_open _ _ th (2 * pi - th) _ hth _
              (Ccircle_arc_integral_inv c r th (2 * pi - th) hr hth)).
    intros t t0 t1. cbn beta.
    rewrite (eg t (Rlt_le_incl _ _ t0) (Rlt_le_incl _ _ t1)), (eg' t t0 t1). reflexivity. }
  assert (huv : 2 * pi - th ≤ 2 * pi + th) by linarith.
  pose proof (winding_arc_replace V p hopen hstar c hc r _ _ hr huv harc g g' _ T ts hg hin
                (eg _ hth (Rle_refl _)) eT) as H2.
  pose proof (path_integral_concat _ g g' th (2 * pi - th) T _ _ H1 H2) as H.
  assert (e : C_of_R ((2 * pi - th) - th) * Ci + C_of_R ((2 * pi + th) - (2 * pi - th)) * Ci
              = C_of_R (2 * pi) * Ci) by (apply path_C; cbn; cring_paths).
  rewrite e in H. exact H.
Qed.

(** Such a path is closed. *)
Lemma winding_circle_notch_closed `{lem : ExcludedMiddle} `{ua : Univalence} (c : C)
  (r th T : R) (h0 : 0 ≤ th) (hpi : th ≤ pi) (g : R -> C)
  (eg : forall t, th ≤ t -> t ≤ 2 * pi - th -> g t = Ccircle c r t)
  (eT : g T = Ccircle c r (2 * pi + th))
  : g T = g th.
Proof.
  assert (hth : th ≤ 2 * pi - th) by linarith.
  assert (e : 2 * pi + th = th + 2 * pi) by cring_paths.
  rewrite eT, (eg th (Rle_refl th) hth), e. exact (Ccircle_period c r th).
Qed.

(** * 4. A half-plane *)

Definition Chalf_right (x0 : R) (z : C) : Type
  := x0 < Re z.

Example Chalf_right_one `{lem : ExcludedMiddle} `{ua : Univalence} : Chalf_right 0 1.
Proof. exact Rlt_0_1. Qed.

Lemma Chalf_right_misses_0 `{lem : ExcludedMiddle} `{ua : Univalence} (x0 : R) (h : 0 ≤ x0)
  : Chalf_right x0 0 -> Empty.
Proof. intro e. change (x0 < 0) in e. exact (Rlt_irrefl 0 (Rle_lt_trans _ _ _ h e)). Qed.

(** Star-shaped about each of its points, so convex. *)
Lemma C_star_shaped_half_right `{lem : ExcludedMiddle} `{ua : Univalence} (x0 : R) (p : C)
  (hp : Chalf_right x0 p) : C_star_shaped (Chalf_right x0) p.
Proof.
  intros z t hz t0 t1. unfold Chalf_right in *.
  set (m := Rmin (Re p - x0) (Re z - x0)).
  assert (pm : 0 < m) by (apply Rmin_pos; linarith).
  pose proof (Rmin_l (Re p - x0) (Re z - x0)) as ml.
  pose proof (Rmin_r (Re p - x0) (Re z - x0)) as mr.
  fold m in ml, mr.
  assert (q1 : 0 ≤ 1 - t) by linarith.
  assert (q2 : 0 ≤ Re p - x0 - m) by linarith.
  assert (q3 : 0 ≤ Re z - x0 - m) by linarith.
  pose proof (Rmult_le_pos _ _ q1 q2) as A. pose proof (Rmult_le_pos _ _ t0 q3) as B.
  assert (e : Re (Csegment p z t) = x0 + m + (1 - t) * (Re p - x0 - m) + t * (Re z - x0 - m))
    by (cbn; cring_paths).
  rewrite e. linarith.
Qed.

Lemma C_open_half_right `{lem : ExcludedMiddle} `{ua : Univalence} (x0 : R)
  : C_open (Chalf_right x0).
Proof.
  intros z hz. unfold Chalf_right in *. apply tr.
  assert (pe : 0 < Re z - x0) by linarith.
  refine (Re z - x0; (pe, fun w hw => _)).
  pose proof (Rabs_Re_le (w - z)) as a.
  pose proof (Rabs_opp_le (Re (w - z))) as b.
  assert (e : Re (w - z) = Re w - Re z) by (cbn; cring_paths).
  rewrite e in a, b. change (x0 < Re w). linarith.
Qed.
