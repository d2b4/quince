(** Integral curves of a vector field on a manifold, and how they read in a chart. A curve
    [γ : R → M] is an integral curve of [X] on [(a, b)] when every smooth [f] has
    [(f ∘ γ)'(t) = (X f)(γ t)] there ([IsIntegralCurve]); this is Michor's [γ'(t) = X(γ(t))]
    with the tangent vector [γ'(t)] read as the derivation [f ↦ (f ∘ γ)'(t)], so it needs no
    tangent bundle and asks no smoothness of [γ]. Along such a curve a smooth function positive
    at [γ t] stays positive near [t] ([integral_curve_pos]), since [f ∘ γ] is differentiable.

    In a chart, with the chart field [F] of Differential/ChartField on a ball [B(c, r)]:
    - a solution of [y' = F(y)] in the ball gives the integral curve [ψᵢ ∘ y]
      ([integral_curve_of_chart]), by the chain rule along a curve (Differential/CurveChain);
    - where the chart bump [β] is positive at [γ t], the coordinates [φᵢ ∘ γ] solve
      [y' = F(y)] at [t] ([chart_of_integral_curve]): near [t], [φᵢ(γ s)ⱼ = cⱼ + Yⱼ(γ s) / β(γ s)]
      with [Yⱼ] the cut-off coordinate, and the quotient rule gives [Fⱼ].

    Written here, following Michor, *Topics in Differential Geometry* (2008), author's PDF,
    3.5, p. 23 (rendered 2026-11-20), for the definition, where [c] is a smooth curve on an
    interval [J] and [c'(t) = Tₜc.1]; here [J] is open and [γ'(t)] is a derivation.

    Contents:
    1. Integral curves
    2. From the chart to the manifold
    3. From the manifold to the chart

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Universes.TruncType.
From Quince.Hierarchy Require Import FinSets Operations Notations Orders Subsets CRingTactic
  CFieldTactic.
From Quince.Reals Require Import Axioms Laws Derived Order Inequalities Abs Dist MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import FunctionLimits Continuity Derivatives Reciprocal PartialIncrement
  OpenVec.
From Quince.Topology Require Import Space FilterLimit.
From Quince.Differential Require Import Chart Atlas SmoothBump ClosedBall ChartBump ChartExtend
  Tangent ChartDerivation TangentChart VectorField CurveChain ChartField.

Local Open Scope hierarchy_scope.

Section IntegralCurve.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} `{PropResizing} {M : Type} `{IsTopology M}
    `{!IsHausdorff M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
    (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
    (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}.

  Local Notation V := (fvec (R := R) n).

  (** * 1. Integral curves *)

  (** Michor's [γ'(t) = X(γ(t))] on [(a, b)], tested on every smooth function. *)
  Definition IsIntegralCurve (X : vector_field psi Vc) (a b : R) (gam : R -> M) : Type
    := forall t, a < t -> t < b -> forall f : smooth_function psi Vc,
       derivable_pt_lim (fun s => f.1 (gam s)) t ((X.1 f).1 (gam t)).

  Example isintegralcurve_at (X : vector_field psi Vc) (a b : R) (gam : R -> M)
    : IsIntegralCurve X a b gam
      = forall t, a < t -> t < b -> forall f : smooth_function psi Vc,
        derivable_pt_lim (fun s => f.1 (gam s)) t ((X.1 f).1 (gam t))
    := idpath.

  (** Michor's 3.12 at [t = 0]: [(f ∘ γ)'(0) = (X f)(γ 0)]. *)
  Example lie_derivative_function (X : vector_field psi Vc) (eps : R) (gam : R -> M)
      (pe : 0 < eps) (hg : IsIntegralCurve X (- eps) eps gam) (f : smooth_function psi Vc)
    : derivable_pt_lim (fun s => f.1 (gam s)) 0 ((X.1 f).1 (gam 0)).
  Proof. refine (hg 0 _ pe f). linarith. Qed.

  (** A smooth function positive at [γ t] stays positive near [t]. *)
  Lemma integral_curve_pos (X : vector_field psi Vc) (a b : R) (gam : R -> M)
      (hg : IsIntegralCurve X a b gam) (t : R) (ta : a < t) (tb : t < b)
    (f : smooth_function psi Vc) (pf : 0 < f.1 (gam t))
    : merely {h : R & prod (0 < h)
                (forall s, Rdist s t < h -> prod (prod (a < s) (s < b)) (0 < f.1 (gam s)))}.
  Proof.
    pose proof (derivable_continuous_pt _ _ _ (hg t ta tb f)) as cf.
    refine (Trunc_functor (-1) _ (continuity_pt_full _ t cf _ pf)). intros [d [pd hd]].
    assert (p1 : 0 < t - a) by linarith. assert (p2 : 0 < b - t) by linarith.
    pose proof (Rmin_glb_lt _ _ 0 p1 p2) as p3. pose proof (Rmin_glb_lt _ _ 0 pd p3) as p4.
    refine (Rmin d (Rmin (t - a) (b - t)); (p4, fun s hs => _)).
    pose proof (Rmin_l d (Rmin (t - a) (b - t))) as m1.
    pose proof (Rmin_r d (Rmin (t - a) (b - t))) as m2.
    pose proof (Rmin_l (t - a) (b - t)) as m3. pose proof (Rmin_r (t - a) (b - t)) as m4.
    unfold Rdist in hs. destruct (Rabs_def2 _ _ hs) as [s1 s2].
    pose proof (hd s ltac:(unfold Rdist; linarith)) as k. unfold Rdist in k.
    destruct (Rabs_def2 _ _ k) as [k1 k2].
    refine ((_, _), _); linarith.
  Qed.

  (** * 2. From the chart to the manifold *)

  (** A solution of [y' = F(y)] in the ball is, through [ψᵢ], an integral curve. *)
  Theorem integral_curve_of_chart (X : vector_field psi Vc) (i : I) (c : V) (r : R)
      (sB : subset (vec_closed_ball c r) (Vc i)) (a b : R) (y : R -> V)
    (hin : forall t, a < t -> t < b -> vec_open_ball c r (y t))
    (hy : forall t j, a < t -> t < b
          -> derivable_pt_lim (fun s => y s j) t (chart_field Uc phi psi Vc X i c r sB (y t) j))
    : IsIntegralCurve X a b (fun s => psi i (y s)).
  Proof.
    intros t ta tb f.
    pose proof (open_ball_sub Vc i c r sB (y t) (hin t ta tb)) as vy.
    pose proof (curve_chain (Vc i) (atlas_open_cod Uc phi psi Vc i) (fun z => f.1 (psi i z)) (f.2 i)
                  y t (chart_field Uc phi psi Vc X i c r sB (y t)) (fun j => hy t j ta tb) vy
                  (fun j => chart_partial Uc phi psi Vc f i (y t) vy j)
                  (fun j => chart_partial_spec Uc phi psi Vc f i (y t) vy j)) as d.
    refine (transport (derivable_pt_lim _ t) _ d).
    rewrite (chart_field_expand Uc phi psi Vc X i c r sB (y t) (hin t ta tb) vy f).
    apply sum_fin_ext; intro j. cring_paths.
  Qed.

  (** * 3. From the manifold to the chart *)

  (** Where the chart bump is positive, the point lies in the chart. *)
  Lemma chart_bump_pos_dom (i : I) (c : V) (r : R) (z : M) (hp : 0 < chart_bump Uc phi i c r z)
    : Uc i z.
  Proof.
    unfold chart_bump in hp. destruct (LEM (Uc i z) _) as [u | nu]; [exact u|].
    destruct (Rlt_irrefl _ hp).
  Qed.

  (** Where [β] is positive at [γ t], [φᵢ ∘ γ] solves [y' = F(y)] at [t]. *)
  Theorem chart_of_integral_curve (X : vector_field psi Vc) (a b : R) (gam : R -> M)
      (hg : IsIntegralCurve X a b gam) (i : I) (c : V) (r : R)
    (sB : subset (vec_closed_ball c r) (Vc i)) (t : R) (ta : a < t) (tb : t < b)
    (pos : 0 < chart_bump Uc phi i c r (gam t)) (j : Fin n)
    : derivable_pt_lim (fun s => phi i (gam s) j) t
        (chart_field Uc phi psi Vc X i c r sB (phi i (gam t)) j).
  Proof.
    set (bt := chart_bump_sf Uc phi psi Vc i c r sB).
    set (Y := chart_coord Uc phi psi Vc i c r sB j).
    assert (read : forall s, 0 < chart_bump Uc phi i c r (gam s)
                   -> prod (bt.1 (gam s) = ball_bump c r (phi i (gam s)))
                        (Y.1 (gam s) = ball_bump c r (phi i (gam s)) * (phi i (gam s) j - c j))).
    { intros s ps. pose proof (chart_bump_pos_dom i c r _ ps) as us. split.
      - exact (chart_bump_on Uc phi i c r _ us).
      - exact (chart_extend_on Uc phi i c r _ _ us). }
    assert (eq : forall s, 0 < chart_bump Uc phi i c r (gam s)
                 -> c j + Y.1 (gam s) / bt.1 (gam s) = phi i (gam s) j).
    { intros s ps. destruct (read s ps) as [e1 e2]. rewrite e2, e1.
      change (0 < bt.1 (gam s)) in ps. rewrite e1 in ps. cfield_paths. exact (Rlt_neq _ ps). }
    pose proof (Rlt_neq _ pos) as nz.
    pose proof (derivable_pt_lim_plus _ _ t _ _ (derivable_pt_lim_const (c j) t)
                  (derivable_pt_lim_div _ _ t _ _ nz (hg t ta tb Y) (hg t ta tb bt)))
      as d.
    refine (transport (derivable_pt_lim _ t) _
              (derivable_pt_lim_near _ _ t _ (eq t pos) _ d)).
    - pose proof (chart_bump_pos_dom i c r _ pos) as ut.
      unfold chart_field. rewrite (chart_left (IsChart := atlas_chart i) _ ut).
      destruct (read t pos) as [e1 e2]. change (bt.1 (gam t) = ball_bump c r (phi i (gam t))) in e1.
      change (0 + ((X.1 Y).1 (gam t) * bt.1 (gam t) - Y.1 (gam t) * (X.1 bt).1 (gam t))
                  / (bt.1 (gam t) * bt.1 (gam t))
              = ((X.1 Y).1 (gam t) - (phi i (gam t) j - c j) * (X.1 bt).1 (gam t))
                / ball_bump c r (phi i (gam t))).
      rewrite e2, e1. change (0 < bt.1 (gam t)) in pos. rewrite e1 in pos.
      cfield_paths. exact (Rlt_neq _ pos).
    - refine (Trunc_functor (-1) _ (integral_curve_pos X a b gam hg t ta tb bt pos)).
      intros [h [ph hh]]. refine (h; (ph, fun s _ hs => eq s (snd (hh s hs)))).
  Qed.

End IntegralCurve.
