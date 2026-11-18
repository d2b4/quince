(** A continuous nonnegative function with integral zero on [[a, b]], where
    [a < b], is zero on [[a, b]] ([RiemannInt_nonneg_zero]). The maximum modulus
    principle on a disc uses it.

    Original, against Analysis/IntegralLinear, IntegralAdditive. The endpoints
    need [a < b]: on a single point every function has integral zero.

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Dist MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Continuity ExtremeValue Integral IntegralLinear
  IntegralAdditive.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Lemma RiemannInt_ge_const (g : R -> R) (k u v : R) (uv : u ≤ v) (pr : Riemann_integrable g u v)
  (h : forall y, u ≤ y -> y ≤ v -> k ≤ g y)
  : k * (v - u) ≤ RiemannInt g u v pr.
Proof.
  pose proof (Riemann_integrable_const k u v uv) as pc.
  pose proof (RiemannInt_le _ _ u v pc pr h) as K.
  rewrite (RiemannInt_const k u v pc) in K. exact K.
Qed.

Theorem RiemannInt_nonneg_zero (g : R -> R) (a b : R) (hab : a < b) (hc : continuous_on g a b)
  (h0 : forall t, a ≤ t -> t ≤ b -> 0 ≤ g t) (pr : Riemann_integrable g a b)
  (hI : RiemannInt g a b pr = 0) (t : R) (ht : a ≤ t) (ht' : t ≤ b)
  : g t = 0.
Proof.
  destruct (Rle_lt_dec (g t) 0) as [l | p].
  { exact (Rle_antisym _ _ l (h0 t ht ht')). }
  refine (Empty_rec (Trunc_rec _ (continuity_pt_full g t (hc t ht ht') (g t / 2) (Rhalf_pos _ p)))).
  intros [d [d0 Hd]].
  pose proof (Rhalf_pos _ d0) as d2. pose proof (Rhalf_sum d) as ds.
  pose proof (Rmax_l a (t - d / 2)) as M1. pose proof (Rmax_r a (t - d / 2)) as M2.
  pose proof (Rmin_l b (t + d / 2)) as N1. pose proof (Rmin_r b (t + d / 2)) as N2.
  set (u := Rmax a (t - d / 2)) in *. set (v := Rmin b (t + d / 2)) in *.
  assert (uv : u < v).
  { unfold u, v. apply Rmin_glb_lt; apply Rmax_lub_lt; linarith. }
  assert (ub : u ≤ b) by (apply Rlt_le_incl; linarith).
  pose proof (Rlt_le_incl _ _ uv) as uv0.
  pose (p1 := Riemann_integrable_sub_l g a b u M1 ub pr).
  pose (p2 := Riemann_integrable_sub_r g a b u M1 ub pr).
  pose (p3 := Riemann_integrable_sub_l g u b v uv0 N1 p2).
  pose (p4 := Riemann_integrable_sub_r g u b v uv0 N1 p2).
  pose proof (RiemannInt_Chasles g a u b p1 p2 pr) as C1.
  pose proof (RiemannInt_Chasles g u v b p3 p4 p2) as C2.
  pose proof (RiemannInt_ge_const g 0 a u M1 p1
                (fun y y1 y2 => h0 y y1 (Rle_trans _ _ _ y2 ub))) as B1.
  pose proof (RiemannInt_ge_const g 0 v b N1 p4
                (fun y y1 y2 => h0 y (Rle_trans _ _ _ (Rle_trans _ _ _ M1 uv0) y1) y2)) as B3.
  assert (Lo : forall y, u ≤ y -> y ≤ v -> g t / 2 ≤ g y).
  { intros y y1 y2.
    assert (D : Rdist y t < d) by (apply Rdist_lt_of_bounds; linarith).
    pose proof (fst (Rdist_lt_bounds _ _ _ (Hd y D))) as K.
    pose proof (Rhalf_sum (g t)). apply Rlt_le_incl. linarith. }
  pose proof (RiemannInt_ge_const g _ u v uv0 p3 Lo) as B2.
  assert (Q : 0 < g t / 2 * (v - u)).
  { refine (Rmult_lt_0_compat _ _ (Rhalf_pos _ p) _). linarith. }
  assert (e1 : (0 : R) * (u - a) = 0) by cring_paths.
  assert (e3 : (0 : R) * (b - v) = 0) by cring_paths.
  rewrite e1 in B1. rewrite e3 in B3.
  linarith.
Qed.

Example RiemannInt_nonneg_zero_const (a b t : R) (hab : a < b) (ht : a ≤ t) (ht' : t ≤ b)
  (pr : Riemann_integrable (fun _ => 0) a b) (hI : RiemannInt (fun _ => 0) a b pr = 0)
  : (fun _ : R => 0 : R) t = 0.
Proof.
  exact (RiemannInt_nonneg_zero _ a b hab (continuous_on_const 0 a b) (fun _ _ _ => Rle_refl 0)
           pr hI t ht ht').
Qed.

End Classical.
