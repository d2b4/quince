(** Cauchy's integral formula on a circle: if [f] is holomorphic on a disc of
    centre [c] and radius greater than [r], then for every [w] with
    [|w - c| < r] the integral of [f z / (z - w)] around the circle of centre
    [c] and radius [r] is [2πi f w] ([cauchy_integral_formula]).

    Original. M. Beck, G. Marchesi, D. Pixton and L. Sabalka, A First Course in
    Complex Analysis, edition 1.6 (August 2025), Theorem 4.4.1 (p. 71), read in
    the authors' PDF on the rendered page, states the case [w = c]
    ([cauchy_integral_formula_center] here), for [f] holomorphic in an open set
    containing the closed disc. T. Tao, Math 246A, Notes 3 (2016-10-02), Theorem
    17, read in the page's text, states it for a curve homotopic to a circle
    about the point. The proof applies Cauchy's theorem on the disc, with [w] as
    the exceptional point, to the slope of [f] at [w], and the winding number
    to the rest.

    Contents:
    1. The slope is differentiable off the point
    2. The formula

    Layer: Complex/ (above Analysis/).
    Dependencies: Complex/CDiscPrimitive, CGoursatVertex, CWinding.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics ExcludedMiddle.
From Quince.Hierarchy Require Import List Notations.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import CRingTactic.
From Quince.Analysis Require Import Sequences Pi Complex ComplexModulus.
From Quince.Complex Require Import CLimit CDerivative CDerivativeRational CIntegral CPath
  CPathIntegral CCircle CDiscPrimitive CWinding.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. The slope is differentiable off the point *)

(** The derivative of the quotient, which is the slope's derivative off [w]. *)
Definition C_slope' (f f' : C -> C) (w z : C) : C
  := (f' z * (z - w) - (f z - f w)) * / ((z - w) * (z - w)).

Example C_slope'_id (w z : C) : C_slope' (fun u => u) (fun _ => 1) w z = 0.
Proof.
  unfold C_slope'.
  assert (e : 1 * (z - w) - (z - w) = 0) by cring_paths.
  rewrite e. cring_paths.
Qed.

Lemma C_slope_derivable (f : C -> C) (w m z l : C) (n : z <> w)
  (hf : C_derivable_pt_lim f z l)
  : C_derivable_pt_lim (C_slope f w m) z
      ((l * (z - w) - (f z - f w)) * / ((z - w) * (z - w))).
Proof.
  assert (nw : z - w <> 0).
  { intro e. apply n. transitivity (z - w + w); [cring_paths | rewrite e; cring_paths]. }
  pose proof (C_derivable_pt_lim_div (fun u => f u - f w) (fun u => u - w) z _ _ nw
                (C_derivable_pt_lim_minus _ _ _ _ _ hf (C_derivable_pt_lim_const (f w) z))
                (C_derivable_pt_lim_minus _ _ _ _ _ (C_derivable_pt_lim_id z)
                   (C_derivable_pt_lim_const w z))) as Q.
  assert (pd : 0 < Cmod (z - w)) by exact (Cmod_pos _ nw).
  assert (N : Cnear 0 (fun h => ((f (z + h) - f w) * / (z + h - w)
                                 - (f z - f w) * / (z - w)) / h
                                = (C_slope f w m (z + h) - C_slope f w m z) / h)).
  { refine (Cnear_mono _ _ _ (fun h Hh => _) (Cnear_ball 0 _ pd)).
    assert (nh : z + h <> w).
    { intro p. assert (e : h - 0 = - (z - w)) by (rewrite <- p; cring_paths).
      change (Cmod (h - 0) < Cmod (z - w)) in Hh.
      rewrite e, Cmod_neg in Hh. exact (Rlt_irrefl _ Hh). }
    rewrite (C_slope_off _ _ _ _ nh), (C_slope_off _ _ _ _ n). reflexivity. }
  refine (C_limit_near_ext _ _ 0 _ N _).
  refine (C_limit_value _ _ _ _ _ Q). cring_paths.
Qed.

(** * 2. The formula *)

Section Formula.
  Context `{ExcludedMiddle}.

  Theorem cauchy_integral_formula (f f' : C -> C) (c : C) (R0 r : R) (hrR : r < R0)
    (hf : holomorphic_on (Cdisc c R0) f f') (w : C) (hw : Cmod (w - c) < r)
    : has_path_integral (fun z => f z / (z - w)) (Ccircle c r) (Ccircle' r) 0 (2 * pi)
        (C_of_R (2 * pi) * Ci * f w).
  Proof.
    pose proof (Cmod_nonneg (w - c)) as N.
    assert (hr : 0 ≤ r) by linarith.
    assert (dw : Cdisc c R0 w) by (unfold Cdisc; linarith).
    assert (din : forall t, 0 ≤ t -> t ≤ 2 * pi -> Cdisc c R0 (Ccircle c r t)).
    { intros t _ _. unfold Cdisc. rewrite (Ccircle_dist c r t hr). exact hrR. }
    pose proof (cauchy_disc (C_slope f w (f' w)) (C_slope' f f' w) c w R0
                  (fun z dz n => C_slope_derivable f w _ z _ n (hf z dz))
                  (C_slope_continuous _ _ _ (hf w dw))
                  (Ccircle c r) (Ccircle' r) 0 (2 * pi) nil
                  (Ccircle_piecewise c r) (Ccircle_closed c r) din) as Z.
    pose proof (path_integral_linear _ _ (f w) _ _ _ _ _ _ Z (winding_circle c w r hw)) as L.
    assert (e : 0 + f w * (C_of_R (2 * pi) * Ci) = C_of_R (2 * pi) * Ci * f w) by cring_paths.
    rewrite e in L.
    refine (C_has_integral_ext _ _ 0 (2 * pi) _ (fun t => _) L).
    assert (n : Ccircle c r t <> w).
    { intro p. apply (Ccircle_sub_neq c w r t hw). rewrite p. cring_paths. }
    rewrite (C_slope_off _ _ _ _ n). cring_paths.
  Qed.

  (** Beck's Theorem 4.4.1, at the centre. *)
  Corollary cauchy_integral_formula_center (f f' : C -> C) (c : C) (R0 r : R) (hr : 0 < r)
    (hrR : r < R0) (hf : holomorphic_on (Cdisc c R0) f f')
    : has_path_integral (fun z => f z / (z - c)) (Ccircle c r) (Ccircle' r) 0 (2 * pi)
        (C_of_R (2 * pi) * Ci * f c).
  Proof.
    refine (cauchy_integral_formula f f' c R0 r hrR hf c _).
    rewrite Cmod_sub_self. exact hr.
  Qed.
End Formula.
