(** Joint continuity of the heat equation's classical solution. For [|a n| ≤ B] the
    solution [u = heat_sol a] of [PDE/HeatSolution], and the series [u_x], [u_xx] and
    [u_t], are jointly continuous in [(t, x)] at every point with [t > 0]. Each term
    [a n exp (−ν² t) φ (x)] is jointly continuous, and on the box of radius [t₀/2]
    around [(t₀, x₀)] it is at most [heat_dom B (t₀/2) n], which is summable; so
    [JointSeries.cont2_at_uniform_sum] applies. The energy argument for uniqueness
    differentiates [∫ u²] under the integral sign, which asks for [u] and [u_t] jointly
    continuous ([ParamDerivative.param_derivative]).

    Original, for the smoothing of the heat equation on the circle in J. K. Hunter and
    B. Nachtergaele, Applied Analysis (2001), section 7.3, p. 163, which states that the
    solution has continuous partial derivatives of all orders for [t > 0].

    Contents:
    1. The terms
    2. The solution and its derivatives

    Layer: PDE.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences.
From Quince.Analysis Require Import Exp.
From Quince.Analysis Require Import ExpDerivative.
From Quince.Analysis Require Import Derivatives.
From Quince.Analysis Require Import Continuity.
From Quince.Analysis Require Import ParamContinuity.
From Quince.Analysis Require Import JointContinuity.
From Quince.Analysis Require Import JointSeries.
From Quince.Fourier Require Import TrigFunctions.
From Quince.Fourier Require Import TrigDerivative.
From Quince.PDE Require Import HeatSolution.

Local Open Scope hierarchy_scope.

(** * 1. The terms *)

(** [(t, x) ↦ b exp (−c t) φ (x)] is jointly continuous when [φ] is continuous. *)
Lemma cont2_heat_shape `{lem : ExcludedMiddle} `{ua : Univalence} (b c : R) (phi : R -> R)
    (hphi : forall y, continuity_pt phi y) (t0 x0 : R)
  : cont2_at (fun t x => b * exp (- (c * t)) * phi x) t0 x0.
Proof.
  refine (cont2_mult (fun t _ => b * exp (- (c * t))) (fun _ x => phi x) t0 x0 _ _).
  - refine (cont2_scal b (fun t _ => exp (- (c * t))) t0 x0 _).
    refine (cont2_comp exp (fun t _ => - (c * t)) t0 x0 _
              (derivable_continuous_pt _ _ _ (derivable_pt_lim_exp _))).
    exact (cont2_opp _ t0 x0 (cont2_scal c _ t0 x0 (cont2_fst t0 x0))).
  - exact (cont2_comp phi (fun _ x => x) t0 x0 (cont2_snd t0 x0) (hphi x0)).
Qed.

Lemma continuity_pt_trig_deriv `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) (y : R)
  : continuity_pt (trig_deriv n) y.
Proof. exact (derivable_continuous_pt _ _ _ (trig_second_deriv n y)). Qed.

(** On the box of radius [t₀/2] around [(t₀, x₀)], [t ≥ t₀/2]. *)
Lemma heat_box_time `{lem : ExcludedMiddle} `{ua : Univalence} (t0 t : R)
    (h : Rdist t t0 < t0 / 2) : t0 / 2 ≤ t.
Proof.
  pose proof (fst (Rdist_lt_bounds t t0 _ h)). linarith.
Qed.

(** * 2. The solution and its derivatives *)

Section Continuity.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> R) (B : R)
    (hB : forall n, Rabs (a n) ≤ B) (t0 x0 : R) (h0 : 0 < t0).

  Let h2 : 0 < t0 / 2 := Rhalf_pos _ h0.

  Let pos (t : R) (h : Rdist t t0 < t0 / 2) : 0 < t
    := Rlt_le_trans _ _ _ h2 (heat_box_time t0 t h).

  Theorem heat_sol_cont2 : cont2_at (heat_sol a) t0 x0.
  Proof.
    destruct (heat_dom_summable B (t0 / 2) h2) as [Ms hM].
    exact (cont2_at_uniform_sum (fun n t x => heat_term a t x n) (heat_sol a) _ Ms t0 x0 _ h2
             (fun n => cont2_heat_shape _ _ (trig n) (continuity_pt_trig n) t0 x0) hM
             (fun n t x ht _ => heat_term_bound a B _ t x n hB (heat_box_time t0 t ht))
             (fun t x ht _ => heat_sol_sum a B hB t x (pos t ht))).
  Qed.

  Theorem heat_sol_x_cont2 : cont2_at (heat_sol_x a) t0 x0.
  Proof.
    destruct (heat_dom_summable B (t0 / 2) h2) as [Ms hM].
    exact (cont2_at_uniform_sum (fun n t x => heat_term_x a t x n) (heat_sol_x a) _ Ms t0 x0 _
             h2 (fun n => cont2_heat_shape _ _ (trig_deriv n) (continuity_pt_trig_deriv n) t0 x0)
             hM (fun n t x ht _ => heat_term_x_bound a B _ t x n hB (heat_box_time t0 t ht))
             (fun t x ht _ => heat_sol_x_sum a B hB t x (pos t ht))).
  Qed.

  Theorem heat_sol_xx_cont2 : cont2_at (heat_sol_xx a) t0 x0.
  Proof.
    destruct (heat_dom_summable B (t0 / 2) h2) as [Ms hM].
    refine (cont2_at_uniform_sum (fun n t x => heat_term_xx a t x n) (heat_sol_xx a) _ Ms t0 x0
              _ h2 (fun n => cont2_heat_shape _ _ _ _ t0 x0) hM
              (fun n t x ht _ => heat_term_xx_bound a B _ t x n hB (heat_box_time t0 t ht))
              (fun t x ht _ => heat_sol_xx_sum a B hB t x (pos t ht))).
    intros y. exact (continuity_pt_scal _ _ _ (continuity_pt_trig n y)).
  Qed.

  Theorem heat_sol_t_cont2 : cont2_at (heat_sol_t a) t0 x0.
  Proof.
    assert (e : heat_sol_t a = heat_sol_xx a).
    { apply path_forall; intros t. apply path_forall; intros x. exact (heat_sol_equation a t x). }
    rewrite e. exact heat_sol_xx_cont2.
  Qed.
End Continuity.
