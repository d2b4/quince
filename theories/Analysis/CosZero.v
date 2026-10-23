(** The first positive zero of [cos]. Comparing derivatives from [0]
    gives, for [x ≥ 0], [sin x ≤ x], [1 - x² / 2 ≤ cos x],
    [x - x³ / 6 ≤ sin x] and [cos x ≤ 1 - x² / 2 + x⁴ / 24], each bound
    from the one before. So [cos 2 ≤ - 1 / 3 < 0] and [sin x > 0] on
    [(0, 2]]; [cos] is strictly decreasing on [[0, 2]], and the
    intermediate value theorem gives its one zero there, before which
    [cos] is positive. [Analysis/Tan] shows the zero is [π / 2].

    Original; textbook statements and the textbook proof. Under
    [ExcludedMiddle], as the derivatives of [TrigDerivative] and the
    mean value theorem are.

    Contents:
    1. Polynomial bounds
    2. The first zero

    Layer: Analysis.
    Dependencies: Reals Axioms, Derived, Ring, Order, Inequalities; Analysis
    Continuity, Derivatives, ExtremeValue, MeanValue, TaylorPoly,
    IntermediateValue, MonotoneInverse, TrigSeries, TrigDerivative,
    TrigIdentities; Numbers Linarith; Hierarchy Operations, Notations,
    OrderedSquares; HoTT Basics, Types, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations OrderedSquares.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity Derivatives ExtremeValue MeanValue TaylorPoly
  IntermediateValue MonotoneInverse TrigSeries TrigDerivative TrigIdentities.
Local Open Scope hierarchy_scope.

Section CosZero.

  Context `{ExcludedMiddle}.

  (** * 1. Polynomial bounds *)

  Lemma cos_le_1 (x : R) : cos x ≤ 1.
  Proof.
    pose proof (sin2_cos2 x) as e. pose proof (square_nonneg (sin x)).
    refine (le_of_square_le _ _ (Rlt_le_incl _ _ Rlt_0_1) _).
    assert (e1 : (1 : R) * 1 = 1) by ring_paths.
    assert (e2 : cos x * cos x = 1 - sin x * sin x) by (rewrite <- e; ring_paths).
    rewrite e1, e2. linarith.
  Qed.

  Lemma derivable_pt_lim_sqr (x : R) : derivable_pt_lim (fun t => t * t) x (2 * x).
  Proof.
    refine (derivable_pt_lim_value _ _ _ _ _
              (derivable_pt_lim_mult _ _ x _ _ (derivable_pt_lim_id x) (derivable_pt_lim_id x))).
    ring_paths.
  Qed.

  Lemma derivable_pt_lim_cos_lower (x : R) : derivable_pt_lim (fun t => 1 - t * t / 2) x (- x).
  Proof.
    refine (derivable_pt_lim_value _ _ _ _ _
              (derivable_pt_lim_minus (fun _ => 1) (fun t => t * t / 2) x _ _
                 (derivable_pt_lim_const 1 x)
                 (derivable_pt_lim_mult (fun t => t * t) (fun _ => / 2) x _ _
                    (derivable_pt_lim_sqr x) (derivable_pt_lim_const (/ 2) x)))).
    field_paths. exact (Rlt_Req_neq' _ Rlt_0_2).
  Qed.

  Lemma derivable_pt_lim_sin_lower (x : R)
    : derivable_pt_lim (fun t => t - t * t * t / (2 * 3)) x (1 - x * x / 2).
  Proof.
    refine (derivable_pt_lim_value _ _ _ _ _
              (derivable_pt_lim_minus (fun t => t) (fun t => t * t * t / (2 * 3)) x _ _
                 (derivable_pt_lim_id x)
                 (derivable_pt_lim_mult (fun t => t * t * t) (fun _ => / (2 * 3)) x _ _
                    (derivable_pt_lim_mult (fun t => t * t) (fun t => t) x _ _
                       (derivable_pt_lim_sqr x) (derivable_pt_lim_id x))
                    (derivable_pt_lim_const _ x)))).
    assert (p6 : 0 < (2 : R) * 3) by linarith.
    field_paths. exact (Logic.conj (Rlt_Req_neq' _ Rlt_0_2) (Rlt_Req_neq' _ p6)).
  Qed.

  Lemma derivable_pt_lim_cos_upper (x : R)
    : derivable_pt_lim (fun t => 1 - t * t / 2 + t * t * t * t / (2 * 3 * 4)) x
        (- x + x * x * x / (2 * 3)).
  Proof.
    refine (derivable_pt_lim_value _ _ _ _ _
              (derivable_pt_lim_plus (fun t => 1 - t * t / 2) (fun t => t * t * t * t / (2 * 3 * 4))
                 x _ _ (derivable_pt_lim_cos_lower x)
                 (derivable_pt_lim_mult (fun t => t * t * t * t) (fun _ => / (2 * 3 * 4)) x _ _
                    (derivable_pt_lim_mult (fun t => t * t * t) (fun t => t) x _ _
                       (derivable_pt_lim_mult (fun t => t * t) (fun t => t) x _ _
                          (derivable_pt_lim_sqr x) (derivable_pt_lim_id x))
                       (derivable_pt_lim_id x))
                    (derivable_pt_lim_const _ x)))).
    assert (p6 : 0 < (2 : R) * 3) by linarith.
    assert (p24 : 0 < (2 : R) * (2 * (2 * 3))) by linarith.
    field_paths. exact (Logic.conj (Rlt_Req_neq' _ p6) (Rlt_Req_neq' _ p24)).
  Qed.

  Lemma sin_le_id (x : R) : 0 ≤ x -> sin x ≤ x.
  Proof.
    intro hx.
    refine (deriv_compare sin cos (fun t => t) (fun _ => 1) derivable_pt_lim_sin
              derivable_pt_lim_id _ (fun t _ => cos_le_1 t) x hx).
    rewrite sin_0. exact (Rle_refl 0).
  Qed.

  Lemma cos_ge_quadratic (x : R) : 0 ≤ x -> 1 - x * x / 2 ≤ cos x.
  Proof.
    intro hx.
    refine (deriv_compare _ _ cos (fun t => - sin t) derivable_pt_lim_cos_lower
              derivable_pt_lim_cos _ (fun t p => _) x hx).
    - rewrite cos_0. linarith.
    - pose proof (sin_le_id t (Rlt_le_incl _ _ p)). linarith.
  Qed.

  Lemma sin_ge_cubic (x : R) : 0 ≤ x -> x - x * x * x / (2 * 3) ≤ sin x.
  Proof.
    intro hx.
    refine (deriv_compare _ _ sin cos derivable_pt_lim_sin_lower derivable_pt_lim_sin _
              (fun t p => cos_ge_quadratic t (Rlt_le_incl _ _ p)) x hx).
    rewrite sin_0. linarith.
  Qed.

  Lemma cos_le_quartic (x : R) : 0 ≤ x -> cos x ≤ 1 - x * x / 2 + x * x * x * x / (2 * 3 * 4).
  Proof.
    intro hx.
    refine (deriv_compare cos (fun t => - sin t) _ _ derivable_pt_lim_cos
              derivable_pt_lim_cos_upper _ (fun t p => _) x hx).
    - rewrite cos_0. linarith.
    - pose proof (sin_ge_cubic t (Rlt_le_incl _ _ p)). linarith.
  Qed.

  (** * 2. The first zero *)

  Lemma cos_2_neg : cos 2 < 0.
  Proof. pose proof (cos_le_quartic 2 (Rlt_le_incl _ _ Rlt_0_2)). linarith. Qed.

  Lemma sin_pos_02 (x : R) : 0 < x -> x ≤ 2 -> 0 < sin x.
  Proof.
    intros p q. pose proof (sin_ge_cubic x (Rlt_le_incl _ _ p)).
    pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ p) q).
    assert (k : x * x ≤ 4)
      by (pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ Rlt_0_2) q); linarith).
    pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ p) k). linarith.
  Qed.

  Lemma cos_decreasing_02 (x y : R) : 0 ≤ x -> x < y -> y ≤ 2 -> cos y < cos x.
  Proof.
    intros p q r.
    assert (hd : forall t, derivable_pt_lim (fun u => - cos u) t (sin t)).
    { intro t. refine (derivable_pt_lim_value _ _ _ _ _
                         (derivable_pt_lim_opp _ t _ (derivable_pt_lim_cos t))).
      ring_paths. }
    pose proof (strict_incr_of_deriv _ _ 0 2
                  (fun t _ _ => continuity_pt_opp _ t (continuity_pt_cos t)) (fun t _ _ => hd t)
                  (fun t a b => sin_pos_02 t a (Rlt_le_incl _ _ b)) x y p q r) as k.
    cbn beta in k. linarith.
  Qed.

  (** [cos] has a zero in [(0, 2)], positive before it. *)
  Theorem cos_first_zero
    : {z : R & ((0 < z) * (z < 2) * (cos z = 0) * (forall x, 0 ≤ x -> x < z -> 0 < cos x))%type}.
  Proof.
    pose proof cos_2_neg as c2.
    assert (fa : - cos 0 ≤ 0) by (rewrite cos_0; pose proof Rlt_0_1; linarith).
    assert (fb : 0 ≤ - cos 2) by linarith.
    destruct (ivt_zero (fun x => - cos x) 0 2 (Rlt_le_incl _ _ Rlt_0_2)
                (fun x _ _ => continuity_pt_opp _ x (continuity_pt_cos x)) fa fb)
      as [z [[p q] e]].
    cbn beta in e.
    assert (e' : cos z = 0) by (rewrite <- (Ropp_involutive (cos z)), e; ring_paths).
    exists z. refine (_, _, e', fun x a b => _).
    - destruct (Rle_lt_dec z 0) as [k | k]; [| exact k].
      assert (z0 : z = 0) by (apply Rle_antisym; assumption).
      rewrite z0, cos_0 in e'. pose proof Rlt_0_1 as k1. rewrite e' in k1.
      exact (Empty_rec (Rlt_irrefl _ k1)).
    - destruct (Rle_lt_dec 2 z) as [k | k]; [| exact k].
      assert (z2 : z = 2) by (apply Rle_antisym; assumption).
      rewrite <- z2, e' in c2. exact (Empty_rec (Rlt_irrefl _ c2)).
    - pose proof (cos_decreasing_02 x z a b q) as k. rewrite e' in k. exact k.
  Defined. (* data: the zero, which [Analysis/Tan] shows is [π / 2] *)

End CosZero.
