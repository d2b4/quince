(** The smoothing property of the heat equation on the circle: for bounded coefficients
    the series solution has continuous partial derivatives of all orders in [x] and [t]
    on [t > 0]. For [a : nat → R] with [|a n| ≤ B], [heat_dsol a k] is the termwise
    series of [∂ₓᵏ u], [Σ_n a n exp (−ν_n² t) ∂ₓᵏ trig n x]; at [k = 0] it is
    [HeatSolution.heat_sol]. For [t > 0] its derivative in [x] is [heat_dsol a (k + 1)]
    and its derivative in [t] is [heat_dsol a (k + 2)], and it is jointly continuous and
    [2π]-periodic. So a mixed partial derivative with [j] derivatives in [t] and [i] in
    [x], taken in any order, exists and is [heat_dsol a (2j + i)]. For [t ≥ t₀ > 0] the
    terms of order [k] are at most [B exp (−ν² t₀) (1 + ν^{2k})/√π], summable by
    [HeatWeights.heat_weight_summable].

    Written here, following J. K. Hunter and B. Nachtergaele, Applied Analysis (2001),
    section 7.3, p. 163, the smoothing property: for every [t > 0], [u (·, t) ∈ C^∞],
    and [u] has continuous partial derivatives in [x] and in [t] of all orders. They
    prove it through the Sobolev spaces [H^k] and their Theorem 7.9; here the series
    are differentiated term by term instead, as in J. Lebl, Basic Analysis II (version
    6.3, 2026), Theorem 11.2.14, p. 149, and the paragraph after Proposition 11.8.5,
    p. 196.

    Contents:
    1. The terms and their bound
    2. The series
    3. Derivatives in [x] and in [t]
    4. Continuity and periodicity
    5. Smoothness of the solution

    Layer: PDE.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import Pow.
From Quince.Reals Require Import Sum.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences.
From Quince.Analysis Require Import Series.
From Quince.Analysis Require Import SeriesValue.
From Quince.Analysis Require Import Exp.
From Quince.Analysis Require Import ExpDerivative.
From Quince.Analysis Require Import Derivatives.
From Quince.Analysis Require Import MultiDeriv.
From Quince.Analysis Require Import ParamContinuity.
From Quince.Analysis Require Import JointSeries.
From Quince.Analysis Require Import UniformConvergence.
From Quince.Analysis Require Import UniformDerivative.
From Quince.Analysis Require Import Pi.
From Quince.Analysis Require Import Sqrt.
From Quince.Fourier Require Import TrigDerivative.
From Quince.Fourier Require Import TrigIterDeriv.
From Quince.Fourier Require Import Periodic.
From Quince.PDE Require Import HeatWeights.
From Quince.PDE Require Import HeatSolution.
From Quince.PDE Require Import HeatContinuity.

Local Open Scope hierarchy_scope.

(** * 1. The terms and their bound *)

(** The term [n] of [∂ₓᵏ u]: [a n exp (−ν² t) ∂ₓᵏ trig n x]. *)
Definition heat_dterm `{lem : ExcludedMiddle} `{ua : Univalence}
    (a : nat -> R) (k : nat) (t x : R) (n : nat) : R
  := a n * exp (- (pow (INR (trig_freq n)) 2 * t)) * trig_iter_deriv n k x.

(** At order [2] the term is that of [u_xx]. *)
Example heat_dterm_two `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> R) (t x : R)
  : heat_dterm a 2 t x = heat_term_xx a t x
  := idpath.

(** The bound of the terms of order [k] for [t ≥ t₀] and [|a n| ≤ B]. *)
Definition heat_ddom `{lem : ExcludedMiddle} `{ua : Univalence} (B t0 : R) (k n : nat) : R
  := B * exp (- (pow (INR (trig_freq n)) 2 * t0))
     * ((1 + pow (pow (INR (trig_freq n)) 2) k) * / sqrt pi).

Example heat_ddom_zero `{lem : ExcludedMiddle} `{ua : Univalence} (B t0 : R) (n : nat)
  : heat_ddom B t0 0 n = B * exp (- (pow (INR (trig_freq n)) 2 * t0)) * (2 * / sqrt pi).
Proof. unfold heat_ddom. change (pow (pow (INR (trig_freq n)) 2) 0) with 1. cring_paths. Qed.

(** Summable for [t₀ > 0]: the weights of [HeatWeights] at [j = 0] and [j = k]. *)
Lemma heat_ddom_summable `{lem : ExcludedMiddle} `{ua : Univalence}
    (B t0 : R) (h0 : 0 < t0) (k : nat)
  : {l : R & infinite_sum (heat_ddom B t0 k) l}.
Proof.
  destruct (heat_weight_summable t0 h0 0) as [l0 h0s].
  destruct (heat_weight_summable t0 h0 k) as [l1 h1s].
  exists (B * / sqrt pi * (l0 + l1)).
  refine (infinite_sum_ext _ _ _ _ (infinite_sum_scal _ _ _ (infinite_sum_plus _ _ _ _ h0s h1s))).
  intros n. unfold heat_ddom.
  change (pow (pow (INR (trig_freq n)) 2) 0) with 1. cring_paths.
Qed.

Lemma heat_dterm_bound `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> R)
    (B t0 t x : R) (k n : nat) (hB : forall n, Rabs (a n) ≤ B) (ht : t0 ≤ t)
  : Rabs (heat_dterm a k t x n) ≤ heat_ddom B t0 k n.
Proof.
  exact (heat_abs_le _ _ _ _ _ _ (hB n) (Rlt_le_incl _ _ (exp_pos _)) (heat_exp_le n t0 t ht)
           (trig_iter_deriv_bound n k x)).
Qed.

(** The derivative in [t] of a term of order [k] is the term of order [k + 2]. *)
Lemma derivable_pt_lim_heat_dterm `{lem : ExcludedMiddle} `{ua : Univalence}
    (a : nat -> R) (k : nat) (x s : R) (n : nat)
  : derivable_pt_lim (fun s => heat_dterm a k s x n) s (heat_dterm a k.+2 s x n).
Proof.
  set (c := pow (INR (trig_freq n)) 2).
  pose proof (derivable_pt_lim_opp _ s _ (derivable_pt_lim_scal c idmap s 1 (derivable_pt_lim_id s)))
    as d1.
  pose proof (derivable_pt_lim_mult (fun s => a n * exp (- (c * s)))
                (fun _ => trig_iter_deriv n k x) s _ _
                (derivable_pt_lim_scal (a n) _ s _ (derivable_pt_lim_exp_comp _ s _ d1))
                (derivable_pt_lim_const _ s)) as d.
  refine (transport (derivable_pt_lim _ s) _ d).
  unfold heat_dterm. change (trig_iter_deriv n k.+2 x) with (- c * trig_iter_deriv n k x).
  change (pow (INR (trig_freq n)) 2) with c. clearbody c. cring_paths.
Qed.

(** * 2. The series *)

(** The series of [∂ₓᵏ u (t, x)]. *)
Definition heat_dsol `{lem : ExcludedMiddle} `{ua : Univalence}
    (a : nat -> R) (k : nat) (t x : R) : R
  := series_value (heat_dterm a k t x).

(** Order [0] is the solution and order [1] the series of [u_x]. *)
Example heat_dsol_order_zero `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> R)
  : heat_dsol a 0 = heat_sol a
  := idpath.

Example heat_dsol_order_one `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> R)
  : heat_dsol a 1 = heat_sol_x a
  := idpath.

Section Smooth.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> R) (B : R)
    (hB : forall n, Rabs (a n) ≤ B).

  Lemma heat_dsol_sum (k : nat) (t x : R) (ht : 0 < t)
    : infinite_sum (heat_dterm a k t x) (heat_dsol a k t x).
  Proof.
    exact (series_value_dominated _ _ _ (heat_ddom_summable B t ht k).2
             (fun n => heat_dterm_bound a B t t x k n hB (Rle_refl t))).
  Qed.

  (** * 3. Derivatives in [x] and in [t] *)

  Theorem heat_dsol_deriv_x (k : nat) (t x : R) (ht : 0 < t)
    : derivable_pt_lim (heat_dsol a k t) x (heat_dsol a k.+1 t x).
  Proof.
    destruct (heat_ddom_summable B t ht k.+1) as [Ms hM].
    refine (derivable_pt_lim_cvu (fun N y => sum_f_R0 (fun n => heat_dterm a k t y n) N)
              (fun N y => sum_f_R0 (fun n => heat_dterm a k.+1 t y n) N) (heat_dsol a k t)
              (heat_dsol a k.+1 t) (x - 1) (x + 1) _ _ _ x _ _).
    - intros N y _ _.
      exact (derivable_pt_lim_sum (fun n y => heat_dterm a k t y n)
               (fun n y => heat_dterm a k.+1 t y n) y N
               (fun n => derivable_pt_lim_scal _ (trig_iter_deriv n k) y _
                           (derivable_pt_lim_trig_iter_deriv n k y))).
    - intros y _ _. exact (heat_dsol_sum k t y ht).
    - exact (weierstrass_m (fun n y => heat_dterm a k.+1 t y n) (heat_ddom B t k.+1) _ _ Ms hM
               (fun n y _ _ => heat_dterm_bound a B t t y k.+1 n hB (Rle_refl t)) _
               (fun y _ _ => heat_dsol_sum k.+1 t y ht)).
    - linarith.
    - linarith.
  Qed.

  Theorem heat_dsol_deriv_t (k : nat) (t x : R) (ht : 0 < t)
    : derivable_pt_lim (fun s => heat_dsol a k s x) t (heat_dsol a k.+2 t x).
  Proof.
    pose proof (Rhalf_pos _ ht) as h2.
    destruct (heat_ddom_summable B (t / 2) h2 k.+2) as [Ms hM].
    refine (derivable_pt_lim_cvu (fun N s => sum_f_R0 (fun n => heat_dterm a k s x n) N)
              (fun N s => sum_f_R0 (fun n => heat_dterm a k.+2 s x n) N)
              (fun s => heat_dsol a k s x) (fun s => heat_dsol a k.+2 s x)
              (t / 2) (t + 1) _ _ _ t _ _).
    - intros N s _ _.
      exact (derivable_pt_lim_sum (fun n s => heat_dterm a k s x n)
               (fun n s => heat_dterm a k.+2 s x n) s N
               (derivable_pt_lim_heat_dterm a k x s)).
    - intros s hs _. exact (heat_dsol_sum k s x (Rlt_le_trans _ _ _ h2 hs)).
    - exact (weierstrass_m (fun n s => heat_dterm a k.+2 s x n) (heat_ddom B (t / 2) k.+2)
               _ _ Ms hM (fun n s hs _ => heat_dterm_bound a B (t / 2) s x k.+2 n hB hs) _
               (fun s hs _ => heat_dsol_sum k.+2 s x (Rlt_le_trans _ _ _ h2 hs))).
    - linarith.
    - linarith.
  Qed.

  (** * 4. Continuity and periodicity *)

  Theorem heat_dsol_cont2 (k : nat) (t0 x0 : R) (h0 : 0 < t0)
    : cont2_at (heat_dsol a k) t0 x0.
  Proof.
    pose proof (Rhalf_pos _ h0) as h2.
    destruct (heat_ddom_summable B (t0 / 2) h2 k) as [Ms hM].
    exact (cont2_at_uniform_sum (fun n t x => heat_dterm a k t x n) (heat_dsol a k) _ Ms
             t0 x0 _ h2
             (fun n => cont2_heat_shape _ _ (trig_iter_deriv n k)
                         (continuity_pt_trig_iter_deriv n k) t0 x0) hM
             (fun n t x ht _ => heat_dterm_bound a B _ t x k n hB (heat_box_time t0 t ht))
             (fun t x ht _ => heat_dsol_sum k t x
                                (Rlt_le_trans _ _ _ h2 (heat_box_time t0 t ht)))).
  Qed.
End Smooth.

Theorem heat_dsol_periodic `{lem : ExcludedMiddle} `{ua : Univalence}
    (a : nat -> R) (k : nat) (t : R)
  : periodic (heat_dsol a k t).
Proof.
  intros x. unfold heat_dsol. apply ap. apply path_forall. intros n.
  unfold heat_dterm. exact (ap _ (periodic_trig_iter_deriv n k x)).
Qed.

(** * 5. Smoothness of the solution *)

(** H&N's smoothing property, p. 163: on [t > 0] every [heat_dsol a k] has the partial
    derivatives [heat_dsol a (k + 1)] in [x] and [heat_dsol a (k + 2)] in [t] and is
    jointly continuous, and order [0] is the solution. *)
Theorem heat_sol_smooth `{lem : ExcludedMiddle} `{ua : Univalence}
    (a : nat -> R) (B : R) (hB : forall n, Rabs (a n) ≤ B)
  : (heat_dsol a 0 = heat_sol a)
    * forall (k : nat) (t x : R), 0 < t ->
      derivable_pt_lim (heat_dsol a k t) x (heat_dsol a k.+1 t x)
      * derivable_pt_lim (fun s => heat_dsol a k s x) t (heat_dsol a k.+2 t x)
      * cont2_at (heat_dsol a k) t x.
Proof.
  refine (idpath, fun k t x ht => _).
  exact (heat_dsol_deriv_x a B hB k t x ht, heat_dsol_deriv_t a B hB k t x ht,
         heat_dsol_cont2 a B hB k t x ht).
Qed.
