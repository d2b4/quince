(** The classical solution of the heat equation on the circle for bounded coefficients.
    For [a : nat → R] with [|a n| ≤ B] and [t > 0], the series
    [u (t, x) = Σ_n a n · exp (−ν_n² t) · trig n x], with [ν_n = trig_freq n], converges,
    and so do the termwise series for [u_x], [u_xx] and [u_t]; each is the derivative it
    names, so [u_t = u_xx] because the terms agree, and [u (t, ·)] is [2π]-periodic
    because each term is. For [t ≥ t₀ > 0] every term of the four series is at most
    [B exp (−ν² t₀) (1 + ν²)/√π], summable by [HeatWeights.heat_weight_summable]; the
    M-test ([UniformConvergence.weierstrass_m]) and the derivative of a uniform limit
    ([UniformDerivative.derivable_pt_lim_cvu]) give the derivatives, in [x] on
    [[x − 1, x + 1]] and in [t] on [[t/2, t + 1]]. The functions are [series_value]s,
    so they are total; at [t ≤ 0] their values are not used.

    Original, for the heat equation on the circle of J. K. Hunter and B. Nachtergaele,
    Applied Analysis (2001), section 7.3: the problem (7.15), p. 161, and its solution
    (7.20), p. 162, written there with complex exponentials [e^{inx}] and [e^{−n²t}];
    here with the real system [trig n] of [Fourier/TrigFunctions]. The derivative of a
    uniformly convergent series is J. Lebl, Basic Analysis II (version 6.3, 2026),
    Theorem 11.2.14, p. 149.

    Contents:
    1. The terms and their bound
    2. The four series
    3. Partial derivatives
    4. The equation and periodicity

    Layer: PDE.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import AbsTriangle.
From Quince.Reals Require Import Pow.
From Quince.Reals Require Import Sum.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import PositivityFunctions.
From Quince.Analysis Require Import Sequences.
From Quince.Analysis Require Import Series.
From Quince.Analysis Require Import SeriesValue.
From Quince.Analysis Require Import Exp.
From Quince.Analysis Require Import ExpDerivative.
From Quince.Analysis Require Import Derivatives.
From Quince.Analysis Require Import MultiDeriv.
From Quince.Analysis Require Import UniformConvergence.
From Quince.Analysis Require Import UniformDerivative.
From Quince.Analysis Require Import Pi.
From Quince.Analysis Require Import Sqrt.
From Quince.Fourier Require Import TrigFunctions.
From Quince.Fourier Require Import TrigDerivative.
From Quince.Fourier Require Import Periodic.
From Quince.PDE Require Import HeatWeights.

Local Open Scope hierarchy_scope.

(** * 1. The terms and their bound *)

(** The term [n] of the solution, [a n exp (−ν² t) trig n x], and of its derivatives in
    [x], twice in [x], and in [t]. *)
Definition heat_term `{lem : ExcludedMiddle} `{ua : Univalence}
    (a : nat -> R) (t x : R) (n : nat) : R
  := a n * exp (- (pow (INR (trig_freq n)) 2 * t)) * trig n x.

(** The constant term: frequency [0], weight [1]. *)
Example heat_term_freq_zero `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> R) (t x : R)
  : heat_term a t x 0 = a 0%nat * trig 0 x.
Proof.
  unfold heat_term. assert (z : - (pow (INR (trig_freq 0)) 2 * t) = 0) by (cbn; cring_paths).
  rewrite z, exp_0. cring_paths.
Qed.

Definition heat_term_x `{lem : ExcludedMiddle} `{ua : Univalence}
    (a : nat -> R) (t x : R) (n : nat) : R
  := a n * exp (- (pow (INR (trig_freq n)) 2 * t)) * trig_deriv n x.

Example heat_term_x_freq_zero `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> R) (t x : R)
  : heat_term_x a t x 0 = 0.
Proof. unfold heat_term_x, trig_deriv, trig_code_deriv. cbn. cring_paths. Qed.

Definition heat_term_xx `{lem : ExcludedMiddle} `{ua : Univalence}
    (a : nat -> R) (t x : R) (n : nat) : R
  := a n * exp (- (pow (INR (trig_freq n)) 2 * t)) * (- pow (INR (trig_freq n)) 2 * trig n x).

Example heat_term_xx_freq_zero `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> R) (t x : R)
  : heat_term_xx a t x 0 = 0.
Proof.
  unfold heat_term_xx. assert (z : pow (INR (trig_freq 0)) 2 = 0) by (cbn; cring_paths).
  rewrite z. cring_paths.
Qed.

Definition heat_term_t `{lem : ExcludedMiddle} `{ua : Univalence}
    (a : nat -> R) (t x : R) (n : nat) : R
  := a n * (exp (- (pow (INR (trig_freq n)) 2 * t)) * - pow (INR (trig_freq n)) 2) * trig n x.

Example heat_term_t_freq_zero `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> R) (t x : R)
  : heat_term_t a t x 0 = 0.
Proof.
  unfold heat_term_t. assert (z : pow (INR (trig_freq 0)) 2 = 0) by (cbn; cring_paths).
  rewrite z. cring_paths.
Qed.

(** The terms of [u_t] and [u_xx] agree. *)
Lemma heat_term_t_xx `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> R) (t x : R) (n : nat)
  : heat_term_t a t x n = heat_term_xx a t x n.
Proof. unfold heat_term_t, heat_term_xx. cring_paths. Qed.

(** The common bound of the four terms for [t ≥ t₀] and [|a n| ≤ B]. *)
Definition heat_dom `{lem : ExcludedMiddle} `{ua : Univalence} (B t0 : R) (n : nat) : R
  := B * exp (- (pow (INR (trig_freq n)) 2 * t0))
     * ((1 + pow (INR (trig_freq n)) 2) * / sqrt pi).

Example heat_dom_freq_zero `{lem : ExcludedMiddle} `{ua : Univalence} (B t0 : R)
  : heat_dom B t0 0 = B * / sqrt pi.
Proof.
  unfold heat_dom. assert (z : pow (INR (trig_freq 0)) 2 = 0) by (cbn; cring_paths).
  assert (z' : - (0 * t0) = 0) by cring_paths.
  rewrite z, z', exp_0. cring_paths.
Qed.

(** Summable for [t₀ > 0]: the weights of [HeatWeights] at [j = 0] and [j = 1]. *)
Lemma heat_dom_summable `{lem : ExcludedMiddle} `{ua : Univalence} (B t0 : R) (h0 : 0 < t0)
  : {l : R & infinite_sum (heat_dom B t0) l}.
Proof.
  destruct (heat_weight_summable t0 h0 0) as [l0 h0s].
  destruct (heat_weight_summable t0 h0 1) as [l1 h1s].
  exists (B * / sqrt pi * (l0 + l1)).
  refine (infinite_sum_ext _ _ _ _ (infinite_sum_scal _ _ _ (infinite_sum_plus _ _ _ _ h0s h1s))).
  intros n. unfold heat_dom.
  change (pow (pow (INR (trig_freq n)) 2) 0) with 1. rewrite pow_1. cring_paths.
Qed.

Lemma heat_abs_le `{lem : ExcludedMiddle} `{ua : Univalence} (an w c B W C : R)
    (ha : Rabs an ≤ B) (hw0 : 0 ≤ w) (hw : w ≤ W) (hc : Rabs c ≤ C)
  : Rabs (an * w * c) ≤ B * W * C.
Proof.
  refine (Rabs_mult_le _ _ _ _ (Rabs_mult_le _ _ _ _ ha _) hc).
  rewrite (Rabs_pos_eq _ hw0). exact hw.
Qed.

Lemma heat_freq_le `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat)
  : INR (trig_freq n) ≤ 1 + pow (INR (trig_freq n)) 2.
Proof.
  set (v := INR (trig_freq n)).
  assert (h : 0 ≤ (v - 1) * (v - 1)) by exact (Rle_0_sqr _).
  assert (h2 : 0 ≤ v * v) by exact (Rle_0_sqr _).
  assert (e : (v - 1) * (v - 1) = v * v - 2 * v + 1) by cring_paths.
  assert (e2 : v * (v * 1) = v * v) by cring_paths.
  rewrite e in h. rewrite pow_two, e2. linarith.
Qed.

Lemma heat_exp_le `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) (t0 t : R) (ht : t0 ≤ t)
  : exp (- (pow (INR (trig_freq n)) 2 * t)) ≤ exp (- (pow (INR (trig_freq n)) 2 * t0)).
Proof.
  apply exp_le. assert (hs : 0 ≤ pow (INR (trig_freq n)) 2) by positivity.
  assert (0 ≤ pow (INR (trig_freq n)) 2 * (t - t0)) by positivity. linarith.
Qed.

Lemma heat_coef_le `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) (c : R)
    (hc : Rabs c ≤ / sqrt pi)
  : Rabs c ≤ (1 + pow (INR (trig_freq n)) 2) * / sqrt pi.
Proof.
  assert (hp : 0 ≤ / sqrt pi) by exact (Rlt_le_incl _ _ (inv_sqrt_pos _ pi_pos)).
  assert (0 ≤ pow (INR (trig_freq n)) 2 * / sqrt pi) by positivity.
  assert (e : (1 + pow (INR (trig_freq n)) 2) * / sqrt pi
              = / sqrt pi + pow (INR (trig_freq n)) 2 * / sqrt pi) by cring_paths.
  rewrite e. linarith.
Qed.

Section Bounds.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> R) (B t0 t x : R) (n : nat)
    (hB : forall n, Rabs (a n) ≤ B) (ht : t0 ≤ t).

  Lemma heat_term_bound : Rabs (heat_term a t x n) ≤ heat_dom B t0 n.
  Proof.
    exact (heat_abs_le _ _ _ _ _ _ (hB n) (Rlt_le_incl _ _ (exp_pos _)) (heat_exp_le n t0 t ht)
             (heat_coef_le n _ (trig_bound n x))).
  Qed.

  Lemma heat_term_x_bound : Rabs (heat_term_x a t x n) ≤ heat_dom B t0 n.
  Proof.
    refine (heat_abs_le _ _ _ _ _ _ (hB n) (Rlt_le_incl _ _ (exp_pos _)) (heat_exp_le n t0 t ht) _).
    refine (Rle_trans _ _ _ (trig_deriv_bound n x) _).
    apply Rmult_le_compat_r;
      [exact (Rlt_le_incl _ _ (inv_sqrt_pos _ pi_pos)) | exact (heat_freq_le n)].
  Qed.

  Lemma heat_term_xx_bound : Rabs (heat_term_xx a t x n) ≤ heat_dom B t0 n.
  Proof.
    refine (heat_abs_le _ _ _ _ _ _ (hB n) (Rlt_le_incl _ _ (exp_pos _)) (heat_exp_le n t0 t ht) _).
    assert (hp : 0 ≤ / sqrt pi) by exact (Rlt_le_incl _ _ (inv_sqrt_pos _ pi_pos)).
    assert (hs : 0 ≤ pow (INR (trig_freq n)) 2) by positivity.
    rewrite Rabs_mult, Rabs_Ropp, (Rabs_pos_eq _ hs).
    refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ hs (trig_bound n x)) _).
    apply Rmult_le_compat_r; [exact hp | linarith].
  Qed.

  Lemma heat_term_t_bound : Rabs (heat_term_t a t x n) ≤ heat_dom B t0 n.
  Proof. rewrite heat_term_t_xx. exact heat_term_xx_bound. Qed.
End Bounds.

(** * 2. The four series *)

(** The solution [u (t, x)], and the series of [u_x], [u_xx] and [u_t]. *)
Definition heat_sol `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> R) (t x : R) : R
  := series_value (heat_term a t x).

Definition heat_sol_x `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> R) (t x : R) : R
  := series_value (heat_term_x a t x).

Definition heat_sol_xx `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> R) (t x : R) : R
  := series_value (heat_term_xx a t x).

Definition heat_sol_t `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> R) (t x : R) : R
  := series_value (heat_term_t a t x).

(** Zero data give the zero solution, at every [t]. *)
Example heat_sol_zero `{lem : ExcludedMiddle} `{ua : Univalence} (t x : R)
  : heat_sol (fun _ => 0) t x = 0.
Proof. apply series_value_pointwise_zero. intros n. unfold heat_term. cring_paths. Qed.

Example heat_sol_x_zero `{lem : ExcludedMiddle} `{ua : Univalence} (t x : R)
  : heat_sol_x (fun _ => 0) t x = 0.
Proof. apply series_value_pointwise_zero. intros n. unfold heat_term_x. cring_paths. Qed.

Example heat_sol_xx_zero `{lem : ExcludedMiddle} `{ua : Univalence} (t x : R)
  : heat_sol_xx (fun _ => 0) t x = 0.
Proof. apply series_value_pointwise_zero. intros n. unfold heat_term_xx. cring_paths. Qed.

Example heat_sol_t_zero `{lem : ExcludedMiddle} `{ua : Univalence} (t x : R)
  : heat_sol_t (fun _ => 0) t x = 0.
Proof. apply series_value_pointwise_zero. intros n. unfold heat_term_t. cring_paths. Qed.

Section Solution.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> R) (B : R)
    (hB : forall n, Rabs (a n) ≤ B).

  Lemma heat_sol_sum (t x : R) (ht : 0 < t) : infinite_sum (heat_term a t x) (heat_sol a t x).
  Proof.
    exact (series_value_dominated _ _ _ (heat_dom_summable B t ht).2
             (fun n => heat_term_bound a B t t x n hB (Rle_refl t))).
  Qed.

  Lemma heat_sol_x_sum (t x : R) (ht : 0 < t)
    : infinite_sum (heat_term_x a t x) (heat_sol_x a t x).
  Proof.
    exact (series_value_dominated _ _ _ (heat_dom_summable B t ht).2
             (fun n => heat_term_x_bound a B t t x n hB (Rle_refl t))).
  Qed.

  Lemma heat_sol_xx_sum (t x : R) (ht : 0 < t)
    : infinite_sum (heat_term_xx a t x) (heat_sol_xx a t x).
  Proof.
    exact (series_value_dominated _ _ _ (heat_dom_summable B t ht).2
             (fun n => heat_term_xx_bound a B t t x n hB (Rle_refl t))).
  Qed.

  Lemma heat_sol_t_sum (t x : R) (ht : 0 < t)
    : infinite_sum (heat_term_t a t x) (heat_sol_t a t x).
  Proof.
    exact (series_value_dominated _ _ _ (heat_dom_summable B t ht).2
             (fun n => heat_term_t_bound a B t t x n hB (Rle_refl t))).
  Qed.

  (** * 3. Partial derivatives *)

  Theorem heat_sol_deriv_x (t x : R) (ht : 0 < t)
    : derivable_pt_lim (heat_sol a t) x (heat_sol_x a t x).
  Proof.
    destruct (heat_dom_summable B t ht) as [Ms hM].
    refine (derivable_pt_lim_cvu (fun N y => sum_f_R0 (fun k => heat_term a t y k) N)
              (fun N y => sum_f_R0 (fun k => heat_term_x a t y k) N) (heat_sol a t)
              (heat_sol_x a t) (x - 1) (x + 1) _ _ _ x _ _).
    - intros N y _ _.
      exact (derivable_pt_lim_sum (fun k y => heat_term a t y k) (fun k y => heat_term_x a t y k)
               y N (fun k => derivable_pt_lim_scal _ (trig k) y _ (derivable_pt_lim_trig k y))).
    - intros y _ _. exact (heat_sol_sum t y ht).
    - exact (weierstrass_m (fun k y => heat_term_x a t y k) (heat_dom B t) _ _ Ms hM
               (fun k y _ _ => heat_term_x_bound a B t t y k hB (Rle_refl t)) _
               (fun y _ _ => heat_sol_x_sum t y ht)).
    - linarith.
    - linarith.
  Qed.

  Theorem heat_sol_deriv_xx (t x : R) (ht : 0 < t)
    : derivable_pt_lim (heat_sol_x a t) x (heat_sol_xx a t x).
  Proof.
    destruct (heat_dom_summable B t ht) as [Ms hM].
    refine (derivable_pt_lim_cvu (fun N y => sum_f_R0 (fun k => heat_term_x a t y k) N)
              (fun N y => sum_f_R0 (fun k => heat_term_xx a t y k) N) (heat_sol_x a t)
              (heat_sol_xx a t) (x - 1) (x + 1) _ _ _ x _ _).
    - intros N y _ _.
      exact (derivable_pt_lim_sum (fun k y => heat_term_x a t y k)
               (fun k y => heat_term_xx a t y k) y N
               (fun k => derivable_pt_lim_scal _ (trig_deriv k) y _ (trig_second_deriv k y))).
    - intros y _ _. exact (heat_sol_x_sum t y ht).
    - exact (weierstrass_m (fun k y => heat_term_xx a t y k) (heat_dom B t) _ _ Ms hM
               (fun k y _ _ => heat_term_xx_bound a B t t y k hB (Rle_refl t)) _
               (fun y _ _ => heat_sol_xx_sum t y ht)).
    - linarith.
    - linarith.
  Qed.

  (** The derivative in [t] of one term. *)
  Lemma derivable_pt_lim_heat_term (x s : R) (k : nat)
    : derivable_pt_lim (fun s => heat_term a s x k) s (heat_term_t a s x k).
  Proof.
    set (c := pow (INR (trig_freq k)) 2).
    pose proof (derivable_pt_lim_opp _ s _ (derivable_pt_lim_scal c idmap s 1 (derivable_pt_lim_id s)))
      as d1.
    pose proof (derivable_pt_lim_mult (fun s => a k * exp (- (c * s))) (fun _ => trig k x) s _ _
                  (derivable_pt_lim_scal (a k) _ s _ (derivable_pt_lim_exp_comp _ s _ d1))
                  (derivable_pt_lim_const _ s)) as d.
    refine (transport (derivable_pt_lim _ s) _ d).
    unfold heat_term_t. change (pow (INR (trig_freq k)) 2) with c. clearbody c. cring_paths.
  Qed.

  Theorem heat_sol_deriv_t (t x : R) (ht : 0 < t)
    : derivable_pt_lim (fun s => heat_sol a s x) t (heat_sol_t a t x).
  Proof.
    pose proof (Rhalf_pos _ ht) as h2.
    destruct (heat_dom_summable B (t / 2) h2) as [Ms hM].
    refine (derivable_pt_lim_cvu (fun N s => sum_f_R0 (fun k => heat_term a s x k) N)
              (fun N s => sum_f_R0 (fun k => heat_term_t a s x k) N) (fun s => heat_sol a s x)
              (fun s => heat_sol_t a s x) (t / 2) (t + 1) _ _ _ t _ _).
    - intros N s _ _.
      exact (derivable_pt_lim_sum (fun k s => heat_term a s x k) (fun k s => heat_term_t a s x k)
               s N (derivable_pt_lim_heat_term x s)).
    - intros s hs _. exact (heat_sol_sum s x (Rlt_le_trans _ _ _ h2 hs)).
    - exact (weierstrass_m (fun k s => heat_term_t a s x k) (heat_dom B (t / 2)) _ _ Ms hM
               (fun k s hs _ => heat_term_t_bound a B (t / 2) s x k hB hs) _
               (fun s hs _ => heat_sol_t_sum s x (Rlt_le_trans _ _ _ h2 hs))).
    - linarith.
    - linarith.
  Qed.
End Solution.

(** * 4. The equation and periodicity *)

(** [u_t = u_xx]: the two termwise series are the same. *)
Theorem heat_sol_equation `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> R) (t x : R)
  : heat_sol_t a t x = heat_sol_xx a t x.
Proof. unfold heat_sol_t, heat_sol_xx. apply ap. apply path_forall. exact (heat_term_t_xx a t x). Qed.

Theorem heat_sol_periodic `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> R) (t : R)
  : periodic (heat_sol a t).
Proof.
  intros x. unfold heat_sol. apply ap. apply path_forall. intros n.
  unfold heat_term. exact (ap _ (periodic_trig n x)).
Qed.
