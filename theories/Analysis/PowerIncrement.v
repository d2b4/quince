(** Increments bounded by the integral of a power: if [|F'(s)| ≤ A |s - t₀|ᵐ] between [t₀] and
    [t], then [|F t - F t₀| ≤ A |t - t₀|ᵐ⁺¹ / (m + 1)], on either side of [t₀]
    ([abs_increment_le_pow]). The bound comes
    from comparing increments: [F' ≤ G'] on [[u, v]] gives [F v - F u ≤ G v - G u]
    ([increment_le_deriv]), and [|F'| ≤ G'] gives [|F v - F u| ≤ G v - G u]. Also: for every
    [c] some term [cᵐ / m!] of the exponential series is below [1], since the terms tend to
    [0] ([exp_term_small]); for [0 ≤ x ≤ y], [xᵐ / m! ≤ yᵐ / m!]. These are the two estimates behind Weissinger's iterates in Teschl's proof of
    (2.29).

    Written here, following G. Teschl, *Ordinary Differential Equations and Dynamical
    Systems*, the author's preliminary version of the AMS book (preface dated April 2012),
    section 2.3, the induction proving (2.29), pp. 40–41.

    Contents:
    1. Comparing increments
    2. The integral of a power
    3. Small terms of the exponential series
    4. Examples

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Inequalities Abs Dist Pow MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Series Derivatives ChainRule IncrementBound ExpSeries.

Local Open Scope hierarchy_scope.

(** * 1. Comparing increments *)

Lemma increment_le_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
    (F G f g : R -> R) (u v : R) (uv : u ≤ v)
  (hF : forall x, u ≤ x -> x ≤ v -> derivable_pt_lim F x (f x))
  (hG : forall x, u ≤ x -> x ≤ v -> derivable_pt_lim G x (g x))
  (hfg : forall y, u ≤ y -> y ≤ v -> f y ≤ g y)
  : F v - F u ≤ G v - G u.
Proof.
  pose proof (increment_le_const (fun s => F s - G s) (fun s => f s - g s) u v 0 uv
      (fun x h1 h2 => derivable_pt_lim_minus F G x _ _ (hF x h1 h2) (hG x h1 h2))
      (fun y h1 h2 => ltac:(pose proof (hfg y h1 h2); linarith))) as h.
  cbn beta in h. assert (e : 0 * (v - u) = 0) by cring_paths. rewrite e in h. linarith.
Qed.

Lemma abs_increment_le_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
    (F G f g : R -> R) (u v : R) (uv : u ≤ v)
  (hF : forall x, u ≤ x -> x ≤ v -> derivable_pt_lim F x (f x))
  (hG : forall x, u ≤ x -> x ≤ v -> derivable_pt_lim G x (g x))
  (hfg : forall y, u ≤ y -> y ≤ v -> Rabs (f y) ≤ g y)
  : Rabs (F v - F u) ≤ G v - G u.
Proof.
  pose proof (increment_le_deriv F G f g u v uv hF hG
                (fun y h1 h2 => Rle_trans _ _ _ (Rle_abs (f y)) (hfg y h1 h2))) as h1.
  pose proof (increment_le_deriv (fun s => - F s) G (fun s => - f s) g u v uv
                (fun x k1 k2 => derivable_pt_lim_opp F x _ (hF x k1 k2)) hG
                (fun y k1 k2 => Rle_trans _ _ _ (Rle_abs (- f y))
                                  (Rle_rewrite_l (Rabs_Ropp (f y))^ (hfg y k1 k2)))) as h2.
  cbn beta in h2. apply Rabs_le; linarith.
Qed.

(** * 2. The integral of a power *)

(** [s ↦ A (s - t₀)ᵐ⁺¹ / (m + 1)] has derivative [A (s - t₀)ᵐ]. *)
Lemma derivable_pt_lim_pow_shift_div `{lem : ExcludedMiddle} `{ua : Univalence}
    (A t0 : R) (m : nat) (s : R)
  : derivable_pt_lim (fun r => A * pow (r - t0) m.+1 / INR m.+1) s (A * pow (s - t0) m).
Proof.
  pose proof (INR_S_pos m) as q.
  pose proof (derivable_pt_lim_scal (A / INR m.+1) _ s _
                (derivable_pt_lim_comp (fun r => r - t0) (fun y => pow y m.+1) s _ _
                   (derivable_pt_lim_minus idmap (fun _ => t0) s _ _ (derivable_pt_lim_id s)
                      (derivable_pt_lim_const t0 s))
                   (derivable_pt_lim_pow (s - t0) m))) as h.
  cbn beta in h.
  refine (derivable_pt_lim_ext _ _ s _ (fun y => _) (transport (derivable_pt_lim _ s) _ h));
    cfield_paths; repeat split; positivity.
Qed.

(** [s ↦ - A (t₀ - s)ᵐ⁺¹ / (m + 1)] has derivative [A (t₀ - s)ᵐ]. *)
Lemma derivable_pt_lim_pow_shift_div_l `{lem : ExcludedMiddle} `{ua : Univalence}
    (A t0 : R) (m : nat) (s : R)
  : derivable_pt_lim (fun r => - (A * pow (t0 - r) m.+1 / INR m.+1)) s (A * pow (t0 - s) m).
Proof.
  pose proof (INR_S_pos m) as q.
  pose proof (derivable_pt_lim_scal (- (A / INR m.+1)) _ s _
                (derivable_pt_lim_comp (fun r => t0 - r) (fun y => pow y m.+1) s _ _
                   (derivable_pt_lim_minus (fun _ => t0) idmap s _ _ (derivable_pt_lim_const t0 s)
                      (derivable_pt_lim_id s))
                   (derivable_pt_lim_pow (t0 - s) m))) as h.
  cbn beta in h.
  refine (derivable_pt_lim_ext _ _ s _ (fun y => _) (transport (derivable_pt_lim _ s) _ h));
    cfield_paths; repeat split; positivity.
Qed.

Lemma pow_zero_succ `{ua : Univalence} (t0 : R) (m : nat) : pow (t0 - t0) m.+1 = 0.
Proof. rewrite pow_S. cring_paths. Qed.

Theorem abs_increment_le_pow `{lem : ExcludedMiddle} `{ua : Univalence}
    (F h : R -> R) (t0 t A : R) (m : nat)
  (hF : forall s, Rmin t0 t ≤ s -> s ≤ Rmax t0 t -> derivable_pt_lim F s (h s))
  (hh : forall s, Rmin t0 t ≤ s -> s ≤ Rmax t0 t -> Rabs (h s) ≤ A * pow (Rabs (s - t0)) m)
  : Rabs (F t - F t0) ≤ A * pow (Rabs (t - t0)) m.+1 / INR m.+1.
Proof.
  pose proof (Rmin_l t0 t) as m1. pose proof (Rmin_r t0 t) as m2.
  pose proof (Rmax_l t0 t) as M1. pose proof (Rmax_r t0 t) as M2.
  pose proof (INR_S_pos m). pose proof (pow_zero_succ t0 m) as z.
  destruct (Rle_lt_dec t0 t) as [tt | tt].
  - refine (Rle_trans _ _ _ (abs_increment_le_deriv F _ h _ t0 t tt
              (fun s k1 k2 => hF s (Rle_trans _ _ _ m1 k1) (Rle_trans _ _ _ k2 M2))
              (fun s _ _ => derivable_pt_lim_pow_shift_div A t0 m s)
              (fun s k1 k2 => _)) _).
    + refine (Rle_rewrite_r _ (hh s (Rle_trans _ _ _ m1 k1) (Rle_trans _ _ _ k2 M2))).
      rewrite (Rabs_pos_eq (s - t0)) by linarith. reflexivity.
    + rewrite (Rabs_pos_eq (t - t0)) by linarith. refine (Rle_rewrite_l _ (Rle_refl _)).
      rewrite z. cfield_paths. repeat split; positivity.
  - assert (e : F t - F t0 = - (F t0 - F t)) by cring_paths. rewrite e, Rabs_Ropp.
    refine (Rle_trans _ _ _ (abs_increment_le_deriv F _ h _ t t0 (Rlt_le_incl _ _ tt)
              (fun s k1 k2 => hF s (Rle_trans _ _ _ m2 k1) (Rle_trans _ _ _ k2 M1))
              (fun s _ _ => derivable_pt_lim_pow_shift_div_l A t0 m s)
              (fun s k1 k2 => _)) _).
    + refine (Rle_rewrite_r _ (hh s (Rle_trans _ _ _ m2 k1) (Rle_trans _ _ _ k2 M1))).
      rewrite Rabs_minus_sym, (Rabs_pos_eq (t0 - s)) by linarith. reflexivity.
    + rewrite Rabs_minus_sym, (Rabs_pos_eq (t0 - t)) by linarith.
      refine (Rle_rewrite_l _ (Rle_refl _)). rewrite z. cfield_paths. repeat split; positivity.
Qed.

(** * 3. Small terms of the exponential series *)

Lemma exp_term_small `{lem : ExcludedMiddle} `{ua : Univalence} (c : R)
  : merely {m : nat & exp_term c m < 1}.
Proof.
  pose proof (infinite_sum_cv_0 _ _ (exps_sum c) 1 Rlt_0_1) as h.
  strip_truncations. destruct h as [N h]. refine (tr (N; _)).
  pose proof (h N (leq_refl N)) as k. unfold Rdist in k.
  refine (Rle_lt_trans _ _ _ (Rle_trans _ _ _ _ (Rle_abs _)) k).
  refine (Rle_rewrite_r _ (Rle_refl _)). cring_paths.
Qed.

Lemma exp_term_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) (m : nat)
    (x0 : 0 ≤ x)
  : 0 ≤ exp_term x m.
Proof. exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ (exp_coef_pos m)) (pow_le _ m x0)). Qed.

Lemma exp_term_le_compat `{lem : ExcludedMiddle} `{ua : Univalence} (x y : R) (m : nat)
    (x0 : 0 ≤ x) (xy : x ≤ y)
  : exp_term x m ≤ exp_term y m.
Proof. exact (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (exp_coef_pos m)) (pow_incr _ _ m x0 xy)). Qed.

(** * 4. Examples *)

Example exp_term_zero `{lem : ExcludedMiddle} `{ua : Univalence} (c : R)
  : exp_term c 0 = exp_coef 0 * 1
  := idpath.
