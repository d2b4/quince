(** The derivative of the logarithm: [ln] has derivative [/ x] at every
    positive [x], hence is continuous there, and [ln] after a positive
    function with a derivative has the derivative the chain rule gives.
    The proof squeezes [ln (1 + t)] between [t / (1 + t)] and [t]: the
    upper bound is [ln_le_sub1] at [1 + t], the lower bound the same
    at [/ (1 + t)], so [(1 + t) (t - ln (1 + t)) ≤ t * t], and at
    [t = k / x] the error of the linear approximation at [x] is
    quadratic in [k]. No new axiom.

    Original. [derivable_pt_lim_ln] is named after Rocq Stdlib's
    Rpower.v (rocq-stdlib 9.1.0), which derives it from the derivative
    of the inverse of [exp]; [continuity_ln] states Stdlib's
    [ln_continue] in Quince's [continuity_pt]; nothing is copied.

    Contents:
    1. Bounds near one
    2. The derivative and continuity of [ln]

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
From Quince.Analysis Require Import Exp Ln Continuity Derivatives ChainRule ExpDerivative.
Local Open Scope hierarchy_scope.

(** * 1. Bounds near one *)

Lemma ln_ineq_lower `{lem : ExcludedMiddle} `{ua : Univalence} (y : R) : 0 < y -> 1 - / y ≤ ln y.
Proof.
  intro Hy.
  pose proof (Ropp_le_contravar _ _ (ln_le_sub1 (/ y) (Rinv_pos y Hy))) as H.
  rewrite (ln_Rinv y Hy), Ropp_involutive in H.
  refine (Rle_rewrite_l _ H). cring_paths.
Qed.

Lemma ln_sub_lin_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
  (t : R) : 0 < 1 + t -> 0 ≤ t - ln (1 + t).
Proof.
  intro Ht.
  refine (Rle_rewrite_l (x := ln (1 + t) + - ln (1 + t)) _ _); [cring_paths |].
  refine (Rle_rewrite_r (y := (1 + t - 1) + - ln (1 + t)) _ _); [cring_paths |].
  exact (Rplus_le_compat_r _ _ _ (ln_le_sub1 (1 + t) Ht)).
Qed.

Lemma ln_ineq_quadratic `{lem : ExcludedMiddle} `{ua : Univalence}
  (t : R) : 0 < 1 + t -> (1 + t) * (t - ln (1 + t)) ≤ t * t.
Proof.
  intro Ht.
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ Ht) (ln_ineq_lower (1 + t) Ht)) as H.
  assert (p : (1 + t) * (1 - / (1 + t)) = t) by cfield_lra.
  rewrite p in H.
  refine (Rle_rewrite_l (x := (t + t * t) + - ((1 + t) * ln (1 + t))) _ _); [cring_paths |].
  refine (Rle_rewrite_r (y := (t + t * t) + - t) _ _); [cring_paths |].
  exact (Rplus_le_compat_l _ _ _ (Ropp_le_contravar _ _ H)).
Qed.

Lemma ln_sub_lin_bound `{lem : ExcludedMiddle} `{ua : Univalence}
  (t : R) : Rabs t < / 2 -> 0 < 1 + t
  -> t - ln (1 + t) ≤ 2 * (t * t).
Proof.
  intros H Ht.
  assert (Hc : / 2 ≤ 1 + t).
  { refine (Rle_rewrite_r (y := 1 - - t) _ _); [cring_paths |].
    exact (half_le_1_sub (- t) (Rlt_rewrite_l (Rabs_Ropp t)^ H)). }
  exact (Rle_double_of_half _ _ _ (ln_sub_lin_nonneg t Ht) Hc (ln_ineq_quadratic t Ht)).
Qed.

(** Within a half of zero, [1 + t] is positive. *)
Lemma one_plus_pos `{lem : ExcludedMiddle} `{ua : Univalence} (t : R) : Rabs t < / 2 -> 0 < 1 + t.
Proof.
  intro H.
  refine (Rlt_le_trans _ _ _ (Rinv_pos 2 Rlt_0_2) _).
  refine (Rle_rewrite_r (y := 1 - - t) _ _); [cring_paths |].
  exact (half_le_1_sub (- t) (Rlt_rewrite_l (Rabs_Ropp t)^ H)).
Qed.

Example ln_sub_lin_bound_0 `{lem : ExcludedMiddle} `{ua : Univalence}
  : 0 - ln (1 + 0) ≤ 2 * (0 * 0).
Proof.
  assert (H : Rabs 0 < / 2) by exact (Rlt_rewrite_l Rabs_R0^ (Rinv_pos 2 Rlt_0_2)).
  exact (ln_sub_lin_bound 0 H (one_plus_pos 0 H)).
Qed.

(** * 2. The derivative and continuity of [ln] *)

(** At [t = k / x], the increment of [ln] from [x] is [ln (1 + t)]. *)
Lemma ln_increment `{lem : ExcludedMiddle} `{ua : Univalence} (x k : R) : 0 < x -> 0 < 1 + k / x
  -> ln (x + k) - ln x = ln (1 + k / x).
Proof.
  intros Hx Ht.
  assert (p : x + k = x * (1 + k / x)) by cfield_lra.
  rewrite p, (ln_mult x _ Hx Ht). cring_paths.
Qed.

Lemma derivable_pt_lim_ln `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : R) : 0 < x -> derivable_pt_lim ln x (/ x).
Proof.
  intro Hx. pose proof (Rinv_pos x Hx) as Hix. pose proof Rlt_0_2 as H2.
  refine (derivable_pt_lim_quadratic ln x (/ x) (x / 2) (2 * (/ x * / x))
            (Rdiv_pos _ _ Hx Rlt_0_2)
            (Rmult_le_pos _ _ (Rlt_le_incl _ _ Rlt_0_2) (Rle_0_sqr _)) (fun k _ Hk => _)).
  assert (Ht : Rabs (k / x) < / 2).
  { refine (Rlt_rewrite_l (Rabs_mult k (/ x) @ ap (mult (Rabs k)) (Rabs_pos_eq _ (Rlt_le_incl _ _ Hix)))^ _).
    refine (Rlt_rewrite_r (x := Rabs k * / x) (y := x / 2 * / x) _ _); [cfield_lra |].
    exact (Rmult_lt_compat_r _ _ _ Hix Hk). }
  pose proof (one_plus_pos _ Ht) as Ht1.
  assert (p : ln (x + k) - ln x - / x * k = - (k / x - ln (1 + k / x))).
  { rewrite (ln_increment x k Hx Ht1). cring_paths. }
  rewrite p, Rabs_Ropp, (Rabs_pos_eq _ (ln_sub_lin_nonneg _ Ht1)).
  refine (Rle_rewrite_r _ (ln_sub_lin_bound _ Ht Ht1)). cring_paths.
Qed.

Example derivable_pt_lim_ln_1 `{lem : ExcludedMiddle} `{ua : Univalence} : derivable_pt_lim ln 1 1.
Proof.
  refine (transport (derivable_pt_lim ln 1) _ (derivable_pt_lim_ln 1 Rlt_0_1)).
  cfield_paths.
Qed.

Lemma continuity_ln `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : R) : 0 < x -> continuity_pt ln x.
Proof. intro Hx. exact (derivable_continuous_pt ln x _ (derivable_pt_lim_ln x Hx)). Qed.

Lemma derivable_pt_lim_ln_comp `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (x l : R)
  : 0 < f x -> derivable_pt_lim f x l -> derivable_pt_lim (fun y => ln (f y)) x (/ f x * l).
Proof. intros Hp Hf. exact (derivable_pt_lim_comp f ln x l _ Hf (derivable_pt_lim_ln (f x) Hp)). Qed.
