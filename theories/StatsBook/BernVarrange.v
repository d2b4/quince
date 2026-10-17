(** Range of the variance of the Bernoulli distribution.
    StatProofBook P303 (bern-varrange).
    Shows that p(1-p) is bounded between 0 and 1/4 for p in [0,1].

    Source: StatProofBook P303 (bern-varrange), "Range of the variance of
    the Bernoulli distribution", Joram Soch, 2022-01-27,
    https://statproofbook.github.io/P/bern-varrange.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations OrderedRing.
From Quince.Reals Require Import Axioms Ring Order.
Local Open Scope hierarchy_scope.

Definition bern_var (p : R) : R := p * (1 - p).

(** * Helper lemmas *)

Lemma Rle_minus_nonneg (x y : R) : x ≤ y -> 0 ≤ y - x.
Proof.
  intro Hxy.
  pose proof (Rplus_le_compat_r x y (-x) Hxy) as H.
  exact (transport (fun w => w ≤ (y - x)) (Rplus_opp_r x) H).
Defined.

Lemma Ropp_lt_0 (x : R) : x < 0 -> 0 < -x.
Proof.
  intro H.
  pose proof (Rplus_lt_compat_l (-x) x 0 H) as H'.
  refine (transport (fun w => 0 < w) (Rplus_0_r (-x)) _).
  refine (transport (fun w => w < (-x + 0)) (Rplus_opp_l x) H').
Defined.

Lemma Rlt_0_2 : 0 < 2.
Proof.
  pose proof (Rplus_lt_compat_l 1 0 1 strict_ordered_ring_zero_lt_one) as H.
  assert (H12 : 1 < 2).
  { exact (transport (fun w => w < 2) (Rplus_0_r 1) H). }
  exact (Rlt_trans 0 1 2 strict_ordered_ring_zero_lt_one H12).
Defined.

Lemma Rlt_0_4 : 0 < 2 * 2.
Proof.
  pose proof (Rmult_lt_compat_l 2 0 2 Rlt_0_2 Rlt_0_2) as H.
  assert (H0 : 2 * 0 = 0) by ring_paths.
  exact (transport (fun w => w < (2 * 2)) H0 H).
Defined.

Lemma Ropp_0_lt (x : R) : 0 < x -> -x < 0.
Proof.
  intro H.
  pose proof (Rplus_lt_compat_l (-x) 0 x H) as H'.
  refine (transport (fun w => -x < w) (Rplus_opp_l x) _).
  refine (transport (fun w => w < (-x + x)) (Rplus_0_r (-x)) H').
Defined.

Lemma Ropp_le_0 (x : R) : 0 ≤ x -> -x ≤ 0.
Proof.
  intros [H | E].
  - left. exact (Ropp_0_lt x H).
  - right.
    assert (Hneg : -x = -0) by (exact (ap (fun w => - w) E^)).
    assert (H0 : -0 = 0) by ring_paths.
    exact (Hneg @ H0).
Defined.

Lemma Rsqr_nonneg (x : R) : 0 ≤ x * x.
Proof.
  destruct (Rlt_trichotomy 0 x) as [[H | H] | H].
  - left.
    pose proof (Rmult_lt_compat_l x 0 x H H) as H'.
    assert (H0 : x * 0 = 0) by ring_paths.
    exact (transport (fun w => w < x * x) H0 H').
  - right.
    assert (Hxx : x * x = 0 * 0).
    { exact (ap (fun w => w * x) H^ @ ap (fun w => 0 * w) H^). }
    assert (H0 : 0 * 0 = 0) by ring_paths.
    exact ((Hxx @ H0)^).
  - left.
    pose proof (Ropp_lt_0 x H) as Hneg.
    pose proof (Rmult_lt_compat_l (-x) 0 (-x) Hneg Hneg) as H'.
    assert (H0 : -x * 0 = 0) by ring_paths.
    assert (Hsq : -x * -x = x * x) by ring_paths.
    exact (transport (fun w => 0 < w) Hsq (transport (fun w => w < (-x * -x)) H0 H')).
Defined.

Lemma Rle_sub_nonneg (a y : R) : 0 ≤ y -> a - y ≤ a.
Proof.
  intro Hy.
  pose proof (Ropp_le_0 y Hy) as Hneg.
  pose proof (Rplus_le_compat_l a (-y) 0 Hneg) as H.
  exact (transport (fun w => (a - y) ≤ w) (Rplus_0_r a) H).
Defined.

Theorem bern_var_range : forall p : R,
  (0 ≤ p) * (p ≤ 1) -> (0 ≤ bern_var p) * (bern_var p ≤ 1/4).
Proof.
  intros p [Hge0 Hle1].
  unfold bern_var.
  split.
  - (* 0 ≤ p * (1 - p) *)
    apply (ordered_ring_mult_nonneg p (1 - p) Hge0 (Rle_minus_nonneg p 1 Hle1)).
  - (* p * (1 - p) ≤ 1/4 *)
    assert (H : p * (1 - p) = 1/4 - (p - 1/2) * (p - 1/2)).
    { field_paths.
      split.
      - apply (Rlt_Req_neq' 2 Rlt_0_2).
      - apply (Rlt_Req_neq' (2 * 2) Rlt_0_4). }
    refine (transport (fun w => w ≤ 1/4) H^ _).
    apply (Rle_sub_nonneg (1/4) ((p - 1/2) * (p - 1/2)) (Rsqr_nonneg (p - 1/2))).
Defined.
