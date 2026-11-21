(** The averaging recursion and a contraction margin, for the lemma 3
    of Jaakkola, Jordan and Singh. If [0 ≤ αₙ ≤ 1], [Σ αₙ] diverges and
    [fₙ₊₁ = (1 - αₙ) fₙ + αₙ C], then [fₙ → C]: [fₙ - C] is
    [(f₀ - C) ∏ₖ₍ₙ (1 - αₖ)], and the product tends to zero
    ([Analysis/ProductDivergent]). For [0 < γ < 1] the margin
    [ε = (1 - γ)/(2γ)] is positive with [γ ≤ 1/(1 + ε)], and
    [C/(1 + ε)ⁿ → 0].

    Re-proved from FormalML QLearn/jaakkola_vector ([gamma_eps_le],
    [lemma3_gamma_eps_le], [lemma3_helper_iter_conv],
    [lemma3_helper_iter_conv1], [lemma3_helper_iter_conv2],
    [lemma3_lim_eps]; lines 728-772 and 847-954; the module names no
    author; IBM's FormalML project).
    Changes: one statement for [0 ≤ αₙ ≤ 1], so no case on whether some
    [αₙ = 1]; the margin a definition rather than
    an existential; [lemma3_gamma_eps_le] the margin of
    [γ + (1 - γ)/2].

    Contents:
    1. The averaging recursion
    2. The margin of a factor below 1

    Layer: Analysis.

    Provenance: FormalML; module QLearn/jaakkola_vector (`gamma_eps_le`,
    `lemma3_gamma_eps_le`, `lemma3_helper_iter_conv`, `_conv1`, `_conv2`,
    `lemma3_lim_eps`, lines 728-772 and 847-954 read); commit
    8ee433dc802fca35f6bceb6dacb69d3c1315e886; 7583 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations RangeSum CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Order Inequalities Abs Dist Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitAlgebra PowLimit InfiniteProduct ProductDivergent.
Local Open Scope hierarchy_scope.

(** * 1. The averaging recursion *)

Section Averaging.
  Context (alpha f : nat -> R) (C : R) (hf : forall n, f (S n) = (1 - alpha n) * f n + alpha n * C).

  (** [fₙ - C = (f₀ - C) ∏ₖ₍ₙ (1 - αₖ)]. *)
  Lemma averaging_closed `{ua : Univalence}
      (n : nat) : f n - C = (f 0%nat - C) * prod_range (fun k => 1 - alpha k) n.
  Proof.
    induction n as [| n IH].
    - change (f 0%nat - C = (f 0%nat - C) * 1). cring_paths.
    - rewrite prod_range_S, hf.
      assert (e : (1 - alpha n) * f n + alpha n * C - C = (1 - alpha n) * (f n - C)) by cring_paths.
      rewrite e, IH. cring_paths.
  Qed.

  Theorem averaging_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      (h0 : forall n, 0 ≤ alpha n) (h1 : forall n, alpha n ≤ 1)
    (d : cv_infty (sum_range alpha)) : Un_cv f C.
  Proof.
    pose proof (CV_scal (f 0%nat - C) _ _ (prod_one_minus_lim_0 alpha h0 h1 d)) as q.
    intros eps he. refine (Trunc_functor (-1) _ (q eps he)). intros [N hN]. exists N. intros k hk.
    pose proof (hN k hk) as dk. unfold Rdist in *. rewrite (averaging_closed k).
    assert (e : forall a, a - (f 0%nat - C) * 0 = a) by (intros a; cring_paths).
    rewrite e in dk. exact dk.
  Qed.
End Averaging.

(** Steps [1/2] average [0] towards [1]: [f₂ = 3/4]. *)
Example averaging_half `{lem : ExcludedMiddle} `{ua : Univalence}
  : let f := fix f (n : nat) : R := match n with 0%nat => 0 | S n => (1 - / 2) * f n + / 2 * 1 end in
    f 2%nat = 1 - / 2 * / 2.
Proof.
  cbv zeta. change ((1 - / 2) * ((1 - / 2) * 0 + / 2 * 1) + / 2 * 1 = 1 - / 2 * / 2).
  cfield_paths. exact (Rlt_neq _ Rlt_0_2).
Qed.

(** * 2. The margin of a factor below 1 *)

Definition contraction_margin `{lem : ExcludedMiddle} `{ua : Univalence}
    (g : R) : R := (1 - g) / (2 * g).

Example contraction_margin_half `{lem : ExcludedMiddle} `{ua : Univalence}
    : contraction_margin (/ 2) = / 2.
Proof.
  unfold contraction_margin. cfield_paths.
  exact (Rlt_neq _ Rlt_0_2).
Qed.

Section Margin.
  Context (g : R) (hg0 : 0 < g) (hg1 : g < 1).

  Lemma contraction_margin_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      : 0 < contraction_margin g.
  Proof.
    exact (Rdiv_pos _ _ (ltac:(linarith) : 0 < 1 - g) (Rmult_lt_0_compat _ _ Rlt_0_2 hg0)).
  Qed.

  (** [γ ≤ 1/(1 + ε)]. *)
  Lemma contraction_margin_le `{lem : ExcludedMiddle} `{ua : Univalence}
      : g ≤ / (1 + contraction_margin g).
  Proof.
    assert (p1 : 0 < 1 + g) by linarith.
    assert (e : / (1 + contraction_margin g) = g + g * (1 - g) / (1 + g)).
    { unfold contraction_margin. cfield_paths.
      repeat split; apply Rlt_neq; first [exact Rlt_0_2 | exact hg0 | exact p1 |
        (pose proof (Rdiv_pos (1 - g) (2 * g) ltac:(linarith) (Rmult_lt_0_compat _ _ Rlt_0_2 hg0));
         linarith)]. }
    rewrite e.
    pose proof (Rdiv_pos (g * (1 - g)) (1 + g) (Rmult_lt_0_compat _ _ hg0 (ltac:(linarith) : 0 < 1 - g)) p1).
    linarith.
  Qed.
End Margin.

(** The midpoint [γ + (1 - γ)/2] is below 1, with its own margin. *)
Lemma contraction_margin_mid `{lem : ExcludedMiddle} `{ua : Univalence}
    (g : R) (hg0 : 0 < g) (hg1 : g < 1)
  : (0 < contraction_margin (g + (1 - g) / 2))
    * (g + (1 - g) / 2 ≤ / (1 + contraction_margin (g + (1 - g) / 2))).
Proof.
  assert (h0 : 0 < g + (1 - g) / 2) by linarith. assert (h1 : g + (1 - g) / 2 < 1) by linarith.
  exact (contraction_margin_pos _ h0 h1, contraction_margin_le _ h0 h1).
Qed.

(** [C/(1 + ε)ⁿ → 0] for [ε > 0]. *)
Lemma geometric_shrink_cv `{lem : ExcludedMiddle} `{ua : Univalence}
    (C eps : R) (he : 0 < eps) : Un_cv (fun n => C * pow (/ (1 + eps)) n) 0.
Proof.
  assert (p : 0 < 1 + eps) by linarith.
  assert (hl : / (1 + eps) < 1).
  { assert (e : / (1 + eps) = 1 - eps / (1 + eps)) by (cfield_paths; exact (Rlt_neq _ p)).
    pose proof (Rdiv_pos _ _ he p). rewrite e. linarith. }
  pose proof (CV_scal C _ _ (pow_lt_1_zero_pos _ (Rinv_pos _ p) hl)) as q.
  assert (e : C * 0 = 0) by cring_paths. rewrite e in q. exact q.
Qed.
