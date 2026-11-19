(** The Kullback-Leibler divergence of two mass functions on
    [{0, ..., n - 1}], [D(p‖q) = Σ_i p_i ln (p_i / q_i)], for [p ≥ 0]
    and [q > 0]: Gibbs' inequality [D(p‖q) ≥ 0] when both sum to [1],
    and the Donsker-Varadhan change of measure
    [Σ_i p_i g_i - D(p‖q) ≤ ln Σ_i q_i e^{g_i}] for any [g].

    Original. Gibbs' inequality is summed from
    [p - q ≤ p ln (p / q)], which is [ln x ≤ x - 1] at [x = q / p]
    ([Ln.ln_le_sub1]) when [p > 0] and holds outright when [p = 0].
    The change of measure is Gibbs' inequality for [p] against the
    tilted mass function [q_i e^{g_i} / Z], [Z = Σ_i q_i e^{g_i}]. The
    statement is the step (31.2) of the proof of Theorem 31.1, p. 416, of
    Shalev-Shwartz and Ben-David, *Understanding Machine Learning*
    (2014), authors' online copy, with any [g] for [2 (m - 1) Δ²]; the
    book gets it by Jensen's inequality. Zeros are allowed in [p], where [0 ln (0 / q)] is [0]
    because it is a product with [0], whatever [ln 0] is.

    Contents:
    1. The divergence and Gibbs' inequality
    2. The Donsker-Varadhan change of measure

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations RangeSum CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Ln.

Local Open Scope hierarchy_scope.

(** * 1. The divergence and Gibbs' inequality *)

(** [D(p‖q) = Σ_{i < n} p_i ln (p_i / q_i)]. *)
Definition kl_fin `{lem : ExcludedMiddle} `{ua : Univalence}
  (p q : nat -> R) (n : nat) : R := sum_range (fun i => p i * ln (p i / q i)) n.

(** On one point the divergence of [p] from itself is [p_0 ln 1 = 0]. *)
Example kl_fin_self_one `{lem : ExcludedMiddle} `{ua : Univalence}
  (p : nat -> R) (h : 0 < p 0%nat) : kl_fin p p 1 = 0.
Proof.
  change (0 + p 0%nat * ln (p 0%nat / p 0%nat) = 0).
  assert (e : p 0%nat / p 0%nat = 1) by (cfield_paths; exact (Rlt_neq _ h)).
  rewrite e, ln_1. cring_paths.
Qed.

(** One term: [p - q ≤ p ln (p / q)] for [p ≥ 0] and [q > 0]. *)
Lemma kl_term_lower `{lem : ExcludedMiddle} `{ua : Univalence}
  (p q : R) (hp : 0 ≤ p) (hq : 0 < q) : p - q ≤ p * ln (p / q).
Proof.
  destruct (Rle_lt_dec p 0) as [l | l].
  - assert (z : p = 0) by exact (LinarithSound.linarith_eq _ _ l hp).
    rewrite z. assert (z' : 0 * ln (0 / q) = 0) by cring_paths. rewrite z'. linarith.
  - assert (hqp : 0 < q / p) by exact (Rmult_lt_0_compat _ _ hq (Rinv_pos _ l)).
    pose proof (ln_le_sub1 _ hqp) as h.
    rewrite (ln_div q p hq l) in h. rewrite (ln_div p q l hq).
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ l) h) as h'.
    assert (e : p * (q / p - 1) = q - p) by (cfield_paths; exact (Rlt_neq _ l)).
    rewrite e in h'.
    assert (e1 : p * (ln q - ln p) = - (p * (ln p - ln q))) by cring_paths.
    rewrite e1 in h'. linarith.
Qed.

(** Gibbs' inequality: [D(p‖q) ≥ 0] for mass functions with [q > 0]. *)
Theorem kl_fin_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} (p q : nat -> R) (n : nat)
  (hp : forall i, (i < n)%nat -> 0 ≤ p i) (hq : forall i, (i < n)%nat -> 0 < q i)
  (sp : sum_range p n = 1) (sq : sum_range q n = 1)
  : 0 ≤ kl_fin p q n.
Proof.
  assert (h : sum_range (fun i => p i - q i) n ≤ kl_fin p q n).
  { apply sum_range_le. intros i hi. exact (kl_term_lower _ _ (hp i hi) (hq i hi)). }
  rewrite sum_range_minus, sp, sq in h. linarith.
Qed.

(** * 2. The Donsker-Varadhan change of measure *)

(** The normaliser [Σ_i q_i e^{g_i}] of a mass function [q > 0] is
    positive. *)
Lemma tilt_pos `{lem : ExcludedMiddle} `{ua : Univalence}
  (q g : nat -> R) (n : nat) (hq : forall i, (i < n)%nat -> 0 < q i)
  (sq : sum_range q n = 1)
  : 0 < sum_range (fun i => q i * exp (g i)) n.
Proof.
  assert (hqe : forall i, (i < n)%nat -> 0 < q i * exp (g i)).
  { intros i hi. exact (Rmult_lt_0_compat _ _ (hq i hi) (exp_pos _)). }
  destruct n as [| n'].
  - change (0 = 1) in sq. pose proof Rlt_0_1. linarith.
  - change (0 < sum_range (fun i => q i * exp (g i)) n' + q n' * exp (g n')).
    pose proof (sum_range_nonneg (fun i => q i * exp (g i)) n'
                  (fun i hi => Rlt_le_incl _ _ (hqe i (Nat.Core.leq_succ_r hi)))).
    pose proof (hqe n' (Nat.Core.leq_refl _)). linarith.
Qed.

(** [Σ_i p_i g_i - D(p‖q) ≤ ln Σ_i q_i e^{g_i}]. *)
Theorem donsker_varadhan `{lem : ExcludedMiddle} `{ua : Univalence} (p q g : nat -> R) (n : nat)
  (hp : forall i, (i < n)%nat -> 0 ≤ p i) (hq : forall i, (i < n)%nat -> 0 < q i)
  (sp : sum_range p n = 1) (sq : sum_range q n = 1)
  : sum_range (fun i => p i * g i) n - kl_fin p q n
    ≤ ln (sum_range (fun i => q i * exp (g i)) n).
Proof.
  set (Z := sum_range (fun i => q i * exp (g i)) n).
  assert (hqe : forall i, (i < n)%nat -> 0 < q i * exp (g i)).
  { intros i hi. exact (Rmult_lt_0_compat _ _ (hq i hi) (exp_pos _)). }
  assert (hZ : 0 < Z) by exact (tilt_pos q g n hq sq).
  (* The tilted mass function [q_i e^{g_i} / Z]. *)
  set (r := fun i => q i * exp (g i) / Z).
  assert (hr : forall i, (i < n)%nat -> 0 < r i).
  { intros i hi. exact (Rmult_lt_0_compat _ _ (hqe i hi) (Rinv_pos _ hZ)). }
  assert (sr : sum_range r n = 1).
  { unfold r. rewrite <- sum_range_mult_r. change (Z / Z = 1). cfield_paths. exact (Rlt_neq _ hZ). }
  pose proof (kl_fin_nonneg p r n hp hr sp sr) as hk.
  assert (e : kl_fin p r n
              = sum_range (fun i => p i * ln (p i / q i) + p i * ln Z - p i * g i) n).
  { apply fold_range_ext. intros i hi. destruct (Rle_lt_dec (p i) 0) as [l | l].
    - assert (z : p i = 0) by exact (LinarithSound.linarith_eq _ _ l (hp i hi)).
      rewrite z. cring_paths.
    - unfold r. rewrite (ln_div _ _ l (hr i hi)), (ln_div _ _ l (hq i hi)),
        (ln_div _ _ (hqe i hi) hZ), (ln_mult _ _ (hq i hi) (exp_pos _)), ln_exp.
      cring_paths. }
  rewrite e, sum_range_minus in hk. unfold sum_range in hk. rewrite fold_range_op in hk.
  change (0 ≤ kl_fin p q n + sum_range (fun i => p i * ln Z) n
              - sum_range (fun i => p i * g i) n) in hk.
  rewrite <- sum_range_mult_r, sp in hk.
  assert (u1 : 1 * ln Z = ln Z) by cring_paths. rewrite u1 in hk. linarith.
Qed.
