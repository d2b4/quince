(** The products [∏ₖ₍ₙ (1 - yᵏ⁺¹)], for the lemma 3 of Jaakkola, Jordan
    and Singh. The Weierstrass product inequality: for [aₖ ∈ [0, 1]],
    [∏ₖ₍ₙ (1 - aₖ) ≥ 1 - Σₖ₍ₙ aₖ]. For [0 ≤ y < 1] the sums of [yᵏ⁺¹] are
    at most [y/(1 - y)], so every product [∏ₖ₍ₙ (1 - yᵏ⁺¹)] lies in
    [[1 - y/(1 - y), 1]]: once [y ≤ δ/(1 + δ)] all of them are at least
    [1 - δ], which is what the limit of the infinite product at [y = 0]
    is used for. For [y ≤ 1/2] they also lie between [exp (-2s)] and
    [exp (-s)], [s] the sum of the [yᵏ⁺¹].

    Re-proved from FormalML QLearn/jaakkola_vector ([xm1_exp2],
    [prod_pow_m1_le], [prod_pow_m1_le_alt], [lim_seq_prod_pow_m1_le1],
    [lim_seq_prod_pow_m1_le1_alt], [lemma3_plim_Rabs], [lemma3_plim0],
    [lemma3_plim1], [lemma3_plim], [lemma3_plim_pos]; lines 955-1168 and
    1789-1831) and QLearn/lim_add ([is_lim_exp_c_Rabs_y_m1] and the
    limits of [y/(1 - y)] it rests on; lines 1-343); the modules name no
    author; IBM's FormalML project.
    Changes: the bounds uniform in the length of the product, by the
    Weierstrass inequality, in place of the limit of the infinite
    product and the limit at 0 of [exp (c y/(1 - y))]; so no filters,
    no [Lim_seq] and no function limits; the exponential bounds for
    [y ≤ 1/2] given rather than below an existential bound.

    Contents:
    1. The Weierstrass product inequality
    2. Products of [1 - yᵏ⁺¹]
    3. Exponential bounds

    Layer: Analysis.

    Provenance: FormalML; module QLearn/jaakkola_vector (`xm1_exp2`,
    `prod_pow_m1_le`, `_alt`, `lim_seq_prod_pow_m1_le1`, `_alt`,
    `lemma3_plim_Rabs`, `lemma3_plim0`, `_plim1`, `_plim`, `_plim_pos`, lines
    955-1168 and 1789-1831 read), QLearn/lim_add (lines 1-343 read); commit
    8ee433dc802fca35f6bceb6dacb69d3c1315e886; 7583 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations RangeSum CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp InfiniteProduct ProductDivergent ProductBounds.
Local Open Scope hierarchy_scope.

(** * 1. The Weierstrass product inequality *)

Lemma prod_one_minus_ge `{lem : ExcludedMiddle} `{ua : Univalence}
    (a : nat -> R) (h0 : forall k, 0 ≤ a k) (h1 : forall k, a k ≤ 1) (n : nat)
  : 1 - sum_range a n ≤ prod_range (fun k => 1 - a k) n.
Proof.
  induction n as [| n IH].
  - change (1 - 0 ≤ 1). exact (ltac:(linarith)).
  - rewrite prod_range_S. change (1 - (sum_range a n + a n) ≤ prod_range (fun k => 1 - a k) n * (1 - a n)).
    pose proof (prod_range_le_1 (fun k => 1 - a k) (fun k => ltac:(pose proof (h1 k); linarith))
                  (fun k => ltac:(pose proof (h0 k); linarith)) n) as p1.
    pose proof (Rmult_le_compat_r _ _ _ (h0 n) p1) as p2.
    assert (e : prod_range (fun k => 1 - a k) n * (1 - a n)
                = prod_range (fun k => 1 - a k) n - prod_range (fun k => 1 - a k) n * a n) by cring_paths.
    assert (e1 : 1 * a n = a n) by cring_paths. rewrite e1 in p2. rewrite e. linarith.
Qed.

(** * 2. Products of [1 - yᵏ⁺¹] *)

Section Powers.
  Context (y : R) (hy0 : 0 ≤ y) (hy1 : y < 1).

  Lemma pow_succ_bounds `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) : (0 ≤ pow y (S k)) * (pow y (S k) ≤ y).
  Proof.
    refine (pow_le _ _ hy0, _). rewrite pow_S.
    pose proof (pow_le_one y k hy0 (ltac:(linarith))) as p.
    pose proof (Rmult_le_compat_l _ _ _ hy0 p) as q. assert (e : y * 1 = y) by cring_paths. rewrite e in q. exact q.
  Qed.

  (** [Σₖ₍ₙ yᵏ⁺¹ (1 - y) = y - yⁿ⁺¹]. *)
  Lemma sum_pow_succ_closed `{ua : Univalence}
      (n : nat) : sum_range (fun k => pow y (S k)) n * (1 - y) = y - pow y (S n).
  Proof.
    induction n as [| n IH].
    - change (0 * (1 - y) = y - pow y 1). rewrite pow_1. cring_paths.
    - change ((sum_range (fun k => pow y (S k)) n + pow y (S n)) * (1 - y) = y - pow y (S (S n))).
      rewrite (pow_S y (S n)).
      assert (e : (sum_range (fun k => pow y (S k)) n + pow y (S n)) * (1 - y)
                  = sum_range (fun k => pow y (S k)) n * (1 - y) + pow y (S n) * (1 - y)) by cring_paths.
      rewrite e, IH. cring_paths.
  Qed.

  Lemma sum_pow_succ_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) : sum_range (fun k => pow y (S k)) n ≤ y / (1 - y).
  Proof.
    assert (q : 0 < 1 - y) by linarith.
    assert (e : sum_range (fun k => pow y (S k)) n
                = sum_range (fun k => pow y (S k)) n * (1 - y) * / (1 - y))
      by (cfield_paths; exact (Rlt_neq _ q)).
    rewrite e, sum_pow_succ_closed.
    assert (e2 : (y - pow y (S n)) * / (1 - y) = y / (1 - y) - pow y (S n) * / (1 - y)) by cring_paths.
    rewrite e2.
    pose proof (Rmult_le_pos _ _ (fst (pow_succ_bounds n)) (Rlt_le_incl _ _ (Rinv_pos _ q))). linarith.
  Qed.

  Theorem prod_pow_bounds `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat)
    : (1 - y / (1 - y) ≤ prod_range (fun k => 1 - pow y (S k)) n)
      * (prod_range (fun k => 1 - pow y (S k)) n ≤ 1).
  Proof.
    assert (h0 : forall k, 0 ≤ pow y (S k)) by exact (fun k => fst (pow_succ_bounds k)).
    assert (h1 : forall k, pow y (S k) ≤ 1)
      by exact (fun k => Rle_trans _ _ _ (snd (pow_succ_bounds k)) (Rlt_le_incl _ _ hy1)).
    split.
    - pose proof (prod_one_minus_ge _ h0 h1 n) as p. pose proof (sum_pow_succ_le n). cbv beta in p. linarith.
    - exact (prod_range_le_1 (fun k => 1 - pow y (S k)) (fun k => ltac:(pose proof (h1 k); linarith))
               (fun k => ltac:(pose proof (h0 k); linarith)) n).
  Qed.
End Powers.

(** Every product is at least [1 - δ] once [0 ≤ y ≤ δ/(1 + δ)]. *)
Theorem prod_pow_near_one `{lem : ExcludedMiddle} `{ua : Univalence}
    (delta y : R) (hd : 0 < delta) (hy0 : 0 ≤ y) (hy : y ≤ delta / (1 + delta))
  (n : nat) : 1 - delta ≤ prod_range (fun k => 1 - pow y (S k)) n.
Proof.
  assert (p : 0 < 1 + delta) by linarith.
  assert (hq : delta / (1 + delta) = 1 - / (1 + delta)) by (cfield_paths; exact (Rlt_neq _ p)).
  pose proof (Rinv_pos _ p) as pi.
  assert (hy1 : y < 1) by (rewrite hq in hy; linarith).
  assert (q : 0 < 1 - y) by linarith.
  assert (e : delta - y / (1 - y) = (1 + delta) * (delta / (1 + delta) - y) * / (1 - y)).
  { cfield_paths. exact (Rlt_neq _ q, Rlt_neq _ p). }
  pose proof (Rmult_le_pos _ _ (Rmult_le_pos _ _ (Rlt_le_incl _ _ p) (ltac:(linarith) : 0 ≤ delta / (1 + delta) - y))
                (Rlt_le_incl _ _ (Rinv_pos _ q))) as r.
  rewrite <- e in r. pose proof (fst (prod_pow_bounds y hy0 hy1 n)). linarith.
Qed.

Example prod_pow_two_half `{lem : ExcludedMiddle} `{ua : Univalence}
    : prod_range (fun k => 1 - pow (/ 2) (S k)) 2 = (1 - / 2) * (1 - / 2 * / 2).
Proof.
  change (1 * (1 - pow (/ 2) 1) * (1 - pow (/ 2) 2) = (1 - / 2) * (1 - / 2 * / 2)).
  rewrite !pow_S, pow_0. cring_paths.
Qed.

(** * 3. Exponential bounds *)

(** For [0 ≤ y ≤ 1/2], [exp (-2s) ≤ ∏ₖ₍ₙ (1 - yᵏ⁺¹) ≤ exp (-s)] with [s = Σₖ₍ₙ yᵏ⁺¹]. *)
Theorem prod_pow_exp_bounds `{lem : ExcludedMiddle} `{ua : Univalence}
    (y : R) (hy0 : 0 ≤ y) (hy1 : y ≤ / 2) (n : nat)
  : (exp (- (2 * sum_range (fun k => pow y (S k)) n)) ≤ prod_range (fun k => 1 - pow y (S k)) n)
    * (prod_range (fun k => 1 - pow y (S k)) n ≤ exp (- sum_range (fun k => pow y (S k)) n)).
Proof.
  assert (hy2 : y < 1) by linarith.
  assert (h0 : forall k, 0 ≤ pow y (S k)) by exact (fun k => fst (pow_succ_bounds y hy0 hy2 k)).
  assert (hh : forall k, pow y (S k) ≤ / 2)
    by exact (fun k => Rle_trans _ _ _ (snd (pow_succ_bounds y hy0 hy2 k)) hy1).
  assert (h1 : forall k, pow y (S k) ≤ 1) by (intros k; pose proof (hh k); linarith).
  split.
  - assert (e : forall m, sum_range (fun k => - (2 * pow y (S k))) m = - (2 * sum_range (fun k => pow y (S k)) m)).
    { intros m. induction m as [| m IH]; [change (0 = - (2 * 0)); cring_paths |].
      change (sum_range (fun k => - (2 * pow y (S k))) m + - (2 * pow y (S m))
              = - (2 * (sum_range (fun k => pow y (S k)) m + pow y (S m)))).
      rewrite IH. cring_paths. }
    rewrite <- e, exp_sum_range.
    refine (prod_range_le _ _ (fun k => Rlt_le_incl _ _ (exp_pos _)) _ n). intros k.
    exact (exp_neg_two_le _ (h0 k) (hh k)).
  - exact (prod_one_minus_le_exp (fun k => pow y (S k)) h1 n).
Qed.
