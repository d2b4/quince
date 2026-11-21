(** The regret of Reddi, Kale and Kumar's second counterexample: Adam's
    iterate at cycle starts reaches [1] and stays there
    ([adam_cycle_reaches_one], [adam_cycle_stays_one]), each later cycle
    costs at least [2] against [-1], so after [Ck] rounds the regret is
    eventually at least [k] and the average regret at least [1/C]
    ([adam_moment_average_regret]); [-1] is the best fixed point over
    whole cycles ([adam_moment_comparator]).

    The iterate climbs by [α λ/√(Ck + 1)] a cycle while below [1]
    ([Learning/AdamMomentRound]); after [N] cycles that is at least
    [N α λ/√(1 + C(1 + N))], which passes [2] once
    [(αλ)² N ≥ 9(1 + 2C)]. The source takes the divergence of
    [Σ 1/√t] for granted at this point; this is that step. Its regret
    bound [R_T ≥ 2(T - T₁')/C] is [adam_moment_regret]'s
    [k ≤ R_{Ck}] for [k ≥ 2CK], with the cycles before [K] counted
    at their worst, [-2(C - 1)] each.

    Written here, following Reddi, Kale and Kumar, *On the Convergence
    of Adam and Beyond*, ICLR 2018, arXiv 1904.09237v1, the end of the
    proof of Theorem 2 in Appendix B (p. 14).

    Contents:
    1. Reaching [1]
    2. The regret

    Layer: Learning.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From HoTT Require Import Truncations.Core.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import RangeSum.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Order.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Archimedean.
From Quince.Reals Require Import Pow.
From Quince.Reals Require Import MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sqrt.
From Quince.Learning Require Import AdamMoment.
From Quince.Learning Require Import AdamMomentRound.

Local Open Scope hierarchy_scope.

(** [Σ_{i<n} c = n c]. *)
Local Lemma sum_const_INR `{ua : Univalence} (c : R) (n : nat)
  : sum_range (fun _ => c) n = INR n * c.
Proof.
  induction n as [|n IH].
  - change (0 = 0 * c). cring_paths.
  - rewrite sum_range_succ, IH. change (INR (S n)) with (1 + INR n). cring_paths.
Qed.

Section AdamMomentRegret.
  Context `{lem : ExcludedMiddle} `{ua : Univalence}
    (b1 q alpha x0 : R) (g : nat -> R) (p r : nat)
    (hb1 : 0 ≤ b1) (hbq : b1 < q) (hq1 : q < 1) (ha : 0 < alpha)
    (hx0 : -1 ≤ x0) (hx1 : x0 ≤ 1)
    (hgC : forall k, g ((p + r) * k)%nat = INR (p + r))
    (hg1 : forall k i, (0 < i)%nat -> (i < p + r)%nat -> g ((p + r) * k + i)%nat = -1)
    (hr : (0 < r)%nat)
    (H1 : pow q p * INR (p + r) ≤ 1)
    (H2 : 4 < INR r * (1 - pow b1 p) * (1 - b1 / q) * sqrt (1 - q * q)).

  Local Notation C := (p + r)%nat.
  Local Notation x := (adam_iter b1 (q * q) alpha x0 g).

  Local Definition progress := adam_cycle_progress b1 q alpha x0 g p r hb1 hbq hq1 ha hx0 hx1
                                 hgC hg1 hr H1 H2.

  Local Lemma lam_pos : 0 < alpha * adam_lambda b1 q p r.
  Proof. apply Rmult_lt_0_compat; [exact ha | eapply adam_lambda_pos; eassumption]. Qed.

  Local Lemma C_succ' : {c : nat & C = S c}.
  Proof.
    destruct r as [|r']; [destruct (not_lt_zero_r _ hr)|].
    exact (_; nat_add_succ_r p r').
  Qed.

  Local Lemma D_pos (k : nat) : 0 < sqrt (INR (S (C * k))).
  Proof.
    apply sqrt_lt_pos. change (0 < 1 + INR (C * k)).
    pose proof (INR_nonneg (C * k)). pose proof Rlt_0_1. linarith.
  Qed.

  (** * 1. Reaching [1] *)

  (** From [1], a cycle stays at [1]. *)
  Lemma adam_cycle_stays_one (k : nat) (hk : (1 <= k)%nat) (hx : x (C * k) = 1)
    : x (C * S k) = 1.
  Proof.
    pose proof (progress k hk) as h. rewrite hx in h.
    assert (0 < alpha * adam_lambda b1 q p r / sqrt (INR (S (C * k))))
      by (apply Rmult_lt_0_compat; [exact lam_pos | exact (Rinv_pos _ (D_pos k))]).
    rewrite Rmin_left in h by linarith.
    apply Rle_antisym; [exact (adam_iter_le_one _ _ _ _ _ hx1 _) | exact h].
  Qed.

  (** Below [1], a cycle climbs by [α λ/√(Ck + 1)]. *)
  Local Lemma adam_cycle_climbs (k : nat) (hk : (1 <= k)%nat) (hx : x (C * S k) < 1)
    : x (C * k) + alpha * adam_lambda b1 q p r / sqrt (INR (S (C * k))) ≤ x (C * S k).
  Proof.
    pose proof (progress k hk) as h.
    set (a := x (C * k) + alpha * adam_lambda b1 q p r / sqrt (INR (S (C * k)))) in *.
    destruct (Rle_lt_dec 1 a) as [h1 | h1].
    - rewrite (Rmin_left 1 a h1) in h. linarith.
    - rewrite (Rmin_right 1 a) in h by linarith. exact h.
  Qed.

  (** If no cycle start from the first on is at [1], then after [n ≤ N]
      more cycles the iterate has climbed [n α λ/√(1 + C(1 + N))]. *)
  Local Lemma adam_cycle_climb_sum (N : nat) (hno : forall j, (j <= N)%nat -> x (C * S j) < 1)
    (n : nat) (hn : (n <= N)%nat)
    : x C + INR n * (alpha * adam_lambda b1 q p r / sqrt (1 + INR C * (1 + INR N)))
      ≤ x (C * S n).
  Proof.
    induction n as [|n IH].
    - rewrite nat_mul_one_r. change (INR 0) with 0.
      assert (e : x C + 0 * (alpha * adam_lambda b1 q p r / sqrt (1 + INR C * (1 + INR N))) = x C)
        by cring_paths.
      rewrite e. exact (Rle_refl _).
    - pose proof (IH (leq_succ_l hn)) as hIH.
      pose proof (adam_cycle_climbs (S n) _ (hno (S n) hn)) as hc.
      assert (hle : sqrt (INR (S (C * S n))) ≤ sqrt (1 + INR C * (1 + INR N))).
      { apply sqrt_le_mono.
        { change (0 ≤ 1 + INR (C * S n)). pose proof (INR_nonneg (C * S n)).
          pose proof Rlt_0_1. linarith. }
        change (1 + INR (C * S n) ≤ 1 + INR C * (1 + INR N)). rewrite INR_mul_nat.
        pose proof (INR_le _ _ hn) as h. change (INR (S n)) with (1 + INR n) in h.
        assert (INR C * (1 + INR n) ≤ INR C * INR N)
          by (apply Rmult_le_compat_l; [exact (INR_nonneg C) | exact h]).
        change (INR (S n)) with (1 + INR n). pose proof (INR_nonneg C). linarith. }
      assert (hstep : alpha * adam_lambda b1 q p r / sqrt (1 + INR C * (1 + INR N))
                      ≤ alpha * adam_lambda b1 q p r / sqrt (INR (S (C * S n)))).
      { apply Rmult_le_compat_l; [exact (Rlt_le_incl _ _ lam_pos)|].
        exact (Rinv_le_contravar _ _ (D_pos (S n)) hle). }
      change (INR (S n)) with (1 + INR n). linarith.
  Qed.

  (** Either a cycle start among the first [n + 1] is at [1], or none is. *)
  Local Lemma adam_cycle_search (n : nat)
    : {K : nat & prod (1 <= K)%nat (x (C * K) = 1)}
      + (forall j, (j <= n)%nat -> x (C * S j) < 1).
  Proof.
    induction n as [|n IH].
    - destruct (Rle_lt_dec 1 (x (C * 1))) as [h | h].
      + left. exists 1%nat. refine (leq_refl _, _).
        exact (Rle_antisym _ _ (adam_iter_le_one _ _ _ _ _ hx1 _) h).
      + right. intros j hj. destruct j as [|j]; [exact h | destruct (not_lt_zero_r j hj)].
    - destruct IH as [IH | IH]; [left; exact IH|].
      destruct (Rle_lt_dec 1 (x (C * S (S n)))) as [h | h].
      + left. exists (S (S n)). refine (_, _).
        exact (Rle_antisym _ _ (adam_iter_le_one _ _ _ _ _ hx1 _) h).
      + right. intros j hj. destruct (leq_succ_dichotomy hj) as [e | hj'].
        * rewrite e. exact h.
        * exact (IH j hj').
  Qed.

  Lemma adam_cycle_reaches_one : merely {K : nat & prod (1 <= K)%nat (x (C * K) = 1)}.
  Proof.
    set (L := alpha * adam_lambda b1 q p r) in *.
    pose proof lam_pos as hL. fold L in hL.
    assert (hC : 0 ≤ INR C) by exact (INR_nonneg C).
    assert (hLL : 0 < L * L) by (apply Rmult_lt_0_compat; exact hL).
    pose proof (archimedes (9 * (1 + 2 * INR C) * / (L * L))) as hA.
    strip_truncations. destruct hA as [N hN].
    assert (hN1 : 9 * (1 + 2 * INR C) ≤ L * L * INR N).
    { assert (e : 9 * (1 + 2 * INR C) = L * L * (9 * (1 + 2 * INR C) * / (L * L)))
        by (cfield_paths; exact (Rlt_neq _ hL)).
      rewrite e. apply Rmult_le_compat_l; [linarith | linarith]. }
    assert (hNpos : 1 ≤ INR N).
    { destruct N as [|N]; [change (INR 0) with 0 in hN1;
        assert (e : L * L * 0 = 0) by cring_paths; linarith|].
      change (INR (S N)) with (1 + INR N). pose proof (INR_nonneg N). linarith. }
    destruct (adam_cycle_search N) as [hK | hno]; [exact (tr hK)|].
    pose proof (adam_cycle_climb_sum N hno N (leq_refl N)) as hc. fold L in hc.
    pose proof (adam_iter_ge_neg_one b1 (q * q) alpha x0 g hx0 C) as hxC.
    pose proof (hno N (leq_refl N)) as hxN.
    (* [√(1 + C(1 + N)) ≤ N L/3], so the climb is at least [3]. *)
    set (z := 1 + INR C * (1 + INR N)).
    assert (hz0 : 0 < z) by (unfold z; pose proof (INR_nonneg N);
      assert (0 ≤ INR C * (1 + INR N)) by (apply Rmult_le_pos; linarith); pose proof Rlt_0_1; linarith).
    assert (hz : z ≤ (INR N * L / 3) * (INR N * L / 3)).
    { assert (e : (INR N * L / 3) * (INR N * L / 3) = INR N * (L * L * INR N) / 9) by (cfield_paths; repeat split; apply Rlt_neq; first [assumption | pose proof Rlt_0_1; linarith]).
      rewrite e.
      assert (h9 : INR N * (9 * (1 + 2 * INR C)) ≤ INR N * (L * L * INR N))
        by (apply Rmult_le_compat_l; linarith).
      assert (hzN : z * 9 ≤ INR N * (9 * (1 + 2 * INR C))).
      { unfold z. assert (INR C * 1 ≤ INR C * INR N) by (apply Rmult_le_compat_l; linarith). linarith. }
      assert (e' : INR N * (L * L * INR N) / 9 = (INR N * (L * L * INR N)) * / 9) by reflexivity.
      assert (e9 : z = z * 9 * / 9) by (cfield_paths; repeat split; apply Rlt_neq; first [assumption | pose proof Rlt_0_1; linarith]).
      rewrite e9. apply Rmult_le_compat_r; [apply Rlt_le_incl, Rinv_pos; pose proof Rlt_0_1; linarith | linarith]. }
    assert (hNL : 0 ≤ INR N * L / 3)
      by (apply Rmult_le_pos; [apply Rmult_le_pos; [linarith | apply Rlt_le_incl; exact hL] | apply Rlt_le_incl, Rinv_pos; pose proof Rlt_0_1; linarith]).
    assert (hs : sqrt z ≤ INR N * L / 3)
      by (rewrite <- (sqrt_square _ hNL); apply sqrt_le_mono; [linarith | exact hz]).
    pose proof (sqrt_lt_pos _ hz0) as hs0.
    assert (h3 : 3 ≤ INR N * (L / sqrt z)).
    { assert (e : INR N * (L / sqrt z) = 3 * ((INR N * L / 3) * / sqrt z)) by (cfield_paths; repeat split; apply Rlt_neq; first [assumption | pose proof Rlt_0_1; linarith]).
      rewrite e.
      assert (1 ≤ (INR N * L / 3) * / sqrt z).
      { refine (Rle_rewrite_l (x := sqrt z * / sqrt z) _ (Rmult_le_compat_r _ _ _ _ hs)).
        - cfield_paths. exact (Rlt_neq _ hs0).
        - apply Rlt_le_incl, Rinv_pos; exact hs0. }
      linarith. }
    fold z in hc. assert (hbad : 1 < 1) by linarith. destruct (Rlt_irrefl _ hbad).
  Qed.

  Lemma adam_cycle_stays_one_after (K : nat) (hK : (1 <= K)%nat) (hx : x (C * K) = 1)
    (j : nat) : x (C * (K + j)) = 1.
  Proof.
    induction j as [|j IH]; [rewrite nat_add_zero_r; exact hx|].
    rewrite nat_add_succ_r. apply adam_cycle_stays_one; [|exact IH].
    exact (leq_trans hK (leq_add_r K j)).
  Qed.

  (** * 2. The regret *)

  Local Notation f := (fun t => g t * x t - g t * (-1)).

  (** A sum over [C(k + 1)] rounds splits off the last cycle. *)
  Local Lemma sum_cycle (h : nat -> R) (k : nat)
    : sum_range h (C * S k) = sum_range h (C * k) + sum_range (fun i => h (C * k + i)%nat) C.
  Proof. rewrite nat_mul_succ_r. exact (fold_range_add h (C * k) C). Qed.

  (** A cycle's sum is its first round plus the [C - 1] others. *)
  Local Lemma sum_cycle_first (h : nat -> R) (k c : nat) (eC : C = S c)
    : sum_range (fun i => h (C * k + i)%nat) C
      = h (C * k)%nat + sum_range (fun j => h (C * k + S j)%nat) c.
  Proof.
    refine (_ @ ap (fun z => z + _) (ap h (nat_add_zero_r (C * k)))).
    rewrite eC. exact (fold_range_shift _ c).
  Qed.

  (** Each cycle costs at least [C(x_{Ck} + 1) - 2(C - 1)] against [-1]. *)
  Local Lemma cycle_regret (k : nat)
    : INR C * (x (C * k) + 1) - 2 * (INR C - 1) ≤ sum_range (fun i => f (C * k + i)%nat) C.
  Proof.
    destruct C_succ' as [c eC].
    rewrite (sum_cycle_first f k c eC), hgC.
    assert (hlo : sum_range (fun _ => -2) c ≤ sum_range (fun j => f (C * k + S j)%nat) c).
    { apply sum_range_le. intros j hj. cbv beta.
      assert (hj' : (S j < C)%nat) by (rewrite eC; exact (leq_succ hj)).
      rewrite (hg1 k (S j) _ hj').
      pose proof (adam_iter_le_one b1 (q * q) alpha x0 g hx1 (C * k + S j)). linarith. }
    rewrite sum_const_INR in hlo.
    assert (eI : INR C = 1 + INR c) by (rewrite eC; reflexivity).
    rewrite eI in *. linarith.
  Qed.

  (** Every cycle costs at least [-2(C - 1)]. *)
  Local Lemma regret_floor (k : nat)
    : - (2 * (INR C - 1)) * INR k ≤ sum_range f (C * k).
  Proof.
    induction k as [|k IH].
    - rewrite nat_mul_zero_r. change (- (2 * (INR C - 1)) * 0 ≤ 0).
      refine (Rle_rewrite_l (x := 0) _ (Rle_refl _)). cring_paths.
    - rewrite sum_cycle. pose proof (cycle_regret k) as hc.
      pose proof (adam_iter_ge_neg_one b1 (q * q) alpha x0 g hx0 (C * k)).
      assert (0 ≤ INR C * (x (C * k) + 1)) by (apply Rmult_le_pos; [exact (INR_nonneg C) | linarith]).
      change (INR (S k)) with (1 + INR k). linarith.
  Qed.

  (** [-1] is the best fixed point over whole cycles: at [u] each cycle
      costs [u + 1] more. *)
  Lemma adam_moment_comparator (k : nat) (u : R) (hu : -1 ≤ u)
    : 0 ≤ sum_range (fun t => g t * u - g t * (-1)) (C * k).
  Proof.
    destruct C_succ' as [c eC].
    assert (eI : INR C = 1 + INR c) by (rewrite eC; reflexivity).
    induction k as [|k IH]; [rewrite nat_mul_zero_r; exact (Rle_refl _)|].
    pose proof (sum_cycle_first (fun t => g t * u - g t * (-1)) k c eC) as hs.
    cbv beta in hs |- *. rewrite sum_cycle. cbv beta. rewrite hs, hgC.
    assert (hlo : sum_range (fun _ => - (u + 1)) c
                  ≤ sum_range (fun j => g (C * k + S j)%nat * u - g (C * k + S j)%nat * (-1)) c).
    { apply sum_range_le. intros j hj. cbv beta.
      assert (hj' : (S j < C)%nat) by (rewrite eC; exact (leq_succ hj)).
      rewrite (hg1 k (S j) _ hj'). refine (Rle_rewrite_r _ (Rle_refl _)). cring_paths. }
    rewrite sum_const_INR in hlo. rewrite eI.
    assert (e : (1 + INR c) * u - (1 + INR c) * (-1) + INR c * (- (u + 1)) = u + 1) by cring_paths.
    linarith.
  Qed.

  Context (K : nat) (hK : (1 <= K)%nat) (hxK : x (C * K) = 1).

  Local Lemma at_one (k : nat) (hk : (K <= k)%nat) : x (C * k) = 1.
  Proof.
    induction hk as [|k hk IH]; [exact hxK|].
    exact (adam_cycle_stays_one k (leq_trans hK hk) IH).
  Qed.

  (** From [K] on, each cycle costs at least [2]. *)
  Local Lemma regret_linear (k : nat) (hk : (K <= k)%nat)
    : 2 * INR k - 2 * INR C * INR K ≤ sum_range f (C * k).
  Proof.
    induction hk as [|k hk IH].
    - pose proof (regret_floor K). linarith.
    - rewrite sum_cycle. pose proof (cycle_regret k) as hc. rewrite (at_one k hk) in hc.
      change (INR (S k)) with (1 + INR k). linarith.
  Qed.

  (** After [2CK] cycles the regret is at least one a cycle. *)
  Theorem adam_moment_regret (k : nat) (hk : (C * K + C * K <= k)%nat)
    : INR k ≤ sum_range f (C * k).
  Proof.
    assert (hKk : (K <= k)%nat).
    { refine (leq_trans _ hk). refine (leq_trans _ (leq_add_r _ _)). }
    pose proof (regret_linear k hKk).
    pose proof (INR_le _ _ hk) as h. rewrite INR_add, INR_mul_nat in h. linarith.
  Qed.

  (** Theorem 2: the average regret after [Ck] rounds stays at least
      [1/C]. *)
  Corollary adam_moment_average_regret (k : nat) (hk : (C * K + C * K <= k)%nat)
    : / INR C ≤ sum_range f (C * k) / INR (C * k).
  Proof.
    pose proof (adam_moment_regret k hk) as hR.
    assert (hC : 1 ≤ INR C).
    { destruct C_succ' as [c eC]. rewrite eC. change (1 ≤ 1 + INR c). pose proof (INR_nonneg c). linarith. }
    assert (hk1 : 1 ≤ INR k).
    { pose proof (INR_le _ _ hk) as h. rewrite INR_add, INR_mul_nat in h.
      pose proof (INR_le _ _ hK) as h1. change (INR 1) with (1 + 0) in h1.
      assert (INR C * 1 ≤ INR C * INR K) by (apply Rmult_le_compat_l; linarith). linarith. }
    rewrite INR_mul_nat.
    assert (hCk : 0 < INR C * INR k) by (apply Rmult_lt_0_compat; linarith).
    assert (e : sum_range f (C * k) / (INR C * INR k) - / INR C
                = (sum_range f (C * k) - INR k) * / (INR C * INR k)).
    { cfield_paths. repeat split; apply Rlt_neq; linarith. }
    assert (0 ≤ (sum_range f (C * k) - INR k) * / (INR C * INR k))
      by (apply Rmult_le_pos; [linarith | exact (Rlt_le_incl _ _ (Rinv_pos _ hCk))]).
    linarith.
  Qed.

End AdamMomentRegret.
