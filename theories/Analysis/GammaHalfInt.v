(** The Gamma function at the half-integers. [Γ (n + 1 / 2)] is
    [(2n)! √π / (4ⁿ n!)], from [Γ (1 / 2) = √π] (GammaHalf) and the
    recurrence (GammaRecurrence). Log-convexity at weight [1 / 2]
    (GammaConvex) gives [Γ ((x + y) / 2)² ≤ Γ x Γ y]; at
    [m, m + 1 / 2, m + 1] and at [m + 1 / 2, m + 1, m + 3 / 2] it puts
    [Γ (m + 1 / 2)²] between [(m!)² / (m + 1 / 2)] and [(m!)² / m], a
    squared form of Wendel's inequality. Stirling.v takes the limit.

    Original. The bounds are the usual proof of Wendel's limit
    [Γ (x + 1 / 2) / (√x Γ x) → 1] from log-convexity, written fresh
    at the half-integers.

    Contents:
    1. [Γ] at the half-integers; the closed form
    2. Log-convexity squared; the two bounds

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Field OrderedSquares CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Pow.
From Quince.Analysis Require Import Rpower Sqrt Pi TaylorPoly GammaReal GammaConvex
  GammaRecurrence GammaHalf.
From Quince.Numbers Require Import Linarith.
Local Open Scope hierarchy_scope.

Lemma INR_half_pos `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) : 0 < INR n + / 2.
Proof. pose proof (INR_nonneg n). pose proof (Rinv_pos 2 Rlt_0_2). linarith. Qed.

Section HalfIntegers.

  (** * 1. The half-integers *)

  (** [Γ s] depends on [s] alone, not on the proof that [s > 0]. *)
  Lemma gamma_path `{lem : ExcludedMiddle} `{ua : Univalence}
    (s t : R) (hs : 0 < s) (ht : 0 < t) (e : s = t) : gamma s hs = gamma t ht.
  Proof. destruct e. exact (ap (gamma s) (path_ishprop hs ht)). Qed.

  (** [Γ (n + 1 / 2)]. *)
  Definition gamma_half_int `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) : R := gamma (INR n + / 2) (INR_half_pos n).

  Lemma gamma_half_int_succ `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat)
    : gamma_half_int (S n) = (INR n + / 2) * gamma_half_int n.
  Proof.
    unfold gamma_half_int.
    assert (hs1 : 0 < INR n + / 2 + 1) by (pose proof (INR_half_pos n); linarith).
    refine (gamma_path _ _ _ hs1 _ @ gamma_succ _ _ hs1).
    change (INR (S n)) with (1 + INR n). cring_paths.
  Qed.

  Lemma gamma_half_int_0 `{lem : ExcludedMiddle} `{ua : Univalence} : gamma_half_int 0 = sqrt pi.
  Proof.
    unfold gamma_half_int. refine (gamma_path _ _ _ (Rinv_pos 2 Rlt_0_2) _ @ gamma_half _).
    change (INR 0) with (0 : R). cring_paths.
  Qed.

  Example gamma_three_halves `{lem : ExcludedMiddle} `{ua : Univalence}
    : gamma_half_int 1 = / 2 * sqrt pi.
  Proof.
    rewrite gamma_half_int_succ, gamma_half_int_0. change (INR 0) with (0 : R). cring_paths.
  Qed.

  (** [Γ (n + 1 / 2) 4ⁿ n! = (2n)! √π]. *)
  Lemma gamma_half_int_closed `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat)
    : gamma_half_int n * (pow 4 n * Rfact n) = Rfact (n + n)%nat * sqrt pi.
  Proof.
    induction n as [| n IH].
    - rewrite gamma_half_int_0. change (pow 4 0) with (1 : R).
      change (Rfact (0 + 0)%nat) with (Rfact 0). rewrite Rfact_O. cring_paths.
    - rewrite gamma_half_int_succ. change (S n + S n)%nat with (S (n + S n)).
      rewrite (nat_add_succ_r n n), (Rfact_S (S (n + n))), (Rfact_S (n + n)), (Rfact_S n).
      change (INR (S (S (n + n)))) with (1 + (1 + INR (n + n))).
      change (INR (S (n + n))) with (1 + INR (n + n)).
      change (INR (S n)) with (1 + INR n). rewrite pow_S.
      transitivity ((1 + (1 + INR (n + n))) * (1 + INR (n + n))
                    * (gamma_half_int n * (pow 4 n * Rfact n))).
      { rewrite INR_add. cfield_paths. exact (Rlt_neq _ Rlt_0_2). }
      rewrite IH. cring_paths.
  Qed.

  (** * 2. The bounds *)

  (** Log-convexity at weight [1 / 2], squared. *)
  Lemma gamma_mid_sq `{lem : ExcludedMiddle} `{ua : Univalence}
    (x y : R) (hx : 0 < x) (hy : 0 < y) (hz : 0 < / 2 * x + (1 - / 2) * y)
    : gamma _ hz * gamma _ hz ≤ gamma x hx * gamma y hy.
  Proof.
    pose proof (gamma_log_convex x y (/ 2) hx hy (Rlt_le_incl _ _ (Rinv_pos 2 Rlt_0_2))) as c.
    assert (h1 : / 2 ≤ (1 : R)) by linarith.
    specialize (c h1 hz).
    assert (e : 1 - / 2 = (/ 2 : R)) by (cfield_paths; exact (Rlt_neq _ Rlt_0_2)).
    rewrite (ap (Rpower (gamma y hy)) e) in c.
    refine (Rle_trans _ _ _ (square_le _ _ (Rlt_le_incl _ _ (gamma_pos _ hz)) c) _).
    apply Rle_of_eq.
    refine (_ @ ap011 mult (Rpower_half_sq _ (gamma_pos x hx)) (Rpower_half_sq _ (gamma_pos y hy))).
    cring_paths.
  Qed.

  (** [m Γ (m + 1 / 2)² ≤ (m!)²] for [m = n + 1], from [m] and [m + 1]. *)
  Lemma gamma_half_int_upper `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat)
    : INR (S n) * (gamma_half_int (S n) * gamma_half_int (S n)) ≤ Rfact (S n) * Rfact (S n).
  Proof.
    assert (hx : 0 < INR n + 1) by (pose proof (INR_nonneg n); linarith).
    assert (hy : 0 < INR (S n) + 1) by (pose proof (INR_S_pos n); linarith).
    assert (hz : 0 < / 2 * (INR n + 1) + (1 - / 2) * (INR (S n) + 1))
      by (pose proof (INR_nonneg n); change (INR (S n)) with (1 + INR n); linarith).
    pose proof (gamma_mid_sq _ _ hx hy hz) as c.
    rewrite (gamma_nat_succ n hx), (gamma_nat_succ (S n) hy) in c.
    assert (e : gamma _ hz = gamma_half_int (S n)).
    { unfold gamma_half_int. apply gamma_path. change (INR (S n)) with (1 + INR n).
      cfield_paths. exact (Rlt_neq _ Rlt_0_2). }
    rewrite e in c. rewrite (Rfact_S n) in *.
    refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (INR_S_pos n)) c) _).
    apply Rle_of_eq. cring_paths.
  Qed.

  (** [(m!)² ≤ (m + 1 / 2) Γ (m + 1 / 2)²] for [m = n + 1], from
      [m + 1 / 2] and [m + 3 / 2]. *)
  Lemma gamma_half_int_lower `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat)
    : Rfact (S n) * Rfact (S n)
      ≤ (INR (S n) + / 2) * (gamma_half_int (S n) * gamma_half_int (S n)).
  Proof.
    assert (hz : 0 < / 2 * (INR (S n) + / 2) + (1 - / 2) * (INR (S (S n)) + / 2))
      by (pose proof (INR_half_pos (S n)); pose proof (INR_half_pos (S (S n))); linarith).
    pose proof (gamma_mid_sq _ _ (INR_half_pos (S n)) (INR_half_pos (S (S n))) hz) as c.
    assert (hs : 0 < INR (S n) + 1) by (pose proof (INR_S_pos n); linarith).
    assert (e : gamma _ hz = Rfact (S n)).
    { refine (gamma_path _ _ _ hs _ @ gamma_nat_succ (S n) hs).
      change (INR (S (S n))) with (1 + INR (S n)). cfield_paths. exact (Rlt_neq _ Rlt_0_2). }
    rewrite e in c. change (gamma _ (INR_half_pos (S n))) with (gamma_half_int (S n)) in c.
    change (gamma _ (INR_half_pos (S (S n)))) with (gamma_half_int (S (S n))) in c.
    rewrite (gamma_half_int_succ (S n)) in c.
    refine (Rle_trans _ _ _ c _). apply Rle_of_eq. cring_paths.
  Qed.

End HalfIntegers.
