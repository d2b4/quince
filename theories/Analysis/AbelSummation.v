(** Summation by parts and Abel's inequality. With [Sₙ] the partial sums
    of [d], [Σ_{j<n} dⱼ wⱼ = Sₙ wₙ + Σ_{j<n} Sⱼ₊₁ (wⱼ - wⱼ₊₁)]. If [w] is
    non-negative and non-increasing and every partial sum of [d] is at
    most [η] in absolute value, then [|Σ_{j<n} dⱼ wⱼ| ≤ η w₀]. So the
    partial sums of [dⱼ wⱼ] are Cauchy whenever those of [d] are and
    [w] is non-increasing in [[0, 1]]. Example: summation by parts for
    one term.

    Original; the statements of Abel's lemma follow Knopp, *Theory and
    Application of Infinite Series*, section 43. Used for the
    deterministic lemma of Derman and Sacks (FormalML QLearn/Dvoretzky,
    [DS_lemma1]), where a convergent series is divided by increasing
    partial products.

    Contents:
    1. Summation by parts
    2. Abel's inequality
    3. Weighted Cauchy sums
    4. Examples

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations RangeSum CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences CauchyComplete AbsoluteSeries.
Local Open Scope hierarchy_scope.

(** * 1. Summation by parts *)

Lemma sum_by_parts `{ua : Univalence} (d w : nat -> R) (n : nat)
  : sum_range (fun j => d j * w j) n
    = sum_range d n * w n + sum_range (fun j => sum_range d (S j) * (w j - w (S j))) n.
Proof.
  induction n as [| n IH].
  - change (0 = 0 * w 0%nat + 0). cring_paths.
  - change (sum_range (fun j => d j * w j) n + d n * w n
            = (sum_range d n + d n) * w (S n)
              + (sum_range (fun j => sum_range d (S j) * (w j - w (S j))) n
                 + (sum_range d n + d n) * (w n - w (S n)))).
    rewrite IH. cring_paths.
Qed.

Lemma sum_range_telescope `{ua : Univalence} (w : nat -> R) (n : nat)
  : sum_range (fun j => w j - w (S j)) n = w 0%nat - w n.
Proof.
  induction n as [| n IH]; [change (0 = w 0%nat - w 0%nat); cring_paths |].
  change (sum_range (fun j => w j - w (S j)) n + (w n - w (S n)) = w 0%nat - w (S n)).
  rewrite IH. cring_paths.
Qed.

(** * 2. Abel's inequality *)

Theorem abel_ineq `{lem : ExcludedMiddle} `{ua : Univalence}
    (d w : nat -> R) (eta : R) (hw0 : forall j, 0 ≤ w j)
  (hw : forall j, w (S j) ≤ w j) (hS : forall i, Rabs (sum_range d i) ≤ eta) (n : nat)
  : Rabs (sum_range (fun j => d j * w j) n) ≤ eta * w 0%nat.
Proof.
  rewrite sum_by_parts. refine (Rle_trans _ _ _ (Rabs_triang _ _) _).
  assert (h1 : Rabs (sum_range d n * w n) ≤ eta * w n).
  { rewrite Rabs_mult, (Rabs_pos_eq _ (hw0 n)). exact (Rmult_le_compat_r _ _ _ (hw0 n) (hS n)). }
  assert (h2 : Rabs (sum_range (fun j => sum_range d (S j) * (w j - w (S j))) n)
               ≤ eta * (w 0%nat - w n)).
  { refine (Rle_trans _ _ _ (Rabs_sum_range_le _ n) _).
    rewrite <- sum_range_telescope, sum_range_mult_l. refine (sum_range_le _ _ n (fun j _ => _)).
    assert (q : 0 ≤ w j - w (S j)) by (pose proof (hw j); linarith).
    rewrite Rabs_mult, (Rabs_pos_eq _ q). exact (Rmult_le_compat_r _ _ _ q (hS (S j))). }
  assert (e : eta * w n + eta * (w 0%nat - w n) = eta * w 0%nat) by cring_paths.
  rewrite <- e. exact (Rplus_le_compat _ _ _ _ h1 h2).
Qed.

(** * 3. Weighted Cauchy sums *)

Section Weighted.

  (** From an index [m] where the partial sums of [d] vary by at most [η],
      those of [d w] vary by at most [η]. *)
  Lemma weighted_tail `{lem : ExcludedMiddle} `{ua : Univalence}
      (d w : nat -> R) (hw0 : forall j, 0 ≤ w j) (hw : forall j, w (S j) ≤ w j)
      (hw1 : forall j, w j ≤ 1) (eta : R) (m : nat)
    (h : forall i, Rabs (sum_range d (i + m) - sum_range d m) ≤ eta) (i : nat)
    : Rdist (sum_range (fun j => d j * w j) (i + m)) (sum_range (fun j => d j * w j) m) ≤ eta.
  Proof.
    unfold Rdist. rewrite sum_range_add_tail.
    assert (e : sum_range (fun j => d j * w j) m + sum_range (fun j => d (j + m)%nat * w (j + m)%nat) i
                - sum_range (fun j => d j * w j) m
                = sum_range (fun j => d (j + m)%nat * w (j + m)%nat) i) by cring_paths.
    rewrite e.
    refine (Rle_trans _ _ _ (abel_ineq (fun j => d (j + m)%nat) (fun j => w (j + m)%nat) eta
                               (fun j => hw0 _) (fun j => hw _) (fun i' => _) i) _).
    - pose proof (h i') as k. rewrite sum_range_add_tail in k.
      assert (e' : sum_range d m + sum_range (fun j => d (j + m)%nat) i' - sum_range d m
                   = sum_range (fun j => d (j + m)%nat) i') by cring_paths.
      rewrite e' in k. exact k.
    - pose proof (h 0%nat) as k. pose proof (Rabs_pos (sum_range d (0 + m) - sum_range d m)).
      pose proof (hw1 m). pose proof (hw0 m).
      refine (Rle_trans _ (eta * 1) _ (Rmult_le_compat_l _ _ _ _ (hw1 m)) _); [linarith |].
      refine (Rle_rewrite_l _ (Rle_refl eta)). cring_paths.
  Qed.

  Theorem weighted_cauchy `{lem : ExcludedMiddle} `{ua : Univalence}
      (d w : nat -> R) (hw0 : forall j, 0 ≤ w j) (hw : forall j, w (S j) ≤ w j)
      (hw1 : forall j, w j ≤ 1) (hd : Cauchy_crit (sum_range d))
      : Cauchy_crit (sum_range (fun j => d j * w j)).
  Proof.
    intros e he. pose proof (Rhalf_pos _ (Rhalf_pos e he)) as he4.
    refine (Trunc_functor (-1) _ (hd _ he4)). intros [N hN]. exists N. intros n m hn hm.
    assert (t : forall k, (N <= k)%nat
                -> Rdist (sum_range (fun j => d j * w j) k) (sum_range (fun j => d j * w j) N) ≤ e / 2 / 2).
    { intros k hk. rewrite <- (nat_add_sub_l_cancel hk).
      refine (weighted_tail d w hw0 hw hw1 _ N (fun i => Rlt_le_incl _ _ (hN (i + N)%nat N (leq_add_l N i) (leq_refl N))) _). }
    refine (Rle_lt_trans _ _ _ (Rdist_tri _ _ (sum_range (fun j => d j * w j) N)) _).
    rewrite (Rdist_sym _ (sum_range (fun j => d j * w j) m)).
    pose proof (t n hn). pose proof (t m hm). pose proof (Rhalf_sum e). pose proof (Rhalf_sum (e / 2)).
    linarith.
  Qed.
End Weighted.

(** * 4. Examples *)

Example sum_by_parts_one `{ua : Univalence} (d w : nat -> R)
  : sum_range (fun j => d j * w j) 1 = d 0%nat * w 1%nat + d 0%nat * (w 0%nat - w 1%nat).
Proof. rewrite sum_by_parts. cbn. cring_paths. Qed.
