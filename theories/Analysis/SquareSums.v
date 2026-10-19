(** Squares and finite sums of reals, for the strong law of large
    numbers. Every [n] is [K² + d] with [d ≤ 2K], so lies between
    consecutive squares. A finite sum splits at any index; its absolute
    value is at most the sum of the absolute values; a sum of
    non-negative terms grows with its length; a sum of terms at most [B]
    is at most [n B]. The finite Cauchy-Schwarz bound
    [(Σ_{i < m} aᵢ)² ≤ m Σ_{i < m} aᵢ²] follows by induction from
    [2 b aᵢ ≤ aᵢ² + b²]. [INR] carries products and sums of naturals to
    products and sums of reals.

    Original.

    Layer: Analysis.
    Dependencies: Numbers Linarith; Reals Axioms, Ring, Order,
    Inequalities, Abs, AbsTriangle; Hierarchy Operations, Notations,
    Orders, Monoid, Ring, OrderedRing, RangeSum; HoTT Basics, Types,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring OrderedRing RangeSum.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

#[local] Instance issemiring_R : IsSemiRing R := issemiring_isring.

Lemma INR_mul_nat (n m : nat) : INR (n * m) = INR n * INR m.
Proof. rewrite !INR_of_nat. exact (of_nat_mul n m). Qed.

Lemma INR_add_nat (n m : nat) : INR (n + m) = INR n + INR m.
Proof. rewrite !INR_of_nat. exact (of_nat_add n m). Qed.

Lemma square_decomposition (n : nat)
  : {K : nat & {d : nat & prod (n = K * K + d)%nat (d <= K + K)%nat}}.
Proof.
  induction n as [| n [K [d [e h]]]].
  - exact (0%nat; (0%nat; (idpath, leq_refl 0))).
  - destruct (equiv_leq_lt_or_eq h) as [l | q].
    + exists K, (S d). split; [| exact l]. rewrite e. exact (nat_add_succ_r _ _)^.
    + (* [d = 2K], so [n + 1 = (K + 1)²] *)
      exists (S K), 0%nat. split; [| exact (leq_zero_l _)].
      rewrite e, q, nat_add_zero_r.
      change ((K * K + (K + K)).+1 = (K + K * K.+1).+1)%nat. apply ap.
      rewrite nat_mul_succ_r, (nat_add_comm (K * K) K), nat_add_assoc.
      rewrite (nat_add_comm (K * K + K) K), (nat_add_comm (K * K) K). reflexivity.
Qed.

Lemma sum_range_split (g : nat -> R) (a d : nat)
  : sum_range g (a + d) = sum_range g a + sum_range (fun i => g (a + i)%nat) d.
Proof.
  induction d as [| d IH].
  - rewrite nat_add_zero_r. change (sum_range g a = sum_range g a + 0). ring_paths.
  - rewrite nat_add_succ_r.
    change (sum_range g (a + d) + g (a + d)%nat
            = sum_range g a + (sum_range (fun i => g (a + i)%nat) d + g (a + d)%nat)).
    rewrite IH. ring_paths.
Qed.

Lemma Rabs_sum_range_le (g : nat -> R) (n : nat)
  : Rabs (sum_range g n) ≤ sum_range (fun i => Rabs (g i)) n.
Proof.
  induction n as [| n IH].
  - change (Rabs 0 ≤ 0). rewrite Rabs_R0. exact (Rle_refl 0).
  - change (Rabs (sum_range g n + g n) ≤ sum_range (fun i => Rabs (g i)) n + Rabs (g n)).
    pose proof (Rabs_triang (sum_range g n) (g n)). linarith.
Qed.

Lemma sum_range_le_leq (g : nat -> R) (hg : forall i, 0 ≤ g i) (d n : nat) (hd : (d <= n)%nat)
  : sum_range g d ≤ sum_range g n.
Proof.
  induction hd as [| n hd IH].
  - exact (Rle_refl _).
  - change (sum_range g d ≤ sum_range g n + g n). pose proof (hg n). linarith.
Qed.

Lemma cross_le (a : nat -> R) (b : R) (m : nat)
  : 2 * b * sum_range a m ≤ sum_range (fun i => a i * a i) m + INR m * (b * b).
Proof.
  induction m as [| m IH].
  - change (2 * b * 0 ≤ 0 + 0 * (b * b)).
    assert (z : 2 * b * 0 = 0 + 0 * (b * b)) by ring_paths. rewrite z. exact (Rle_refl _).
  - change (2 * b * (sum_range a m + a m)
            ≤ sum_range (fun i => a i * a i) m + a m * a m + (1 + INR m) * (b * b)).
    (* [2 b aₘ ≤ aₘ² + b²], as [(aₘ - b)² ≥ 0] *)
    pose proof (Rle_0_sqr (a m - b)) as s.
    assert (e : (a m - b) * (a m - b) = a m * a m + b * b - 2 * b * a m) by ring_paths.
    rewrite e in s.
    assert (e1 : 2 * b * (sum_range a m + a m) = 2 * b * sum_range a m + 2 * b * a m)
      by ring_paths.
    assert (e3 : (1 + INR m) * (b * b) = b * b + INR m * (b * b)) by ring_paths.
    rewrite e1, e3. linarith.
Qed.

Lemma sum_square_le (a : nat -> R) (m : nat)
  : sum_range a m * sum_range a m ≤ INR m * sum_range (fun i => a i * a i) m.
Proof.
  induction m as [| m IH].
  - change (0 * 0 ≤ 0 * 0). exact (Rle_refl _).
  - change ((sum_range a m + a m) * (sum_range a m + a m)
            ≤ (1 + INR m) * (sum_range (fun i => a i * a i) m + a m * a m)).
    pose proof (cross_le a (a m) m) as c.
    assert (e1 : (sum_range a m + a m) * (sum_range a m + a m)
                 = sum_range a m * sum_range a m + 2 * a m * sum_range a m + a m * a m)
      by ring_paths.
    assert (e2 : (1 + INR m) * (sum_range (fun i => a i * a i) m + a m * a m)
                 = INR m * sum_range (fun i => a i * a i) m
                   + (sum_range (fun i => a i * a i) m + INR m * (a m * a m)) + a m * a m)
      by ring_paths.
    rewrite e1, e2. linarith.
Qed.

Lemma sum_range_le_const (v : nat -> R) (B : R) (h : forall i, v i ≤ B) (n : nat)
  : sum_range v n ≤ INR n * B.
Proof.
  induction n as [| n IH].
  - change (0 ≤ 0 * B). assert (z : 0 * B = 0) by ring_paths. rewrite z. exact (Rle_refl 0).
  - change (sum_range v n + v n ≤ (1 + INR n) * B).
    assert (e : (1 + INR n) * B = INR n * B + B) by ring_paths. rewrite e.
    pose proof (h n). linarith.
Qed.

(** [a p ≤ b] with [a > 0] bounds [p] by [b / a]. *)
Lemma le_mul_inv (a p b : R) (pa : 0 < a) (h : a * p ≤ b) : p ≤ b * / a.
Proof.
  assert (e : p = a * p * / a) by (field_paths; exact (Rlt_Req_neq' _ pa)).
  rewrite e. exact (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ pa)) h).
Qed.
