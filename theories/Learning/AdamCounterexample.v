(** Adam does not converge, Theorem 1 of Reddi, Kale and Kumar: on
    [[-1, 1]] against the linear losses [C x, -x, -x] repeated, [C > 2],
    Adam with [β₁ = 0], [β₂ = 1/(1 + C²)] and steps [α/√t],
    [α < √(1 - β₂)], loses at least [2C - 4] against [-1] in each cycle
    of three rounds ([adam_regret]), [-1] is the best fixed point over
    whole cycles ([adam_comparator]), and the average regret after [3c]
    rounds is at least [(2C - 4)/3 > 0] ([adam_average_regret],
    [adam_average_regret_pos]).

    The losses enter through their gradients [g], any sequence with the
    source's pattern, and the regret of round [t] against [u] is
    [g_t x_t - g_t u]. The iterates are [Learning/AdamStep]'s, from
    [x = 1]; [Learning/AdamCycle] gives [x_{3c} = 1]. Theorem 1's
    [R_T/T ↛ 0] is given along [T = 3c]. The appendix's last display
    (p. 11) writes [f_{3t+2}(x_{3t+2})] twice; the second is
    [f_{3t+3}(x_{3t+3})].

    Original, following Reddi, Kale and Kumar, *On the Convergence of
    Adam and Beyond*, ICLR 2018, arXiv 1904.09237v1, section 3 and
    Theorem 1 (p. 4), and the end of the proof in Appendix A (p. 11).

    Contents:
    1. Sums over cycles
    2. The regret

    Layer: Learning.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations RangeSum CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Archimedean Clamp.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sqrt.
From Quince.Learning Require Import AdamStep AdamCycle.

Local Open Scope hierarchy_scope.

Section AdamCounterexample.
  Context `{lem : ExcludedMiddle} `{ua : Univalence}
    (C alpha : R) (hC : 2 < C) (ha : 0 < alpha)
    (ha' : alpha < sqrt (1 - / (1 + C * C))) (g : nat -> R)
    (hg : forall c, prod (g (3 * c)%nat = C)
                         (prod (g (S (3 * c)) = -1) (g (S (S (3 * c))) = -1))).

  Local Notation adam_x := (adam_x C alpha g).

  (** * 1. Sums over cycles *)

  (** Every iterate after the first is a projection, so at most [1]. *)
  Local Lemma adam_x_le_one (t : nat) : adam_x t ≤ 1.
  Proof.
    destruct t as [|t].
    - exact (Rle_refl _).
    - apply clamp_hi. pose proof Rlt_0_1. linarith.
  Qed.

  (** A sum over [3(c + 1)] rounds splits off the last cycle. *)
  Local Lemma sum_cycle (f : nat -> R) (c : nat)
    : sum_range f (3 * S c)%nat
      = sum_range f (3 * c)%nat + (f (3 * c)%nat + f (S (3 * c)) + f (S (S (3 * c)))).
  Proof.
    rewrite three_mul_succ, !sum_range_succ. cring_paths.
  Qed.

  (** * 2. The regret *)

  (** [-1] is the best fixed point over whole cycles: each costs
      [(C - 2) u ≥ -(C - 2)] at [u]. *)
  Lemma adam_comparator (c : nat) (u : R) (hu : -1 ≤ u) (hu' : u ≤ 1)
    : sum_range (fun t => g t * (-1)) (3 * c)%nat ≤ sum_range (fun t => g t * u) (3 * c)%nat.
  Proof.
    induction c as [|c IH].
    - exact (Rle_refl _).
    - rewrite !sum_cycle. destruct (hg c) as [g0 [g1 g2]]. rewrite g0, g1, g2.
      assert (0 ≤ (C - 2) * (u + 1)) by (apply Rmult_le_pos; linarith).
      linarith.
  Qed.

  (** Each cycle costs at least [2C - 4] against [-1]. *)
  Theorem adam_regret (c : nat)
    : (2 * C - 4) * INR c ≤ sum_range (fun t => g t * adam_x t - g t * (-1)) (3 * c)%nat.
  Proof.
    induction c as [|c IH].
    - change ((2 * C - 4) * 0 ≤ 0).
      refine (Rle_rewrite_l (x := 0) _ (Rle_refl _)). cring_paths.
    - rewrite sum_cycle. destruct (hg c) as [g0 [g1 g2]]. rewrite g0, g1, g2.
      rewrite (fst (adam_cycle C alpha hC ha ha' g hg c)).
      pose proof (adam_x_le_one (S (3 * c))). pose proof (adam_x_le_one (S (S (3 * c)))).
      change (INR (S c)) with (1 + INR c).
      linarith.
  Qed.

  (** Theorem 1: the average regret after [3c] rounds is at least
      [(2C - 4)/3], which is positive. *)
  Corollary adam_average_regret (c : nat) (hc : c <> 0%nat)
    : (2 * C - 4) / 3
      ≤ sum_range (fun t => g t * adam_x t - g t * (-1)) (3 * c)%nat / INR (3 * c)%nat.
  Proof.
    pose proof (adam_regret c) as hR.
    set (S := sum_range (fun t : nat => g t * adam_x t - g t * -1) (3 * c)) in *.
    assert (hn : 0 < INR c).
    { destruct c as [|c]; [destruct (hc idpath)|]. pose proof (INR_nonneg c).
      change (0 < 1 + INR c). pose proof Rlt_0_1. linarith. }
    rewrite INR_mul_nat. change (INR 3) with (1 + (1 + (1 + 0))).
    assert (h3 : 0 < (1 + (1 + (1 + 0))) * INR c).
    { apply Rmult_lt_0_compat; [pose proof Rlt_0_1; linarith | exact hn]. }
    assert (e : S / ((1 + (1 + (1 + 0))) * INR c) - (2 * C - 4) / 3
                = (S - (2 * C - 4) * INR c) * / ((1 + (1 + (1 + 0))) * INR c)).
    { cfield_paths. pose proof Rlt_0_1.
      refine (_, (_, _)); apply Rlt_neq; [linarith | exact hn | linarith]. }
    assert (0 ≤ (S - (2 * C - 4) * INR c) * / ((1 + (1 + (1 + 0))) * INR c)).
    { apply Rmult_le_pos; [linarith | exact (Rlt_le_incl _ _ (Rinv_pos _ h3))]. }
    linarith.
  Qed.

  (** The bound is positive: the average regret does not tend to [0]. *)
  Corollary adam_average_regret_pos : 0 < (2 * C - 4) / 3.
  Proof.
    apply Rmult_lt_0_compat; [linarith | apply Rinv_pos; pose proof Rlt_0_1; linarith].
  Qed.

End AdamCounterexample.
