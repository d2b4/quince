(** The cut-off intervals of the open unit interval. The intervals
    [[uend n, 1 - uend n)], with [uend n = 1/(n+3)], increase, and every
    [0 < x < 1] lies in all of them from some [n] on ([unit_around]).
    So a function [g] cut to them ([piece_unit]) increases, when [g] is
    non-negative on [0 < x < 1], to [g] cut to that interval
    ([unit_cut], [piece_unit_inc], [piece_unit_cv]). Probability/
    DensityUnitInterval integrates these cuts.

    Original; the unit-interval companion of DensityHalfLine's cuts.

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitOrder.
From Quince.Measure Require Import IndicatorReal LebesgueIntervals LebesgueRiemann.

Local Open Scope hierarchy_scope.

Section UnitIntervalCuts.


  (** The cuts are [[uend n, 1 - uend n)], with [uend n = 1/(n+3)]. *)
  Definition uend `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) : R := / INR (S (S (S n))).

  Example uend_zero `{lem : ExcludedMiddle} `{ua : Univalence} : uend 0 = / INR 3 := idpath.

  Lemma uend_pos `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) : 0 < uend n.
  Proof. exact (Rinv_pos _ (INR_S_pos _)). Qed.

  Lemma uend_lt_half `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) : uend n < / 2.
  Proof.
    unfold uend. apply (Rinv_lt_contravar 2 _ Rlt_0_2). pose proof (INR_nonneg n). cbn [INR].
    linarith.
  Qed.

  Lemma uend_anti `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) : uend (S n) ≤ uend n.
  Proof. exact (Rinv_le_contravar _ _ (INR_S_pos _) (INR_le _ _ (leq_succ_r (leq_refl _)))). Qed.

  Lemma uend_le_hi `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) : uend n ≤ 1 - uend n.
  Proof. pose proof (uend_lt_half n). linarith. Qed.

  (** Every [0 < x < 1] lies in all cuts from some [N] on. *)
  Lemma unit_around `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) (h0 : 0 < x) (h1 : x < 1)
    : merely {N : nat & forall n, leq N n -> (uend n ≤ x) * (x < 1 - uend n)}.
  Proof.
    assert (h1' : 0 < 1 - x) by linarith.
    pose proof (archimedes_inv x h0) as a. pose proof (archimedes_inv (1 - x) h1') as b.
    strip_truncations. destruct a as [N1 k1], b as [N2 k2].
    refine (tr (N1 + N2; fun n p => _))%nat.
    assert (le_end : forall M, leq M n -> uend n ≤ / INR (S M)).
    { intros M q. apply (Rinv_le_contravar _ _ (INR_S_pos M)). apply INR_le.
      exact (leq_trans (leq_succ q) (leq_succ_r (leq_succ_r (leq_refl _)))). }
    pose proof (le_end N1 (leq_trans (leq_add_r N1 N2) p)).
    pose proof (le_end N2 (leq_trans (leq_add_l N2 N1) p)).
    split; linarith.
  Qed.

  (** [g] cut to the open interval [0 < x < 1]. *)
  Definition unit_open (x : R) : HProp := Build_HProp ((0 < x) * (x < 1)).

  Example unit_open_at (x : R) : unit_open x = Build_HProp ((0 < x) * (x < 1)) := idpath.

  Definition unit_cut `{lem : ExcludedMiddle} (g : R -> R) (x : R) : R := rind unit_open x * g x.

  Example unit_cut_at `{lem : ExcludedMiddle}
      (g : R -> R) (x : R) : unit_cut g x = rind unit_open x * g x := idpath.

  Lemma unit_cut_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : R -> R) (hn : forall x, 0 < x -> x < 1 -> 0 ≤ g x) (x : R) : 0 ≤ unit_cut g x.
  Proof.
    unfold unit_cut. destruct (LEM (unit_open x) _) as [[p q] | p].
    - rewrite (rind_in _ x (p, q)), Rmult_1_l. exact (hn x p q).
    - rewrite (rind_out _ x p). assert (e : 0 * g x = 0) by cring_paths. rewrite e.
      exact (Rle_refl 0).
  Qed.

  Definition piece_unit `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : R -> R) (n : nat) : R -> R := piece g (uend n) (1 - uend n).

  Example piece_unit_at `{lem : ExcludedMiddle} `{ua : Univalence} (g : R -> R) (n : nat) (x : R)
    : piece_unit g n x = rind (ico (uend n) (1 - uend n)) x * g x := idpath.

  Lemma ico_unit `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (x : R) (p : ico (uend n) (1 - uend n) x) : unit_open x.
  Proof.
    destruct p as [l u]. pose proof (uend_pos n). split; linarith.
  Qed.

  Lemma piece_unit_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : R -> R) (hn : forall x, 0 < x -> x < 1 -> 0 ≤ g x)
      (n : nat) (x : R) : 0 ≤ (piece_unit g) n x.
  Proof.
    unfold piece_unit, piece. destruct (LEM (ico (uend n) (1 - uend n) x) _) as [p | p].
    - rewrite (rind_in _ x p), Rmult_1_l. destruct (ico_unit n x p) as [p0 p1].
      exact (hn x p0 p1).
    - rewrite (rind_out _ x p). assert (e : 0 * g x = 0) by cring_paths. rewrite e.
      exact (Rle_refl 0).
  Qed.

  Lemma piece_unit_inc `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : R -> R) (hn : forall x, 0 < x -> x < 1 -> 0 ≤ g x)
      (n : nat) (x : R) : piece_unit g n x ≤ (piece_unit g) (S n) x.
  Proof.
    pose proof (uend_anti n).
    destruct (LEM (ico (uend n) (1 - uend n) x) _) as [[l u] | no].
    - assert (l1 : uend (S n) ≤ x) by linarith. assert (l2 : x < 1 - uend (S n)) by linarith.
      unfold piece_unit, piece.
      rewrite (rind_in _ x (l, u)), (rind_in (ico (uend (S n)) (1 - uend (S n))) x (l1, l2)).
      exact (Rle_refl _).
    - refine (Rle_trans _ _ _ _ (piece_unit_nonneg g hn (S n) x)). unfold piece_unit, piece.
      rewrite (rind_out _ x no). assert (e : 0 * g x = 0) by cring_paths. rewrite e.
      exact (Rle_refl 0).
  Qed.

  Lemma piece_unit_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : R -> R) (x : R) : Un_cv (fun n => (piece_unit g) n x) (unit_cut g x).
  Proof.
    apply cv_eventually. unfold piece_unit, piece, unit_cut.
    destruct (LEM (unit_open x) _) as [[p q] | no].
    - pose proof (unit_around x p q) as a. strip_truncations. destruct a as [N hN].
      refine (tr (N; fun n r => _)).
      rewrite (rind_in _ x (hN n r)), (rind_in unit_open x (p, q)). reflexivity.
    - refine (tr (0%nat; fun n _ => _)).
      assert (out : ico (uend n) (1 - uend n) x -> Empty) by (intro p; exact (no (ico_unit n x p))).
      rewrite (rind_out _ x out), (rind_out unit_open x no). reflexivity.
  Qed.


End UnitIntervalCuts.
