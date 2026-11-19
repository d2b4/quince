(** Jensen's inequality for finite convex combinations. For a convex
    subset [C] of the reals, a function [f] convex on [C], points
    [x 0, ..., x n] of [C] and non-negative weights [w 0, ..., w n]
    summing to [1],
    [f (Σ w i * x i) ≤ Σ w i * f (x i)]. The proof is by induction on
    [n]: the last weight is split off and the others rescaled by their
    sum, as in Optimization/ConvexSet's [convex_combination]. For the
    square it gives [(Σ w i * x i)² ≤ Σ w i * (x i)²], and for the
    absolute value [|Σ w i * x i| ≤ Σ w i * |x i|].

    Original; Boyd and Vandenberghe, *Convex Optimization*, section
    3.1.8 (Jensen's inequality), for the statement.

    Contents:
    1. Jensen's inequality
    2. Corollaries

    Layer: Optimization.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Universes.TruncType Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Sum.
From Quince.Algebra Require Import Module Convex.
From Quince.Analysis Require Import ConvexSet ConvexFunction.

Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. Jensen's inequality *)

Theorem jensen (C : R -> HProp) (hC : IsConvex R C) (f : R -> R) (hf : IsConvexOn C f)
  (n : nat) (w x : nat -> R) (hw : forall i, 0 ≤ w i) (s1 : sum_f_R0 w n = 1)
  (hx : forall i, (i <= n)%nat -> C (x i))
  : f (sum_f_R0 (fun i => w i * x i) n) ≤ sum_f_R0 (fun i => w i * f (x i)) n.
Proof.
  revert w hw s1 hx. induction n as [| n IH]; intros w hw s1 hx.
  - change (f (0 + w 0%nat * x 0%nat) ≤ 0 + w 0%nat * f (x 0%nat)).
    rewrite ((Rplus_0_l _)^ @ s1). right.
    exact (ap f (Rplus_0_l _ @ Rmult_1_l _) @ (Rplus_0_l _ @ Rmult_1_l _)^).
  - pose (s := sum_f_R0 w n). change (s + w (S n) = 1) in s1.
    assert (t1 : w (S n) = 1 - s) by (rewrite <- s1; cring_paths).
    change (f (sum_f_R0 (fun i => w i * x i) n + w (S n) * x (S n))
            ≤ sum_f_R0 (fun i => w i * f (x i)) n + w (S n) * f (x (S n))).
    rewrite t1. destruct (cond_pos_sum w n hw) as [pos | z].
    + pose (v := fun i => / s * w i).
      assert (hv : forall i, 0 ≤ v i)
        by exact (fun i => Rmult_le_pos _ _ (Rlt_le_incl _ _ (Rinv_pos _ pos)) (hw i)).
      pose proof (sum_rescale_one w n pos) as v1.
      assert (y : C (sum_f_R0 (fun i => v i * x i) n))
        by exact (convex_combination C hC n v x hv v1 (fun i p => hx i (leq_succ_r p))).
      rewrite (sum_rescale w x n s (Rlt_neq _ pos)),
        (sum_rescale w (fun i => f (x i)) n s (Rlt_neq _ pos)).
      assert (s_le : s ≤ 1) by exact (Rle_rewrite_r s1 (Rle_plus_nonneg _ _ (hw (S n)))).
      refine (Rle_trans _ _ _ (hf _ _ s y (hx (S n) (leq_refl _)) (Rlt_le_incl _ _ pos) s_le) _).
      refine (Rplus_le_compat_r _ _ _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ pos) _)).
      exact (IH v hv v1 (fun i p => hx i (leq_succ_r p))).
    + rewrite (sum_zero_weights w x hw n z^), (sum_zero_weights w (fun i => f (x i)) hw n z^).
      assert (e1 : 1 - s = 1) by (unfold s; rewrite <- z; cring_paths). rewrite e1. right.
      exact (ap f (Rplus_0_l _ @ Rmult_1_l _) @ (Rplus_0_l _ @ Rmult_1_l _)^).
Qed.

(** * 2. Corollaries *)

Corollary jensen_square (n : nat) (w x : nat -> R) (hw : forall i, 0 ≤ w i)
  (s1 : sum_f_R0 w n = 1)
  : (sum_f_R0 (fun i => w i * x i) n) * (sum_f_R0 (fun i => w i * x i) n)
    ≤ sum_f_R0 (fun i => w i * (x i * x i)) n.
Proof. exact (jensen ⊤ (convex_top R) _ convex_square n w x hw s1 (fun _ _ => tt)). Qed.

Corollary jensen_abs (n : nat) (w x : nat -> R) (hw : forall i, 0 ≤ w i)
  (s1 : sum_f_R0 w n = 1)
  : Rabs (sum_f_R0 (fun i => w i * x i) n) ≤ sum_f_R0 (fun i => w i * Rabs (x i)) n.
Proof. exact (jensen ⊤ (convex_top R) _ convex_abs n w x hw s1 (fun _ _ => tt)). Qed.

End Classical.
