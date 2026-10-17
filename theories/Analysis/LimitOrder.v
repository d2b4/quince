(** Limits and the order: a limit respects a pointwise inequality
    between two sequences, hence against a constant; the squeeze
    theorem; and the Archimedean limit [/ INR (S n)] tends to zero.

    Original. The statements follow Rocq Stdlib's SeqProp.v and
    Rlimit.v in shape; nothing is copied, the proofs are written
    against Sequences.v and Reals/Archimedean.v.

    Contents:
    1. Limits respect the order
    2. The squeeze theorem
    3. The Archimedean limit

    Layer: Analysis.
    Dependencies: Sequences, Reals Axioms, Ring, Order, Inequalities,
    Abs, Dist, Archimedean, Hierarchy Operations and Notations, HoTT
    Basics, Types, Truncations, Spaces.Nat.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs Dist Archimedean.
From Quince.Analysis Require Import Sequences.
From Stdlib Require Import Setoid Morphisms Ring Field.
Local Open Scope hierarchy_scope.

(** * 1. Limits respect the order *)

Lemma Un_cv_le (u v : nat -> R) (l m : R)
  : Un_cv u l -> Un_cv v m -> (forall n, u n ≤ v n) -> l ≤ m.
Proof.
  intros Hu Hv Huv.
  destruct (Rle_lt_dec l m) as [p | p]. 1: exact p.
  pose proof (Rhalf_pos (l - m) (Rlt_minus_pos m l p)) as He.
  refine (Trunc_rec _ (Hu _ He)). intros [N1 HN1].
  refine (Trunc_rec _ (Hv _ He)). intros [N2 HN2].
  pose proof (fst (Rdist_lt_bounds _ _ _ (HN1 _ (leq_nat_max_l N1 N2)))) as H1.
  pose proof (snd (Rdist_lt_bounds _ _ _ (HN2 _ (leq_nat_max_r N1 N2)))) as H2.
  refine (Empty_rec (Rlt_irrefl _ (Rlt_rewrite_r (Rhalf_mid l m) (Rlt_trans _ _ _ H1 _)))).
  exact (Rle_lt_trans _ _ _ (Huv _) H2).
Qed.

Lemma Un_cv_le_const (u : nat -> R) (l c : R) : Un_cv u l -> (forall n, u n ≤ c) -> l ≤ c.
Proof. intros Hu H. exact (Un_cv_le u (fun _ => c) l c Hu (Un_cv_const c) H). Qed.

Lemma Un_cv_ge_const (u : nat -> R) (l c : R) : Un_cv u l -> (forall n, c ≤ u n) -> c ≤ l.
Proof. intros Hu H. exact (Un_cv_le (fun _ => c) u c l (Un_cv_const c) Hu H). Qed.

(** * 2. The squeeze theorem *)

Lemma Un_cv_squeeze (u v w : nat -> R) (l : R)
  : Un_cv u l -> Un_cv w l -> (forall n, u n ≤ v n) -> (forall n, v n ≤ w n) -> Un_cv v l.
Proof.
  intros Hu Hw Huv Hvw eps Heps.
  refine (Trunc_rec _ (Hu eps Heps)). intros [N1 HN1].
  refine (Trunc_rec _ (Hw eps Heps)). intros [N2 HN2].
  apply tr. exists (nat_max N1 N2). intros n Hn.
  apply Rdist_lt_of_bounds.
  - exact (Rlt_le_trans _ _ _
             (fst (Rdist_lt_bounds _ _ _ (HN1 n (leq_trans (leq_nat_max_l N1 N2) Hn))))
             (Huv n)).
  - exact (Rle_lt_trans _ _ _ (Hvw n)
             (snd (Rdist_lt_bounds _ _ _ (HN2 n (leq_trans (leq_nat_max_r N1 N2) Hn))))).
Qed.

(** * 3. The Archimedean limit *)

Lemma Un_cv_inv_INR : Un_cv (fun n => / INR (S n)) 0.
Proof.
  intros eps Heps.
  refine (Trunc_rec _ (Rinv_INR_lt eps Heps)). intros [N HN].
  apply tr. exists N. intros n Hn.
  refine (Rlt_rewrite_l _ (HN n Hn)).
  exact ((Rdist_0_r _ @ Rabs_pos_eq _ (Rlt_le_incl _ _ (Rinv_pos _ (INR_S_pos n))))^).
Qed.
