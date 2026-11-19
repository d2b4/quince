(** Limits and the order: a limit respects a pointwise inequality
    between two sequences, hence against a constant; the squeeze
    theorem, and a sequence whose squares are bounded by one tending to
    zero tends to zero; the Archimedean limit [/ INR (S n)] tends to
    zero; and an eventually constant sequence converges to its value,
    while a sequence with a positive limit is eventually positive.

    Original. The statements follow Rocq Stdlib's SeqProp.v and
    Rlimit.v in shape; nothing is copied, the proofs are written
    against Sequences.v and Reals/Archimedean.v.

    Contents:
    1. Limits respect the order
    2. The squeeze theorem
    3. The Archimedean limit
    4. Eventually constant and eventually positive sequences

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Dist
  Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitAlgebra.
Local Open Scope hierarchy_scope.

(** * 1. Limits respect the order *)

Lemma Un_cv_le `{lem : ExcludedMiddle} `{ua : Univalence} (u v : nat -> R) (l m : R)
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

Lemma Un_cv_le_const `{lem : ExcludedMiddle} `{ua : Univalence}
  (u : nat -> R) (l c : R) : Un_cv u l -> (forall n, u n ≤ c) -> l ≤ c.
Proof. intros Hu H. exact (Un_cv_le u (fun _ => c) l c Hu (Un_cv_const c) H). Qed.

Lemma Un_cv_ge_const `{lem : ExcludedMiddle} `{ua : Univalence}
  (u : nat -> R) (l c : R) : Un_cv u l -> (forall n, c ≤ u n) -> c ≤ l.
Proof. intros Hu H. exact (Un_cv_le (fun _ => c) u c l (Un_cv_const c) Hu H). Qed.

(** * 2. The squeeze theorem *)

Lemma Un_cv_squeeze `{lem : ExcludedMiddle} `{ua : Univalence} (u v w : nat -> R) (l : R)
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

(** A sequence whose squares are bounded by one tending to 0 tends to 0. *)
Lemma sq_le_cv_zero `{lem : ExcludedMiddle} `{ua : Univalence}
  (u v : nat -> R) (h : forall k, u k * u k ≤ v k) (hv : Un_cv v 0)
  : Un_cv u 0.
Proof.
  intros eps heps. refine (Trunc_functor (-1) _ (hv (eps * eps) (Rmult_lt_0_compat _ _ heps heps))).
  intros [N hN]. exists N. intros k hk. rewrite Rdist_0_r.
  pose proof (hN k hk) as b. rewrite Rdist_0_r in b.
  pose proof (Rle_lt_trans _ _ _ (Rle_trans _ _ _ (h k) (Rle_abs (v k))) b) as b'.
  destruct (Rle_lt_dec eps (Rabs (u k))) as [c | c]; [| exact c].
  assert (e : Rabs (u k) * Rabs (u k) = u k * u k).
  { rewrite <- Rabs_mult. exact (Rabs_pos_eq _ (Rle_0_sqr (u k))). }
  pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ heps) c) as c1.
  pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos (u k)) c) as c2.
  rewrite e in c2. destruct (Rlt_not_le _ _ b' (Rle_trans _ _ _ c1 c2)).
Qed.

(** * 3. The Archimedean limit *)

Lemma Un_cv_inv_INR `{lem : ExcludedMiddle} `{ua : Univalence} : Un_cv (fun n => / INR (S n)) 0.
Proof.
  intros eps Heps.
  refine (Trunc_rec _ (Rinv_INR_lt eps Heps)). intros [N HN].
  apply tr. exists N. intros n Hn.
  refine (Rlt_rewrite_l _ (HN n Hn)).
  exact ((Rdist_0_r _ @ Rabs_pos_eq _ (Rlt_le_incl _ _ (Rinv_pos _ (INR_S_pos n))))^).
Qed.

Lemma Un_cv_inv_INR_mult `{lem : ExcludedMiddle} `{ua : Univalence}
  (c : R) : Un_cv (fun n => / INR (S n) * c) 0.
Proof.
  pose proof (CV_mult _ _ _ _ Un_cv_inv_INR (Un_cv_const c)) as t.
  assert (q : 0 * c = 0) by cring_paths.
  rewrite q in t. exact t.
Qed.

(** * 4. Eventually constant and eventually positive sequences *)

Lemma cv_eventually `{lem : ExcludedMiddle} `{ua : Univalence} (u : nat -> R) (l : R)
  (h : merely {N : nat & forall n, (N <= n)%nat -> u n = l})
  : Un_cv u l.
Proof.
  intros eps he. strip_truncations. destruct h as [N h]. apply tr. exists N. intros n hn.
  rewrite (h n hn). exact (Rlt_rewrite_l (Rdist_eq l)^ he).
Qed.

(** A sequence with a positive limit is eventually positive. *)
Lemma cv_eventually_pos `{lem : ExcludedMiddle} `{ua : Univalence}
  (u : nat -> R) (l : R) (c : Un_cv u l) (hl : 0 < l)
  : merely {N : nat & forall n, (N <= n)%nat -> 0 < u n}.
Proof.
  pose proof (c l hl) as h. strip_truncations. destruct h as [N h]. apply tr. exists N.
  intros n hn. pose proof (h n hn) as k. unfold Rdist in k.
  pose proof (Rabs_opp_le (u n - l)). linarith.
Qed.
