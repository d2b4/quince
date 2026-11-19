(** Limits and Cauchy sequences of complex numbers, measured by the
    modulus. A sequence converges to [l] exactly when its real and
    imaginary parts converge to those of [l], and it is Cauchy exactly
    when both parts are; so a Cauchy sequence of complex numbers
    converges, to the point whose parts are the limits that
    CauchyComplete gives the parts. Limits are unique. No choice or
    excluded middle is used.

    Original. Convergence as in M. Beck, G. Marchesi, D. Pixton and
    L. Sabalka, A First Course in Complex Analysis, edition 1.6 (2025),
    Definition 7.1.1 (p. 101); the Cauchy criterion and the names
    follow CauchyComplete and Sequences.

    Contents:
    1. Convergence, through the parts
    2. Cauchy sequences, through the parts
    3. Completeness

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences CauchyComplete Complex ComplexModulus.
Local Open Scope hierarchy_scope.

(** * 1. Convergence, through the parts *)

Definition C_cv `{lem : ExcludedMiddle} `{ua : Univalence} (u : nat -> C) (l : C) : Type
  := forall eps : R, 0 < eps
     -> merely {N : nat & forall n : nat, (N <= n)%nat -> Cmod (u n - l) < eps}.

Global Instance ishprop_C_cv `{lem : ExcludedMiddle} `{ua : Univalence}
  `{Funext} (u : nat -> C) (l : C) : IsHProp (C_cv u l).
Proof. unfold C_cv. exact _. Qed.

Example C_cv_const `{lem : ExcludedMiddle} `{ua : Univalence} (c : C) : C_cv (fun _ => c) c.
Proof.
  intros eps he. apply tr. exists 0%nat. intros n _.
  refine (Rle_lt_trans _ _ _ _ he). right.
  refine (ap Cmod (path_C _ 0 _ _) @ Cmod_0); cbn; cring_paths.
Qed.

Lemma C_cv_Re `{lem : ExcludedMiddle} `{ua : Univalence}
  (u : nat -> C) (l : C) (h : C_cv u l) : Un_cv (fun n => Re (u n)) (Re l).
Proof.
  intros eps he. refine (Trunc_functor (-1) _ (h eps he)). intros [N hN].
  exists N. intros n hn. exact (Rle_lt_trans _ _ _ (Rabs_Re_le (u n - l)) (hN n hn)).
Qed.

Lemma C_cv_Im `{lem : ExcludedMiddle} `{ua : Univalence}
  (u : nat -> C) (l : C) (h : C_cv u l) : Un_cv (fun n => Im (u n)) (Im l).
Proof.
  intros eps he. refine (Trunc_functor (-1) _ (h eps he)). intros [N hN].
  exists N. intros n hn. exact (Rle_lt_trans _ _ _ (Rabs_Im_le (u n - l)) (hN n hn)).
Qed.

(** Each part within [eps / 2] puts the point within [eps], by
    [Cmod_le_parts]. *)
Lemma C_cv_of_parts `{lem : ExcludedMiddle} `{ua : Univalence} (u : nat -> C) (l : C)
  (hre : Un_cv (fun n => Re (u n)) (Re l)) (him : Un_cv (fun n => Im (u n)) (Im l))
  : C_cv u l.
Proof.
  intros eps he. pose proof (Rhalf_pos eps he) as h2.
  pose proof (hre _ h2) as a. pose proof (him _ h2) as b. strip_truncations.
  destruct a as [N1 h1], b as [N2 h3]. apply tr. exists (nat_max N1 N2). intros n hn.
  pose proof (h1 n (leq_trans (leq_nat_max_l N1 N2) hn)) as k1.
  pose proof (h3 n (leq_trans (leq_nat_max_r N1 N2) hn)) as k2.
  pose proof (Cmod_le_parts (u n - l)) as k. pose proof (Rhalf_sum eps) as s.
  assert (s' : eps / 2 + eps / 2 ≤ eps) by (right; exact s).
  change (Rdist (Re (u n)) (Re l)) with (Rabs (Re (u n - l))) in k1.
  change (Rdist (Im (u n)) (Im l)) with (Rabs (Im (u n - l))) in k2.
  linarith.
Qed.

Theorem C_cv_unique `{lem : ExcludedMiddle} `{ua : Univalence}
  (u : nat -> C) (l1 l2 : C) (h1 : C_cv u l1) (h2 : C_cv u l2) : l1 = l2.
Proof.
  apply path_C.
  - exact (UL_sequence _ _ _ (C_cv_Re u l1 h1) (C_cv_Re u l2 h2)).
  - exact (UL_sequence _ _ _ (C_cv_Im u l1 h1) (C_cv_Im u l2 h2)).
Qed.

(** * 2. Cauchy sequences, through the parts *)

Definition C_Cauchy_crit `{lem : ExcludedMiddle} `{ua : Univalence} (u : nat -> C) : Type
  := forall eps : R, 0 < eps
     -> merely {N : nat & forall n m : nat, (N <= n)%nat -> (N <= m)%nat
                          -> Cmod (u n - u m) < eps}.

Example C_Cauchy_crit_const `{lem : ExcludedMiddle} `{ua : Univalence}
  (c : C) : C_Cauchy_crit (fun _ => c).
Proof.
  intros eps he. apply tr. exists 0%nat. intros n m _ _.
  refine (Rle_lt_trans _ _ _ _ he). right.
  refine (ap Cmod (path_C _ 0 _ _) @ Cmod_0); cbn; cring_paths.
Qed.

Lemma C_Cauchy_Re `{lem : ExcludedMiddle} `{ua : Univalence}
  (u : nat -> C) (h : C_Cauchy_crit u) : Cauchy_crit (fun n => Re (u n)).
Proof.
  intros eps he. refine (Trunc_functor (-1) _ (h eps he)). intros [N hN].
  exists N. intros n m hn hm. exact (Rle_lt_trans _ _ _ (Rabs_Re_le (u n - u m)) (hN n m hn hm)).
Qed.

Lemma C_Cauchy_Im `{lem : ExcludedMiddle} `{ua : Univalence}
  (u : nat -> C) (h : C_Cauchy_crit u) : Cauchy_crit (fun n => Im (u n)).
Proof.
  intros eps he. refine (Trunc_functor (-1) _ (h eps he)). intros [N hN].
  exists N. intros n m hn hm. exact (Rle_lt_trans _ _ _ (Rabs_Im_le (u n - u m)) (hN n m hn hm)).
Qed.

(** A convergent sequence is Cauchy: [Cmod (u n - u m)] is at most
    [Cmod (u n - l) + Cmod (u m - l)]. *)
Lemma C_cv_Cauchy `{lem : ExcludedMiddle} `{ua : Univalence}
  (u : nat -> C) (l : C) (h : C_cv u l) : C_Cauchy_crit u.
Proof.
  intros eps he. pose proof (Rhalf_pos eps he) as h2. pose proof (Rhalf_sum eps) as s.
  assert (s' : eps / 2 + eps / 2 ≤ eps) by (right; exact s).
  refine (Trunc_functor (-1) _ (h _ h2)). intros [N hN].
  exists N. intros n m hn hm.
  pose proof (hN n hn) as k1. pose proof (hN m hm) as k2.
  assert (e : u n - u m = (u n - l) + - (u m - l)).
  { apply path_C; cbn; cring_paths. }
  pose proof (Cmod_triangle (u n - l) (- (u m - l))) as t.
  rewrite <- e, Cmod_neg in t. linarith.
Qed.

(** * 3. Completeness *)

Theorem C_complete `{lem : ExcludedMiddle} `{ua : Univalence}
  (u : nat -> C) (h : C_Cauchy_crit u) : {l : C & C_cv u l}.
Proof.
  destruct (R_complete _ (C_Cauchy_Re u h)) as [a ha].
  destruct (R_complete _ (C_Cauchy_Im u h)) as [b hb].
  exists (Build_C a b). exact (C_cv_of_parts u (Build_C a b) ha hb).
Qed.
