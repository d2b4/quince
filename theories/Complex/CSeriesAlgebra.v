(** Limits of complex sequences: [C_cv] respects sums, opposites and a
    constant factor, a tail has the same limit, and a bound on the modulus
    of every term bounds the limit's; series with the same terms have the
    same sum, and a series with zero terms after the first sums to that term. The power series derivative of
    CPowerDerivative takes the limit of its partial sums through these.

    Original, against Analysis/ComplexCauchy; the coordinates are not used,
    since the modulus gives each statement directly.

    Contents:
    1. Sums, opposites, constant factors
    2. Tails
    3. Bounds
    4. Series with the same terms

    Layer: Complex.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring
  CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitAlgebra Complex ComplexModulus ComplexCauchy
  ComplexSeries.
Local Open Scope hierarchy_scope.

(** * 1. Sums, opposites, constant factors *)

Lemma C_cv_plus `{lem : ExcludedMiddle} `{ua : Univalence} (u v : nat -> C) (l m : C)
  : C_cv u l -> C_cv v m -> C_cv (fun n => u n + v n) (l + m).
Proof.
  intros hu hv eps heps. pose proof (Rhalf_pos eps heps) as H2. pose proof (Rhalf_sum eps) as S.
  refine (Trunc_rec _ (hu _ H2)). intros [N1 H1].
  refine (Trunc_rec _ (hv _ H2)). intros [N2 H3].
  apply tr. exists (N1 + N2)%nat. intros n hn.
  pose proof (H1 n (leq_trans (leq_add_r N1 N2) hn)) as A.
  pose proof (H3 n (leq_trans (leq_add_l N2 N1) hn)) as B.
  assert (e : u n + v n - (l + m) = (u n - l) + (v n - m)) by cring_paths.
  rewrite e. pose proof (Cmod_triangle (u n - l) (v n - m)). linarith.
Qed.

Lemma C_cv_neg `{lem : ExcludedMiddle} `{ua : Univalence}
  (u : nat -> C) (l : C) : C_cv u l -> C_cv (fun n => - u n) (- l).
Proof.
  intros hu eps heps. refine (Trunc_functor (-1) _ (hu eps heps)). intros [N H]. exists N.
  intros n hn. assert (e : - u n - - l = - (u n - l)) by cring_paths.
  rewrite e, Cmod_neg. exact (H n hn).
Qed.

Lemma C_cv_scal `{lem : ExcludedMiddle} `{ua : Univalence}
  (c : C) (u : nat -> C) (l : C) : C_cv u l -> C_cv (fun n => c * u n) (c * l).
Proof.
  intros hu eps heps.
  pose proof (Cmod_plus_1_pos c) as P.
  refine (Trunc_functor (-1) _ (hu (eps / (Cmod c + 1)) (Rdiv_pos _ _ heps P))). intros [N H].
  exists N. intros n hn.
  assert (e : c * u n - c * l = c * (u n - l)) by cring_paths.
  rewrite e, Cmod_mult.
  assert (hc : Cmod c ≤ Cmod c + 1) by (pose proof Rlt_0_1; linarith).
  exact (Rmult_bound_lt _ _ _ _ P hc (Cmod_nonneg _) (H n hn)).
Qed.

(** * 2. Tails *)

Lemma C_cv_tail `{lem : ExcludedMiddle} `{ua : Univalence}
  (u : nat -> C) (l : C) (N : nat) (h : C_cv u l) : C_cv (fun n => u (n + N)%nat) l.
Proof.
  intros eps he. refine (Trunc_functor (-1) _ (h eps he)). intros [M HM]. exists M.
  intros n Hn. exact (HM _ (leq_trans Hn (leq_add_r n N))).
Qed.

Lemma C_cv_S `{lem : ExcludedMiddle} `{ua : Univalence}
  (u : nat -> C) (l : C) : C_cv u l -> C_cv (fun n => u (S n)) l.
Proof.
  intros hu eps heps. refine (Trunc_functor (-1) _ (hu eps heps)). intros [N H]. exists N.
  intros n hn. exact (H (S n) (leq_succ_r hn)).
Qed.

(** * 3. Bounds *)

Lemma C_cv_Cmod_le `{lem : ExcludedMiddle} `{ua : Univalence}
  (u : nat -> C) (l : C) (B : R) (hu : C_cv u l) (hB : forall n, Cmod (u n) ≤ B)
  : Cmod l ≤ B.
Proof.
  destruct (Rle_lt_dec (Cmod l) B) as [p | q]; [exact p | apply Empty_rec].
  assert (P : 0 < Cmod l - B) by linarith.
  refine (Trunc_rec _ (hu _ P)). intros [N H].
  pose proof (H N (leq_refl N)) as A. pose proof (hB N) as C0.
  assert (e : l = - (u N - l) + u N) by cring_paths.
  pose proof (Rle_rewrite_l (ap Cmod e^) (Cmod_triangle (- (u N - l)) (u N))) as T.
  rewrite Cmod_neg in T.
  assert (k : Cmod l < Cmod l) by linarith.
  exact (Rlt_irrefl _ k).
Qed.

(** * 4. Series with the same terms *)

Lemma Csum_S (f : nat -> C) (N : nat) : Csum f (S N) = Csum f N + f (S N).
Proof. reflexivity. Qed.

Lemma Csum_ext (f g : nat -> C) (e : forall k, f k = g k) (N : nat) : Csum f N = Csum g N.
Proof.
  induction N as [| N IH].
  - rewrite !Csum_0, e. reflexivity.
  - rewrite !Csum_S, IH, e. reflexivity.
Qed.

Lemma C_infinite_sum_ext `{lem : ExcludedMiddle} `{ua : Univalence}
  (f g : nat -> C) (l : C) (e : forall k, f k = g k)
  : C_infinite_sum f l -> C_infinite_sum g l.
Proof.
  intros hf eps heps. refine (Trunc_functor (-1) _ (hf eps heps)). intros [N H]. exists N.
  intros n hn. rewrite <- (Csum_ext f g e n). exact (H n hn).
Qed.

Lemma C_cv_ext `{lem : ExcludedMiddle} `{ua : Univalence}
  (u v : nat -> C) (l : C) (e : forall n, u n = v n) : C_cv u l -> C_cv v l.
Proof.
  intros h eps heps. refine (Trunc_functor (-1) _ (h eps heps)). intros [N H]. exists N.
  intros n hn. rewrite <- (e n). exact (H n hn).
Qed.

(** A series with zero terms after the first sums to its first term. *)
Lemma C_infinite_sum_tail_zero `{lem : ExcludedMiddle} `{ua : Univalence}
  (g : nat -> C) (l : C) (h : forall k, g (S k) = 0)
  (hl : C_infinite_sum g l) : l = g 0%nat.
Proof.
  assert (E : forall n, Csum g n = g 0%nat).
  { induction n as [| n IH].
    - rewrite Csum_0. cring_paths.
    - rewrite Csum_S, IH, h. cring_paths. }
  exact (C_cv_unique (Csum g) l _ hl
           (C_cv_ext (fun _ => g 0%nat) _ _ (fun n => (E n)^) (C_cv_const _))).
Qed.

Lemma Cmod_lt_all_zero `{lem : ExcludedMiddle} `{ua : Univalence}
  (z : C) (h : forall eps : R, 0 < eps -> Cmod z < eps) : z = 0.
Proof.
  apply Cmod_zero_eq.
  exact (Rle_antisym _ _ (Rle_0_epsilon _ h) (Cmod_nonneg z)).
Qed.
