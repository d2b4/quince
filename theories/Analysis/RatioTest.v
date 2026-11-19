(** The ratio test (d'Alembert). If from some index [N] on each term
    is at most [k] times the one before, with [0 < k < 1], the terms
    are bounded by [C k^n] for the constant [C] that covers the first
    [N] terms, and the series converges absolutely by comparison with
    the geometric series. If the ratios [|f (S n)| / |f n|] of nonzero
    terms tend to [L < 1], the bound holds from some index on with
    [k = (L + 1) / 2].

    Original; Rocq Stdlib's Alembert.v ([Alembert_C3]) gave the
    statement list only.

    Contents:
    1. A term below a sum of non-negative terms; midpoints
    2. The bound form
    3. The limit form

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Dist Pow
  Sum.
From Quince.Analysis Require Import Sequences LimitOrder CauchyComplete Series GeometricSeries
  AbsoluteSeries.
From Quince.Numbers Require Import Linarith.
Local Open Scope hierarchy_scope.

(** * 1. A term below a sum of non-negative terms; midpoints *)

Lemma sum_term_le `{ua : Univalence}
    (g : nat -> R) (h : forall j, 0 ≤ g j) (N i : nat) (p : (i <= N)%nat)
  : g i ≤ sum_f_R0 g N.
Proof.
  induction N as [| N IH].
  - destruct (equiv_leq_lt_or_eq p) as [l | e].
    + elim (not_lt_zero_r _ l).
    + destruct e^. exact (Rle_rewrite_r (Rplus_0_l _)^ (Rle_refl _)).
  - destruct (equiv_leq_lt_or_eq p) as [l | e].
    + refine (Rle_trans _ _ _ (IH (leq_pred' l)) _).
      exact (Rle_plus_nonneg _ _ (h _)).
    + destruct e^. refine (Rle_rewrite_l (Rplus_0_l _) _).
      exact (Rplus_le_compat_r _ _ _ (cond_pos_sum g N h)).
Qed.

Lemma Rmid_gt `{lem : ExcludedMiddle} `{ua : Univalence} (L M : R) : L < M -> L < (L + M) / 2.
Proof. intro. linarith. Qed.

Lemma Rmid_lt `{lem : ExcludedMiddle} `{ua : Univalence} (L M : R) : L < M -> (L + M) / 2 < M.
Proof. intro. linarith. Qed.

(** * 2. The bound form *)

Section Bound.

  Lemma ratio_iter `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : nat -> R) (N : nat) (k : R) (k0 : 0 < k)
      (h : forall n, (N <= n)%nat -> Rabs (f (S n)) ≤ k * Rabs (f n))
      (i : nat) : Rabs (f (N + i)%nat) ≤ Rabs (f N) * pow k i.
  Proof.
    induction i as [| i IH].
    - rewrite nat_add_zero_r, pow_0. right. cring_paths.
    - rewrite nat_add_succ_r, pow_S.
      refine (Rle_trans _ _ _ (h _ (leq_add_r N i)) _).
      refine (Rle_rewrite_r _ (Rmult_le_compat_l k _ _ (Rlt_le_incl _ _ k0) IH)).
      cring_paths.
  Qed.

  Definition ratio_const `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : nat -> R) (N : nat) (k : R) : R := sum_f_R0 (fun i => Rabs (f i) / pow k i) N.

  Lemma ratio_term_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : nat -> R) (k : R) (k0 : 0 < k) (i : nat) : 0 ≤ Rabs (f i) / pow k i.
  Proof.
    exact (Rmult_le_pos _ _ (Rabs_pos _) (Rlt_le_incl _ _ (Rinv_pos _ (pow_lt k i k0)))).
  Qed.

  Lemma ratio_unscale `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : nat -> R) (k : R) (k0 : 0 < k) (i : nat) : Rabs (f i) = Rabs (f i) / pow k i * pow k i.
  Proof. pose proof (pow_lt k i k0) as pk. cfield_paths. exact (Rlt_neq _ pk). Qed.

  Lemma ratio_geometric_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : nat -> R) (N : nat) (k : R) (k0 : 0 < k)
      (h : forall n, (N <= n)%nat -> Rabs (f (S n)) ≤ k * Rabs (f n))
      (n : nat) : Rabs (f n) ≤ (ratio_const f N k) * pow k n.
  Proof.
    pose proof (fun i => pow_lt k i k0) as pk.
    destruct (leq_dichotomy n N) as [nN | Nn].
    - rewrite (ratio_unscale f k k0 n).
      exact (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (pk n))
               (sum_term_le _ (ratio_term_nonneg f k k0) N n nN)).
    - pose proof (leq_trans (leq_succ_r (leq_refl N)) Nn) as Nn'.
      pose proof (ratio_iter f N k k0 h (n - N)%nat) as hi.
      rewrite (nat_add_sub_r_cancel Nn') in hi.
      refine (Rle_trans _ _ _ hi _).
      assert (e : Rabs (f N) * pow k (n - N)%nat = Rabs (f N) / pow k N * pow k n).
      { refine (_ @ ap (fun m => Rabs (f N) / pow k N * pow k m) (nat_add_sub_r_cancel Nn')).
        rewrite pow_plus.
        cfield_paths. exact (Rlt_neq _ (pk N)). }
      rewrite e.
      exact (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (pk n))
               (sum_term_le _ (ratio_term_nonneg f k k0) N N (leq_refl N))).
  Qed.

  Lemma ratio_cauchy `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : nat -> R) (N : nat) (k : R) (k0 : 0 < k) (k1 : k < 1)
      (h : forall n, (N <= n)%nat -> Rabs (f (S n)) ≤ k * Rabs (f n))
      : Cauchy_crit (fun n => sum_f_R0 f n).
  Proof.
    refine (sum_cauchy_compare f _ (ratio_geometric_bound f N k k0 h) _
              (infinite_sum_scal (ratio_const f N k) _ _ (GP_infinite k _))).
    exact (Rlt_rewrite_l (Rabs_pos_eq k (Rlt_le_incl _ _ k0))^ k1).
  Qed.

End Bound.

Theorem ratio_test_bound `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : nat -> R) (N : nat) (k : R) (k0 : 0 < k) (k1 : k < 1)
  (h : forall n, (N <= n)%nat -> Rabs (f (S n)) ≤ k * Rabs (f n))
  : {s : R & infinite_sum f s}.
Proof. exact (R_complete _ (ratio_cauchy f N k k0 k1 h)). Qed.

(** * 3. The limit form *)

Theorem ratio_test `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : nat -> R) (hnz : forall n, f n <> 0) (L : R)
  (hL : Un_cv (fun n => Rabs (f (S n)) / Rabs (f n)) L) (L1 : L < 1)
  : {s : R & infinite_sum f s}.
Proof.
  pose proof (fun n => Rabs_pos_lt _ (hnz n)) as pa.
  assert (L0 : 0 ≤ L).
  { refine (Un_cv_ge_const _ _ _ hL (fun n => _)).
    exact (Rmult_le_pos _ _ (Rabs_pos _) (Rlt_le_incl _ _ (Rinv_pos _ (pa n)))). }
  set (k := (L + 1) / 2).
  assert (Lk : L < k) by exact (Rmid_gt L 1 L1).
  assert (k1 : k < 1) by exact (Rmid_lt L 1 L1).
  apply R_complete, cauchy_merely.
  refine (Trunc_functor (-1) _ (hL (k - L) (Rlt_minus_pos _ _ Lk))). intros [N hN].
  refine (ratio_cauchy f N k (Rle_lt_trans _ _ _ L0 Lk) k1 (fun n hn => _)).
  pose proof (snd (Rdist_lt_bounds _ _ _ (hN n hn))) as r.
  refine (Rlt_le_incl _ _ (Rlt_rewrite_l _ (Rmult_lt_compat_r _ _ _ (pa n)
            (Rlt_rewrite_r (y := L + (k - L)) _ r)))).
  - cfield_paths. exact (Rlt_neq _ (pa n)).
  - cring_paths.
Qed.

Example ratio_const_unfold `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : nat -> R) (N : nat) (k : R)
  : ratio_const f N k = sum_f_R0 (fun i => Rabs (f i) / pow k i) N := idpath.
