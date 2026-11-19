(** The identity theorem for a real power series about [0]: if the sum
    vanishes at points [u m <> 0] tending to [0], every coefficient is
    zero ([ps_identity_seq]); so a series whose sum vanishes near [0] has
    zero coefficients ([ps_identity]), and two series with the same sum
    near [0] have the same coefficients ([ps_unique]).

    The proof takes one coefficient at a time, as
    [Complex/CPsIdentity.C_ps_identity] does over C. If the sum vanishes
    at [t <> 0] with [|t| ≤ ρ / 2], where [|c_k| ρ^k ≤ M] for the
    shifted family, then [Σ_k c_(k+1) t^k = - c_0 / t] and the terms are
    at most [M (1/2)^k], so [|c_0| ≤ 2 M |t|] ([ps_first_coef_bound]); as
    [t] runs through the zeros, [c_0 = 0]. Then the series divided by
    [t] vanishes at the same points and the argument repeats. The bound
    replaces the continuity of the sum at [0], so [ExcludedMiddle] is not
    used.

    Original. The one-variable statement is the step "along lines" of
    docs/hints/05-analysis.md, Power series (d), form G2; its uses are in
    [MultiIdentity.v].

    Contents:
    1. A series divided by its variable
    2. The first coefficient
    3. Every coefficient
    4. Uniqueness of the coefficients

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Pow Dist
  MinMax.
From Quince.Hierarchy Require Import CRingTactic CFieldTactic.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Series AbsoluteSeries GeometricSeries Radius
  PowerSeriesTerms PowLimit LimitAlgebra.
Local Open Scope hierarchy_scope.

(** * 1. A series divided by its variable *)

(** If [Σ_k c_k t^k = l] and [t <> 0], then
    [Σ_k c_(k+1) t^k = (l - c_0) / t]. *)
Lemma ps_shift_sum `{lem : ExcludedMiddle} `{ua : Univalence} (c : nat -> R) (t l : R) (ht : t <> 0)
  (h : infinite_sum (fun k => c k * pow t k) l)
  : infinite_sum (fun k => c (S k) * pow t k) (/ t * (l - c 0%nat)).
Proof.
  pose proof (infinite_sum_scal (/ t) _ _ (infinite_sum_tail _ _ h 1)) as T.
  refine (transport (infinite_sum _) _ (infinite_sum_ext _ _ _ _ T)).
  - cbn. cfield_paths. exact ht.
  - intros k. rewrite (nat_add_comm k 1), pow_S. cbn [nat_add]. cfield_paths. exact ht.
Qed.

(** Dropping the first coefficient keeps a bound at the same radius. *)
Lemma ps_shift_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
  (c : nat -> R) (rho : R) (hrho : 0 < rho)
  (hb : ps_bounded c rho)
  : ps_bounded (fun k => c (S k)) rho.
Proof.
  refine (Trunc_functor (-1) _ hb). intros [M HM].
  exists (M / rho). intro k.
  refine (Rmult_le_reg_l _ _ _ hrho _).
  assert (e : rho * (M / rho) = M) by (cfield_paths; exact (Rlt_neq _ hrho)).
  rewrite e.
  assert (e2 : rho * (Rabs (c (S k)) * pow rho k) = Rabs (c (S k)) * pow rho (S k))
    by (rewrite pow_S; cring_paths).
  rewrite e2. exact (HM (S k)).
Qed.

(** * 2. The first coefficient *)

Lemma ps_first_coef_bound `{lem : ExcludedMiddle} `{ua : Univalence}
  (c : nat -> R) (rho M : R) (hrho : 0 < rho)
  (hM : forall k, Rabs (c (S k)) * pow rho k ≤ M) (t : R) (ht : t <> 0)
  (ht2 : Rabs t ≤ rho / 2) (hz : infinite_sum (fun k => c k * pow t k) 0)
  : Rabs (c 0%nat) ≤ 2 * M * Rabs t.
Proof.
  assert (two : (0 : R) < 2) by linarith.
  assert (i2 : 0 < (/ 2 : R)) by exact (Rinv_pos _ two).
  assert (e0 : 1 - / 2 = (/ 2 : R)) by (cfield_paths; exact (Rlt_neq _ two)).
  assert (half : Rabs (/ 2 : R) < 1).
  { rewrite (Rabs_right _ (Rlt_le_incl _ _ i2)). linarith. }
  pose proof (ps_shift_sum c t 0 ht hz) as S1.
  assert (hlt : Rabs t < rho) by linarith.
  destruct (abel_lemma (fun k => c (S k)) rho t (tr (M; hM)) hlt) as [l hl].
  pose proof (sum_abs_le _ _ _ S1 hl) as L1.
  pose proof (infinite_sum_scal M _ _ (GP_infinite _ half)) as G.
  assert (TB : forall k, Rabs (c (S k) * pow t k) ≤ M * pow (/ 2) k).
  { intros k. refine (Rle_trans _ _ _ (term_bound (fun k => c (S k)) (rho / 2) t ht2 k) _).
    assert (e : Rabs (c (S k)) * pow (rho / 2) k
                = (Rabs (c (S k)) * pow rho k) * pow (/ 2) k).
    { change (rho / 2) with (rho * / 2). rewrite pow_mult_distrib. cring_paths. }
    rewrite e. apply Rmult_le_compat_r; [| exact (hM k)].
    apply pow_le, Rlt_le_incl, i2. }
  pose proof (infinite_sum_le _ _ _ _ TB hl G) as L2.
  assert (e1 : M / (1 - / 2) = 2 * M).
  { rewrite e0. cfield_paths. exact (Rlt_neq _ two). }
  assert (e : c 0%nat = - (t * (/ t * (0 - c 0%nat)))) by (cfield_paths; exact ht).
  rewrite (ap Rabs e @ Rabs_Ropp _), Rabs_mult.
  pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos t) (Rle_trans _ _ _ L1 L2)) as Q.
  rewrite e1 in Q.
  assert (e3 : Rabs t * (2 * M) = 2 * M * Rabs t) by cring_paths.
  rewrite e3 in Q. exact Q.
Qed.

Lemma ps_first_coef `{lem : ExcludedMiddle} `{ua : Univalence}
  (c : nat -> R) (rho : R) (hrho : 0 < rho) (hb : ps_bounded c rho)
  (u : nat -> R) (hu : Un_cv u 0) (hne : forall m, u m <> 0)
  (hz : forall m, infinite_sum (fun k => c k * pow (u m) k) 0)
  : c 0%nat = 0.
Proof.
  refine (Trunc_rec _ (ps_shift_bounded c rho hrho hb)). intros [M hM].
  assert (M0 : 0 ≤ M).
  { pose proof (hM 0%nat) as h. pose proof (Rabs_pos (c 1%nat)) as P.
    change (pow rho 0%nat) with (1 : R) in h.
    assert (e : Rabs (c 1%nat) * 1 = Rabs (c 1%nat)) by cring_paths.
    rewrite e in h. linarith. }
  assert (P1 : 0 < 2 * M + 1) by linarith.
  apply Rabs_eq_0, Rle_antisym; [| apply Rabs_pos].
  apply Rle_0_epsilon. intros eps he.
  assert (hd : 0 < Rmin (rho / 2) (eps / (2 * M + 1))).
  { apply Rmin_glb_lt.
    - assert (two : (0 : R) < 2) by linarith.
      exact (Rmult_lt_0_compat _ _ hrho (Rinv_pos _ two)).
    - exact (Rmult_lt_0_compat _ _ he (Rinv_pos _ P1)). }
  refine (Trunc_rec _ (hu _ hd)). intros [N HN].
  pose proof (HN N (leq_refl N)) as L. rewrite Rdist_0_r in L.
  pose proof (Rmin_l (rho / 2) (eps / (2 * M + 1))) as L1.
  pose proof (Rmin_r (rho / 2) (eps / (2 * M + 1))) as L2.
  pose proof (ps_first_coef_bound c rho M hrho hM (u N) (hne N) ltac:(linarith) (hz N)) as B.
  assert (L3 : Rabs (u N) < eps / (2 * M + 1)) by linarith.
  pose proof (Rmult_lt_compat_l _ _ _ P1 L3) as L4.
  assert (e : (2 * M + 1) * (eps / (2 * M + 1)) = eps)
    by (cfield_paths; exact (Rlt_neq _ P1)).
  rewrite e in L4.
  assert (e' : (2 * M + 1) * Rabs (u N) = 2 * M * Rabs (u N) + Rabs (u N)) by cring_paths.
  rewrite e' in L4. pose proof (Rabs_pos (u N)). linarith.
Qed.

(** * 3. Every coefficient *)

Lemma ps_all_coef `{lem : ExcludedMiddle} `{ua : Univalence}
  (rho : R) (hrho : 0 < rho) (u : nat -> R) (hu : Un_cv u 0)
  (hne : forall m, u m <> 0) (k : nat)
  : forall c : nat -> R, ps_bounded c rho
    -> (forall m, infinite_sum (fun k => c k * pow (u m) k) 0) -> c k = 0.
Proof.
  induction k as [| k IH]; intros c hb hz.
  - exact (ps_first_coef c rho hrho hb u hu hne hz).
  - pose proof (ps_first_coef c rho hrho hb u hu hne hz) as h0.
    refine (IH (fun j => c (S j)) (ps_shift_bounded c rho hrho hb) (fun m => _)).
    pose proof (ps_shift_sum c (u m) 0 (hne m) (hz m)) as S1.
    rewrite h0 in S1.
    assert (e : / u m * (0 - 0) = 0) by cring_paths.
    rewrite e in S1. exact S1.
Qed.

(** The identity theorem: a power series whose sum [F] vanishes at
    points [u m <> 0] of its interval of convergence tending to [0] has
    every coefficient zero. *)
Theorem ps_identity_seq `{lem : ExcludedMiddle} `{ua : Univalence}
  (c : nat -> R) (s : R) (F : R -> R)
  (hF : forall t, Rabs t < s -> infinite_sum (fun k => c k * pow t k) (F t))
  (u : nat -> R) (hu : Un_cv u 0) (hne : forall m, u m <> 0)
  (hin : forall m, Rabs (u m) < s) (hz : forall m, F (u m) = 0) (k : nat)
  : c k = 0.
Proof.
  refine (ps_all_coef (Rabs (u 0%nat)) (Rabs_pos_lt _ (hne 0%nat)) u hu hne k c
            (ps_cv_bounded c _ _ (hF _ (hin 0%nat))) (fun m => _)).
  rewrite <- (hz m). exact (hF _ (hin m)).
Qed.

(** The points [s / 2 · (1/2)^m]: nonzero, inside [(-s, s)], tending to [0]. *)
Lemma halving_seq `{lem : ExcludedMiddle} `{ua : Univalence} (s : R) (hs : 0 < s)
  : prod (prod (Un_cv (fun m => s / 2 * pow (/ 2) m) 0)
              (forall m, s / 2 * pow (/ 2) m <> 0))
         (forall m, Rabs (s / 2 * pow (/ 2) m) < s).
Proof.
  assert (two : (0 : R) < 2) by linarith.
  assert (i2 : 0 < (/ 2 : R)) by exact (Rinv_pos _ two).
  assert (e0 : 1 - / 2 = (/ 2 : R)) by (cfield_paths; exact (Rlt_neq _ two)).
  assert (h1 : (/ 2 : R) < 1) by linarith.
  assert (s2 : 0 < s / 2) by exact (Rmult_lt_0_compat _ _ hs i2).
  assert (P : forall m, 0 < s / 2 * pow (/ 2) m)
    by (intros m; exact (Rmult_lt_0_compat _ _ s2 (pow_lt _ m i2))).
  refine ((_, fun m => Rlt_neq _ (P m)), fun m => _).
  - assert (e : (0 : R) = s / 2 * 0) by cring_paths.
    rewrite e. apply CV_scal, pow_lt_1_zero.
    rewrite (Rabs_right _ (Rlt_le_incl _ _ i2)). exact h1.
  - rewrite (Rabs_right _ (Rlt_le_incl _ _ (P m))).
    pose proof (pow_le_one (/ 2) m (Rlt_le_incl _ _ i2) (Rlt_le_incl _ _ h1)) as L.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ s2) L) as L'.
    assert (e : s / 2 * 1 = s - s / 2) by (cfield_paths; exact (Rlt_neq _ two)).
    rewrite e in L'. linarith.
Qed.

(** A power series whose sum vanishes on [(-s, s)] has every coefficient
    zero. *)
Corollary ps_identity `{lem : ExcludedMiddle} `{ua : Univalence} (c : nat -> R) (s : R) (hs : 0 < s)
  (hz : forall t, Rabs t < s -> infinite_sum (fun k => c k * pow t k) 0) (k : nat)
  : c k = 0.
Proof.
  destruct (halving_seq s hs) as [[hu hne] hin].
  exact (ps_identity_seq c s (fun _ => 0) hz _ hu hne hin (fun _ => idpath) k).
Qed.

(** * 4. Uniqueness of the coefficients *)

Corollary ps_unique `{lem : ExcludedMiddle} `{ua : Univalence}
  (a b : nat -> R) (s : R) (hs : 0 < s) (F : R -> R)
  (ha : forall t, Rabs t < s -> infinite_sum (fun k => a k * pow t k) (F t))
  (hb : forall t, Rabs t < s -> infinite_sum (fun k => b k * pow t k) (F t)) (k : nat)
  : a k = b k.
Proof.
  assert (h : a k - b k = 0).
  { refine (ps_identity (fun j => a j - b j) s hs (fun t ht => _) k).
    pose proof (infinite_sum_minus _ _ _ _ (ha t ht) (hb t ht)) as D.
    assert (e : F t - F t = 0) by cring_paths.
    rewrite e in D.
    refine (infinite_sum_ext _ _ _ (fun j => _) D). cbn. cring_paths. }
  assert (e : a k = (a k - b k) + b k) by cring_paths.
  rewrite e, h. cring_paths.
Qed.
