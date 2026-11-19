(** Thresholds for a convergent series. Let [pₙ ≥ 0] with [Σ pₙ = l],
    and let [rₙ = l - Σ_{k<n} pₖ] be its rests. The thresholds
    [αₙ = √(√rₙ + 1/(n + 1))] are positive and tend to zero, yet
    [Σ pₙ / αₙ²] has partial sums at most [2 √l]: since
    [pₙ = rₙ - rₙ₊₁ = (√rₙ - √rₙ₊₁)(√rₙ + √rₙ₊₁)] and [√rₙ ≤ αₙ²], each
    term is at most [2 (√rₙ - √rₙ₊₁)], which telescopes. No series of
    non-negative terms converges more slowly than every other. Used for
    Dvoretzky's theorem in the almost-sure form, where Chebyshev's
    inequality at the thresholds makes the noise eventually small.
    Example: the thresholds of the zero series at zero.

    Re-proved from FormalML utils/Sums ([no_worst_converge_div]; lines
    2568-2600 read; Koundinya Vajjha, Avraham Shinnar, Barry Trager,
    Vasily Pestun, Nathan Fulton; IBM's FormalML project).
    Changes: the thresholds given explicitly from the rests, with a term
    [1/(n + 1)] keeping them positive, in place of an existence proof;
    the conclusion bounded partial sums, with the bound [2 √l].

    Contents:
    1. The square root, continuous at zero
    2. Thresholds
    3. Examples

    Layer: Analysis.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Ring RangeSum CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Dist MinMax Sum
  Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Sqrt Sequences LimitAlgebra LimitOrder Series HarmonicSeries AbsoluteSeries.
Local Open Scope hierarchy_scope.

(** * 1. The square root, continuous at zero *)

Lemma sqrt_lim_0 `{lem : ExcludedMiddle} `{ua : Univalence}
    (u : nat -> R) (hu0 : forall n, 0 ≤ u n) (hu : Un_cv u 0)
  : Un_cv (fun n => sqrt (u n)) 0.
Proof.
  intros eps he. pose proof (hu (eps * eps) (Rmult_lt_0_compat _ _ he he)) as w.
  strip_truncations. destruct w as [N hN]. apply tr. exists N. intros n hn.
  specialize (hN n hn). unfold Rdist in *.
  assert (e1 : u n - 0 = u n) by cring_paths. assert (e2 : sqrt (u n) - 0 = sqrt (u n)) by cring_paths.
  rewrite e1, (Rabs_pos_eq _ (hu0 n)) in hN. rewrite e2, (Rabs_pos_eq _ (sqrt_pos _)).
  destruct (Rle_lt_dec eps (sqrt (u n))) as [c | c]; [| exact c].
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ he) c) as c1.
  pose proof (Rmult_le_compat_r _ _ _ (sqrt_pos (u n)) c) as c2.
  rewrite (sqrt_sqrt _ (hu0 n)) in c2. assert (c3 : u n < u n) by linarith. destruct (Rlt_irrefl _ c3).
Qed.

(** * 2. Thresholds *)

Section Thresholds.

  Definition series_rest (p : nat -> R) (l : R) (n : nat) : R := l - sum_range p n.

  Lemma series_rest_step `{ua : Univalence}
      (p : nat -> R) (l : R) (n : nat) : series_rest p l n = p n + (series_rest p l) (S n).
  Proof. unfold series_rest. change (sum_range p (S n)) with (sum_range p n + p n). cring_paths. Qed.

  Lemma series_rest_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (p : nat -> R) (hp : forall n, 0 ≤ p n) (l : R) (hs : infinite_sum p l)
      (n : nat) : 0 ≤ (series_rest p l) n.
  Proof. exact (infinite_sum_nonneg _ _ (fun k => hp _) (infinite_sum_tail p l hs n)). Qed.

  Lemma series_rest_lim `{lem : ExcludedMiddle} `{ua : Univalence}
      (p : nat -> R) (l : R) (hs : infinite_sum p l) : Un_cv (series_rest p l) 0.
  Proof.
    assert (e : l - l = 0) by cring_paths. rewrite <- e.
    exact (CV_minus _ _ _ _ (Un_cv_const l) (Un_cv_unshift_S _ _ hs)).
  Qed.

  Definition threshold_sq `{lem : ExcludedMiddle} `{ua : Univalence}
      (p : nat -> R) (l : R) (n : nat) : R := sqrt (series_rest p l n) + / INR (S n).

  Definition threshold `{lem : ExcludedMiddle} `{ua : Univalence}
      (p : nat -> R) (l : R) (n : nat) : R := sqrt (threshold_sq p l n).

  Lemma threshold_sq_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      (p : nat -> R) (l : R) (n : nat) : 0 < (threshold_sq p l) n.
  Proof.
    pose proof (sqrt_pos (series_rest p l n)). pose proof (Rinv_pos _ (INR_S_pos n)).
    unfold threshold_sq. linarith.
  Qed.

  Lemma threshold_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      (p : nat -> R) (l : R) (n : nat) : 0 < (threshold p l) n.
  Proof. exact (sqrt_lt_pos _ (threshold_sq_pos p l n)). Qed.

  Lemma threshold_sqr `{lem : ExcludedMiddle} `{ua : Univalence}
      (p : nat -> R) (l : R) (n : nat) : threshold p l n * (threshold p l) n = (threshold_sq p l) n.
  Proof. exact (sqrt_sqrt _ (Rlt_le_incl _ _ (threshold_sq_pos p l n))). Qed.

  Theorem threshold_lim `{lem : ExcludedMiddle} `{ua : Univalence}
      (p : nat -> R) (hp : forall n, 0 ≤ p n) (l : R) (hs : infinite_sum p l)
      : Un_cv (threshold p l) 0.
  Proof.
    refine (sqrt_lim_0 _ (fun n => Rlt_le_incl _ _ (threshold_sq_pos p l n)) _).
    assert (e : 0 + 0 = 0) by cring_paths. rewrite <- e.
    exact (CV_plus _ _ _ _ (sqrt_lim_0 _ (series_rest_nonneg p hp l hs) (series_rest_lim p l hs)) Un_cv_inv_INR).
  Qed.

  Lemma threshold_term `{lem : ExcludedMiddle} `{ua : Univalence}
      (p : nat -> R) (hp : forall n, 0 ≤ p n) (l : R) (hs : infinite_sum p l) (n : nat)
    : p n / (threshold p l n * (threshold p l) n)
      ≤ 2 * (sqrt (series_rest p l n) - sqrt (series_rest p l (S n))).
  Proof.
    unfold threshold. rewrite (sqrt_sqrt _ (Rlt_le_incl _ _ (threshold_sq_pos p l n))).
    pose proof (threshold_sq_pos p l n) as q. pose proof (series_rest_step p l n) as st.
    pose proof (series_rest_nonneg p hp l hs (S n)) as r1. pose proof (hp n) as p0.
    assert (r : series_rest p l (S n) ≤ (series_rest p l) n) by (rewrite st; linarith).
    pose proof (sqrt_le_mono _ _ r1 r) as m.
    pose proof (sqrt_sqrt _ (series_rest_nonneg p hp l hs n)) as ea. pose proof (sqrt_sqrt _ r1) as eb.
    pose proof (sqrt_pos (series_rest p l (S n))) as b0.
    assert (hq : sqrt (series_rest p l n) ≤ (threshold_sq p l) n)
      by (unfold threshold_sq; pose proof (Rinv_pos _ (INR_S_pos n)); linarith).
    set (a := sqrt (series_rest p l n)) in *. set (b := sqrt (series_rest p l (S n))) in *.
    (* [pₙ = a² - b² = (a - b) (a + b) ≤ 2 (a - b) qₙ] *)
    assert (e : p n = (a - b) * (a + b)).
    { rewrite st in ea. rewrite <- eb in ea.
      assert (e' : p n = a * a - b * b) by (rewrite ea; cring_paths). rewrite e'. cring_paths. }
    assert (d0 : 0 ≤ a - b) by linarith.
    assert (k : p n ≤ (a - b) * (2 * (threshold_sq p l) n)).
    { rewrite e. apply Rmult_le_compat_l; [exact d0 | linarith]. }
    pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ q)) k) as k2.
    refine (Rle_rewrite_r _ k2). cfield_paths. exact (Rlt_neq _ q).
  Qed.

  Theorem threshold_sum_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      (p : nat -> R) (hp : forall n, 0 ≤ p n) (l : R) (hs : infinite_sum p l) (N : nat)
    : sum_range (fun n => p n / (threshold p l n * (threshold p l) n)) N ≤ 2 * sqrt l.
  Proof.
    (* the terms telescope against [2 √rₙ] *)
    assert (t : forall M, sum_range (fun n => p n / (threshold p l n * (threshold p l) n)) M
                          ≤ 2 * (sqrt (series_rest p l 0) - sqrt (series_rest p l M))).
    { induction M as [| M IH].
      - change (0 ≤ 2 * (sqrt (series_rest p l 0) - sqrt (series_rest p l 0))).
        assert (z : 2 * (sqrt (series_rest p l 0) - sqrt (series_rest p l 0)) = 0) by cring_paths.
        rewrite z. exact (Rle_refl 0).
      - change (sum_range (fun n => p n / (threshold p l n * (threshold p l) n)) M
                + p M / (threshold p l M * (threshold p l) M)
                ≤ 2 * (sqrt (series_rest p l 0) - sqrt (series_rest p l (S M)))).
        pose proof (threshold_term p hp l hs M). linarith. }
    assert (e : series_rest p l 0 = l) by (unfold series_rest; change (l - 0 = l); cring_paths).
    pose proof (t N) as tN. rewrite e in tN. pose proof (sqrt_pos (series_rest p l N)). linarith.
  Qed.
End Thresholds.

(** * 3. Examples *)

Example series_rest_zero `{ua : Univalence} : series_rest (fun _ => 0) 0 2 = 0.
Proof. unfold series_rest. change (0 - ((0 + 0) + 0) = 0). cring_paths. Qed.

Example threshold_sq_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    : threshold_sq (fun _ => 0) 0 0 = 1.
Proof.
  unfold threshold_sq, series_rest. change (sqrt (0 - 0) + / INR 1 = 1).
  assert (e : 0 - 0 = 0) by cring_paths. rewrite e, sqrt_0. change (0 + / (1 + 0) = 1).
  cfield_paths. apply Rlt_neq; pose proof Rlt_0_1; linarith.
Qed.

Example threshold_zero `{lem : ExcludedMiddle} `{ua : Univalence} : threshold (fun _ => 0) 0 0 = 1.
Proof. unfold threshold. rewrite threshold_sq_zero. exact sqrt_1. Qed.
