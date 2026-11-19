(** Exchanging the two sums of a triangular double series. If
    [T d e = 0] for [e > d] and [Σ_d Σ_(e ≤ d) |T d e|] converges, then
    each column [Σ_d T d e] converges ([tri_series_col_cv]), and the
    sum of the column sums is the sum of the row sums
    [Σ_d Σ_(e ≤ d) T d e] ([tri_series_swap]). Proved by comparing
    partial sums: the two partial sums up to [D] differ by the tails of
    the columns after [D], which together are at most the tail of
    [Σ_d Σ_(e ≤ d) |T d e|]. A finite sum of convergent series
    converges to the sum of the sums, over a range ([infinite_sum_sum])
    and over one degree of multi-indices ([infinite_sum_msum]).

    Original, written in docs/hints/05-analysis.md, Power series (e),
    route step 1 and lemma 1, for the recentring of
    [MultiRecentre.v].

    Contents:
    1. Finite sums of series
    2. Triangular double series

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations FinSets FinSnoc RangeSum.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Sum.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Series LimitAlgebra LimitOrder AbsoluteSeries
  MultiIndex MultiMajorant MultiSumExchange.
Local Open Scope hierarchy_scope.

(** * 1. Finite sums of series *)

Lemma infinite_sum_sum `{lem : ExcludedMiddle} `{ua : Univalence}
    (F : nat -> nat -> R) (L : nat -> R)
  (h : forall e, infinite_sum (fun d => F d e) (L e)) (E : nat)
  : infinite_sum (fun d => sum_f_R0 (fun e => F d e) E) (sum_f_R0 L E).
Proof.
  induction E as [| E IH].
  - refine (transport (infinite_sum _) _
              (infinite_sum_ext (fun d => F d 0%nat) _ _ (fun d => _) (h 0%nat)));
      change (sum_f_R0 ?f 0) with (0 + f 0%nat); cbn beta; cring_paths.
  - refine (infinite_sum_ext _ _ _ (fun d => (tech5 _ _)^) (infinite_sum_plus _ _ _ _ IH (h (S E)))).
Qed.

Lemma infinite_sum_msum `{lem : ExcludedMiddle} `{ua : Univalence}
    (n e : nat) : forall (F : nat -> (Fin n -> nat) -> R)
  (L : (Fin n -> nat) -> R), (forall β, infinite_sum (fun d => F d β) (L β))
  -> infinite_sum (fun d => msum n e (F d)) (msum n e L).
Proof.
  revert e; induction n as [| n IH]; intros e F L h.
  - destruct e as [| e]; [exact (h _) |].
    refine (Un_cv_ext (fun _ => 0) _ _ (fun m => _) (Un_cv_const 0)).
    change (0 = sum_f_R0 (fun _ => 0) m). rewrite sum_cte. cring_paths.
  - rewrite msum_succ.
    refine (infinite_sum_ext _ _ _ (fun d => (msum_succ n e (F d))^) _).
    exact (infinite_sum_sum (fun d k => msum n (e - k) (fun β => F d (fin_snoc β k))) _
             (fun k => IH _ _ _ (fun β => h _)) e).
Qed.

(** * 2. Triangular double series *)

Lemma sum_f_R0_extend `{ua : Univalence} (f : nat -> R) (d D : nat) (hd : (d <= D)%nat)
  (h : forall e, (d < e)%nat -> f e = 0)
  : sum_f_R0 f D = sum_f_R0 f d.
Proof.
  rewrite <- (nat_add_sub_l_cancel hd). generalize (D - d)%nat as j. intros j.
  induction j as [| j IH]; [reflexivity |].
  change (sum_f_R0 f (S (j + d)) = sum_f_R0 f d).
  rewrite tech5, IH, (h (S (j + d))); [cring_paths |].
  exact (leq_succ (leq_add_l _ _)).
Qed.

Lemma sum_f_R0_le_longer `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : nat -> R) (hf : forall e, 0 ≤ f e) (d D : nat) (hd : (d <= D)%nat)
  : sum_f_R0 f d ≤ sum_f_R0 f D.
Proof.
  rewrite <- (nat_add_sub_l_cancel hd). generalize (D - d)%nat as j. intros j.
  induction j as [| j IH]; [exact (Rle_refl _) |].
  change (sum_f_R0 f d ≤ sum_f_R0 f (S (j + d))).
  rewrite tech5. pose proof (hf (S (j + d))). linarith.
Qed.

Section Triangular.

  Context (T : nat -> nat -> R) (hT : forall d e, (d < e)%nat -> T d e = 0) (K : R).

  Let A `{lem : ExcludedMiddle} `{ua : Univalence} (d : nat) : R := sum_f_R0 (fun e => Rabs (T d e)) d.

  Let A_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} (d : nat) : 0 ≤ A d := cond_pos_sum _ _ (fun _ => Rabs_pos _).

  Lemma tri_series_col_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      (hK : infinite_sum (fun d => sum_f_R0 (fun e => Rabs (T d e)) d) K)
      (e : nat) : {B : R & infinite_sum (fun d => T d e) B}.
  Proof.
    refine (sum_cv_compare _ _ (fun d => _) K hK).
    destruct (dec (d < e)%nat) as [l | nl].
    - rewrite (hT d e l), Rabs_R0. exact (A_nonneg d).
    - exact (sum_f_R0_term_le (fun e => Rabs (T d e)) (fun _ => Rabs_pos _) d e
               (fst geq_iff_not_lt nl)).
  Qed.

  Lemma tri_series_row_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      (hK : infinite_sum (fun d => sum_f_R0 (fun e => Rabs (T d e)) d) K)
      : {L : R & infinite_sum (fun d => sum_f_R0 (fun e => T d e) d) L}.
  Proof. exact (sum_cv_compare _ _ (fun d => sum_f_R0_abs_le _ _) K hK). Qed.

  Context (B : nat -> R).

  (** The column sums up to [D] differ from the row sums up to [D] by
      at most the tail of [Σ A] after [D]. *)
  Lemma tri_series_partial_diff `{lem : ExcludedMiddle} `{ua : Univalence}
      (hK : infinite_sum (fun d => sum_f_R0 (fun e => Rabs (T d e)) d) K)
      (hB : forall e, infinite_sum (fun d => T d e) (B e)) (D : nat)
    : Rabs (sum_f_R0 B D - sum_f_R0 (fun d => sum_f_R0 (fun e => T d e) d) D)
      ≤ K - sum_range A (S D).
  Proof.
    assert (rows : sum_f_R0 (fun d => sum_f_R0 (fun e => T d e) d) D
                   = sum_f_R0 (fun e => sum_f_R0 (fun d => T d e) D) D).
    { rewrite <- sum_square_swap. apply sum_eq; intros d hd. symmetry.
      apply sum_f_R0_extend; [exact hd | intros e l; exact (hT d e l)]. }
    pose proof (infinite_sum_sum (fun k e => T (k + S D)%nat e) _
                  (fun e => infinite_sum_tail _ _ (hB e) (S D)) D) as tails.
    assert (diff : sum_f_R0 B D - sum_f_R0 (fun d => sum_f_R0 (fun e => T d e) d) D
                   = sum_f_R0 (fun e => B e - sum_range (fun d => T d e) (S D)) D).
    { rewrite rows, <- minus_sum. reflexivity. }
    rewrite diff.
    refine (Un_cv_le _ _ _ _ (cv_cvabs _ _ tails) (infinite_sum_tail A K hK (S D)) (fun m => _)).
    refine (Rle_trans _ _ _ (sum_f_R0_abs_le _ _) _).
    refine (Rle_trans _ (sum_f_R0 (fun k => sum_f_R0 (fun e => Rabs (T (k + S D)%nat e)) D) m)
              _ _ _).
    - apply sum_Rle; intros k _. apply sum_f_R0_abs_le.
    - apply sum_Rle; intros k _. apply sum_f_R0_le_longer; [intros; apply Rabs_pos |].
      exact (leq_trans (leq_succ_r (leq_refl D)) (leq_add_l _ _)).
  Qed.

  (** The sum of the column sums is the sum of the row sums. *)
  Theorem tri_series_swap `{lem : ExcludedMiddle} `{ua : Univalence}
      (hK : infinite_sum (fun d => sum_f_R0 (fun e => Rabs (T d e)) d) K)
      (hB : forall e, infinite_sum (fun d => T d e) (B e))
      (L : R) (hL : infinite_sum (fun d => sum_f_R0 (fun e => T d e) d) L)
    : infinite_sum B L.
  Proof.
    assert (R0 : Un_cv (fun D => K - sum_range A (S D)) 0).
    { refine (transport (Un_cv _) _ (CV_minus _ _ _ _ (Un_cv_const K) hK)). cring_paths. }
    refine (Un_cv_squeeze (fun D => sum_f_R0 (fun d => sum_f_R0 (fun e => T d e) d) D
                                    - (K - sum_range A (S D))) _
              (fun D => sum_f_R0 (fun d => sum_f_R0 (fun e => T d e) d) D
                        + (K - sum_range A (S D))) L
              (transport (Un_cv _) _ (CV_minus _ _ _ _ hL R0))
              (transport (Un_cv _) _ (CV_plus _ _ _ _ hL R0)) (fun D => _) (fun D => _));
      [cring_paths | cring_paths | |];
      pose proof (tri_series_partial_diff hK hB D) as h;
      pose proof (Rle_abs (sum_f_R0 B D - sum_f_R0 (fun d => sum_f_R0 (fun e => T d e) d) D))
        as h1;
      pose proof (Rle_abs (- (sum_f_R0 B D - sum_f_R0 (fun d => sum_f_R0 (fun e => T d e) d) D)))
        as h2;
      rewrite Rabs_Ropp in h2; linarith.
  Qed.

End Triangular.
