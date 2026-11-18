(** Finite sums exchanged, and a tail bound, for the sum of a
    composite power series ([MultiSubstSum.v]): a square double sum in
    either order ([sum_square_swap]), sums over two degrees in either
    order ([msum_msum]), and the tail after [D] of a series whose terms
    are at most [θ^d q_d] ([infinite_sum_tail_theta]).

    Original, for route step 5 of docs/hints/05-analysis.md, Power
    series (d).

    Contents:
    1. Exchanging finite sums
    2. A tail bound

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations FinSets FinSnoc RangeSum.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Pow Sum.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Series LimitAlgebra LimitOrder AbsoluteSeries
  MultiIndex MultiCauchyProduct MultiSubst.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. Exchanging finite sums *)

Lemma Rle_of_path (x y : R) (p : x = y) : x ≤ y.
Proof. destruct p. exact (Rle_refl _). Qed.

Lemma sum_square_swap (f : nat -> nat -> R) (D E : nat)
  : sum_f_R0 (fun d => sum_f_R0 (fun e => f d e) E) D
    = sum_f_R0 (fun e => sum_f_R0 (fun d => f d e) D) E.
Proof.
  induction D as [| D IH].
  - change (0 + sum_f_R0 (fun e => f 0%nat e) E = sum_f_R0 (fun e => 0 + f 0%nat e) E).
    transitivity (sum_f_R0 (fun e => f 0%nat e) E); [cring_paths |].
    apply sum_eq; intros; cring_paths.
  - rewrite tech5, IH, <- plus_sum. apply sum_eq; intros e _. rewrite tech5. reflexivity.
Qed.

Lemma msum_msum (n N d e : nat)
  : forall (F : (Fin N -> nat) -> (Fin n -> nat) -> R),
    msum n d (fun γ => msum N e (fun β => F β γ)) = msum N e (fun β => msum n d (fun γ => F β γ)).
Proof.
  revert d; induction n as [| n IH]; intros d F.
  - destruct d as [| d]; [reflexivity |].
    exact (msum_zero N e)^.
  - rewrite msum_succ.
    transitivity (sum_f_R0 (fun k => msum N e (fun β => msum n (d - k)%nat
                                                  (fun γ => F β (fin_snoc γ k)))) d).
    + apply sum_eq; intros k _. exact (IH _ (fun β γ => F β (fin_snoc γ k))).
    + refine ((msum_sum N e d (fun k β => msum n (d - k)%nat
                                         (fun γ => F β (fin_snoc γ k))))^ @ _).
      apply msum_ext; intros; reflexivity.
Qed.

Lemma msum_minus (n d : nat) (F G : (Fin n -> nat) -> R)
  : msum n d (fun α => F α - G α) = msum n d F - msum n d G.
Proof.
  transitivity (msum n d (fun α => F α + (-1) * G α)); [apply msum_ext; intros; cring_paths |].
  rewrite msum_plus, msum_scal. cring_paths.
Qed.

(** * 2. A tail bound *)

(** If [|p_d| ≤ θ^d q_d] with [q_d ≥ 0], the tail of [Σ p] after [D]
    is at most [θ^(D+1) Σ q]. *)
Lemma infinite_sum_tail_theta (p q : nat -> R) (L M θ : R) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
  (hp : infinite_sum p L) (hq : infinite_sum q M) (hq0 : forall d, 0 ≤ q d)
  (hpq : forall d, Rabs (p d) ≤ pow θ d * q d) (D : nat)
  : Rabs (L - sum_f_R0 p D) ≤ pow θ (S D) * M.
Proof.
  pose proof (pow_le θ (S D) hθ0) as t0.
  pose proof (sum_range_nonneg q (S D) (fun i _ => hq0 i)) as s0.
  refine (Rle_trans _ (pow θ (S D) * (M - sum_range q (S D))) _ _ _).
  - refine (Un_cv_le _ _ _ _ (cv_cvabs _ _ (infinite_sum_tail p L hp (S D)))
              (CV_scal (pow θ (S D)) _ _ (infinite_sum_tail q M hq (S D))) (fun m => _)).
    refine (Rle_trans _ _ _ (sum_f_R0_abs_le _ _) _).
    rewrite <- sum_f_R0_scal. apply sum_Rle; intros k _.
    refine (Rle_trans _ _ _ (hpq _) _). rewrite pow_plus.
    pose proof (pow_le_one θ k hθ0 hθ1) as t1. pose proof (hq0 (k + S D)%nat) as q1.
    pose proof (Rmult_le_compat_r _ _ _ q1 (Rmult_le_compat_r _ _ _ t0 t1)) as h.
    apply (Rle_trans _ _ _ h). apply Rle_of_path. cring_paths.
  - apply Rmult_le_compat_l; [exact t0 | linarith].
Qed.

End Classical.
