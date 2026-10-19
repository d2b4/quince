(** The series [Σ 1/(k + 1)²] converges. Its terms are bounded by twice
    the terms of the telescoping series [Σ (1/(k + 1) - 1/(k + 2))],
    whose partial sums are [1 - 1/(n + 2)] and tend to [1]; comparison
    gives the convergence. Used by the strong law of large numbers, whose
    tail bounds are of order [1/K²].

    Original.

    Layer: Analysis.
    Dependencies: Analysis Sequences, LimitAlgebra, LimitOrder, Series,
    AbsoluteSeries; Numbers Linarith; Reals Axioms, Ring, Order,
    Inequalities, Abs, Sum; Hierarchy Operations, Notations, Orders,
    OrderedRing; HoTT Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs Sum.
From Quince.Analysis Require Import Sequences LimitAlgebra LimitOrder Series AbsoluteSeries.
From Quince.Numbers Require Import Linarith.
From Stdlib Require Import Setoid Morphisms Ring Field.
Local Open Scope hierarchy_scope.

Lemma telescope_sum (n : nat)
  : sum_f_R0 (fun k => / INR (S k) - / INR (S (S k))) n = 1 - / INR (S (S n)).
Proof.
  induction n as [| n IH].
  - change (0 + (/ INR 1 - / INR 2) = 1 - / INR 2).
    assert (e : INR 1 = 1) by (cbn; ring_paths). rewrite e. field_paths.
    split; [exact (Rlt_Req_neq' _ (INR_S_pos 1)) | exact (Rlt_Req_neq' _ Rlt_0_1)].
  - change (sum_f_R0 (fun k => / INR k.+1 - / INR k.+2) n + (/ INR n.+2 - / INR n.+3)
            = 1 - / INR n.+3).
    rewrite IH. ring_paths.
Qed.

Lemma inverse_square_le (k : nat)
  : / (INR (S k) * INR (S k)) ≤ 2 * (/ INR (S k) - / INR (S (S k))).
Proof.
  change (INR k.+2) with (1 + INR k.+1).
  pose proof (INR_S_pos k) as pa. set (a := INR k.+1) in *.
  assert (a1 : 1 ≤ a) by (unfold a; change (1 ≤ 1 + INR k); pose proof (INR_nonneg k); linarith).
  (* the difference is [(a - 1) / (a² (1 + a))] *)
  assert (e : 2 * (/ a - / (1 + a)) - / (a * a) = (a - 1) * / (a * a * (1 + a))).
  { field_paths. split; refine (Rlt_Req_neq' _ _); [change (0 < 1 + a); linarith | exact pa]. }
  assert (q : 0 ≤ (a - 1) * / (a * a * (1 + a))).
  { refine (Rmult_le_pos _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ _))); [linarith |].
    refine (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ pa pa) _). linarith. }
  rewrite <- e in q. generalize dependent (/ (a * a)). generalize (/ a). generalize (/ (1 + a)).
  intros u v w _ q. linarith.
Qed.

Lemma telescope_infinite_sum
  : infinite_sum (fun k => / INR (S k) - / INR (S (S k))) 1.
Proof.
  unfold infinite_sum.
  refine (Un_cv_ext _ _ _ (fun n => (telescope_sum n)^) _).
  refine (transport (Un_cv _) _ (CV_minus _ _ _ _ (Un_cv_const 1)
                                   (Un_cv_shift_S _ _ Un_cv_inv_INR))).
  ring_paths.
Qed.

Theorem inverse_squares_summable
  : {s : R & infinite_sum (fun k => / (INR (S k) * INR (S k))) s}.
Proof.
  refine (sum_cv_compare _ (fun k => 2 * (/ INR (S k) - / INR (S (S k)))) _ (2 * 1)
            (infinite_sum_scal 2 _ _ telescope_infinite_sum)).
  intro k. rewrite Rabs_pos_eq.
  - exact (inverse_square_le k).
  - exact (Rlt_le_incl _ _ (Rinv_pos _ (Rmult_lt_0_compat _ _ (INR_S_pos k) (INR_S_pos k)))).
Qed.
