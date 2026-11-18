(** The geometric series: the finite sum [sum_f_R0 (pow x) n] times
    [x - 1] telescopes to [pow x (S n) - 1] ([GP_finite]); off [x = 1]
    the finite sum is [(1 - pow x (S n)) / (1 - x)] ([GP_sum]); and for
    [Rabs x < 1] the series sums to [/ (1 - x)] ([GP_infinite]).

    Original. The statements follow Rocq Stdlib's Rfunctions.v
    ([GP_finite]), PartSum.v ([tech3]) and Rseries.v ([GP_infinite]) in
    name; nothing is copied.

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Order Inequalities Abs Pow Sum.
From Quince.Analysis Require Import Sequences LimitAlgebra Series PowLimit.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Lemma GP_finite (x : R) (n : nat)
  : sum_f_R0 (fun i => pow x i) n * (x - 1) = pow x (S n) - 1.
Proof.
  induction n as [| n IH].
  - cbn. cring_paths.
  - transitivity ((sum_f_R0 (fun i => pow x i) n + pow x (S n)) * (x - 1)).
    1: reflexivity.
    refine (_ @ ap (fun w => w + pow x (S n) * (x - one)) IH @ _).
    + cring_paths.
    + change (pow x (S (S n))) with (x * pow x (S n)). cring_paths.
Qed.

Lemma GP_sum (x : R) (n : nat)
  : x <> 1 -> sum_f_R0 (fun i => pow x i) n = (1 - pow x (S n)) / (1 - x).
Proof.
  intro Hx.
  assert (Hne : 1 - x <> 0).
  { intro e. apply Hx. refine (_ @ ap (fun w => one - w) e @ _); cring_paths. }
  assert (E : sum_f_R0 (fun i => pow x i) n * (1 - x) = 1 - pow x (S n)).
  { refine (_ @ ap (fun w => - w) (GP_finite x n) @ _); cring_paths. }
  transitivity (sum_f_R0 (fun i => pow x i) n * ((1 - x) * / (1 - x))).
  { rewrite (Rinv_l (1 - x) Hne). cring_paths. }
  refine (_ @ ap (fun w => w * / (one - x)) E). cring_paths.
Qed.

Lemma GP_infinite (x : R) : Rabs x < 1 -> infinite_sum (fun i => pow x i) (/ (1 - x)).
Proof.
  intro Hx.
  destruct (Rabs_def2 x 1 Hx) as [Hx1 _].
  assert (Hne : x <> 1) by (intro e; exact (Rlt_irrefl x (Rlt_rewrite_r e^ Hx1))).
  refine (Un_cv_ext (fun n => / (1 - x) * (1 - pow x (S n))) _ _
            (fun n => Rmult_comm _ _ @ (GP_sum x n Hne)^) _).
  refine (transport (fun w => Un_cv _ w) _
            (CV_scal (/ (1 - x)) _ _ (CV_minus (fun _ => 1) _ 1 0 (Un_cv_const 1)
               (Un_cv_shift_S _ 0 (pow_lt_1_zero x Hx))))).
  cring_paths.
Qed.

End Classical.
