(** Finite sums over the reals in the shape of Rocq Stdlib's PartSum:
    [sum_f_R0 f N] is [f 0 + ... + f N], defined as [sum_range f (S N)],
    and the Stdlib-named lemmas the StatProofBook route uses, each one
    application of Hierarchy/RangeSum. The vocabulary table of the
    porting workflow sends Stdlib's [sum_f_R0] here.

    Original; the names are Stdlib's Reals.PartSum (tech5, sum_eq,
    plus_sum, minus_sum, scal_sum, sum_cte, cond_pos_sum, sum_Rle,
    decomp_sum), nothing is copied; [sum_f_R0_scal],
    [sum_f_R0_nonneg_bounded] and [sum_nonneg_zero_le] are the route's
    own three additions.

    Contents:
    1. [sum_f_R0] and its recursion
    2. Extension, linearity, the constant sum
    3. Order

    Layer: Reals.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring OrderedRing
  RangeSum.
From Quince.Reals Require Import Axioms.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. The sum and its recursion *)

Definition sum_f_R0 (f : nat -> R) (N : nat) : R := sum_range f (S N).

Definition tech5 (f : nat -> R) (N : nat) : sum_f_R0 f (S N) = sum_f_R0 f N + f (S N)
  := idpath.

Example sum_f_R0_zero (f : nat -> R) : sum_f_R0 f O = 0 + f O := idpath.

Lemma decomp_sum (f : nat -> R) (N : nat) (h : (0 < N)%nat)
  : sum_f_R0 f N = f O + sum_f_R0 (fun i => f (S i)) (nat_pred N).
Proof.
  destruct N as [| M].
  - elim (not_lt_zero_r _ h).
  - exact (fold_range_shift f (S M)).
Qed.

(** * 2. Extension, linearity, the constant sum *)

Definition sum_eq (f g : nat -> R) (N : nat) (h : forall i, (i <= N)%nat -> f i = g i)
  : sum_f_R0 f N = sum_f_R0 g N
  := fold_range_ext plus zero f g (S N) (fun i p => h i (leq_pred' p)).

Definition plus_sum (f g : nat -> R) (N : nat)
  : sum_f_R0 (fun i => f i + g i) N = sum_f_R0 f N + sum_f_R0 g N
  := fold_range_op f g (S N).

Definition minus_sum (f g : nat -> R) (N : nat)
  : sum_f_R0 (fun i => f i - g i) N = sum_f_R0 f N - sum_f_R0 g N
  := sum_range_minus f g (S N).

Definition scal_sum (f : nat -> R) (N : nat) (x : R)
  : x * sum_f_R0 f N = sum_f_R0 (fun i => f i * x) N
  := Rmult_comm x _ @ sum_range_mult_r x f (S N).

Definition sum_f_R0_scal (f : nat -> R) (N : nat) (c : R)
  : sum_f_R0 (fun i => c * f i) N = c * sum_f_R0 f N
  := (sum_range_mult_l c f (S N))^.

Definition sum_cte (x : R) (N : nat) : sum_f_R0 (fun _ => x) N = x * INR (S N)
  := sum_range_const x (S N) @ Rmult_comm _ x @ ap (mult x) (INR_of_nat (S N))^.

(** * 3. Order *)

Definition cond_pos_sum (f : nat -> R) (N : nat) (h : forall n, 0 ≤ f n) : 0 ≤ sum_f_R0 f N
  := sum_range_nonneg f (S N) (fun i _ => h i).

Definition sum_f_R0_nonneg_bounded (f : nat -> R) (N : nat)
  (h : forall i, (i <= N)%nat -> 0 ≤ f i)
  : 0 ≤ sum_f_R0 f N
  := sum_range_nonneg f (S N) (fun i p => h i (leq_pred' p)).

(** Non-negative terms summing to [0] all vanish. *)
Definition sum_nonneg_zero_le (f : nat -> R) (n : nat)
  (h : forall i, (i <= n)%nat -> 0 ≤ f i) (z : sum_f_R0 f n = 0)
  (i : nat) (p : (i <= n)%nat)
  : f i = 0
  := sum_range_nonneg_zero f (S n) (fun j q => h j (leq_pred' q)) z i (leq_succ p).

Definition sum_Rle (f g : nat -> R) (N : nat) (h : forall n, (n <= N)%nat -> f n ≤ g n)
  : sum_f_R0 f N ≤ sum_f_R0 g N
  := sum_range_le f g (S N) (fun i p => h i (leq_pred' p)).

End Classical.
