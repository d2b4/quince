(** The Fejér mean of any function is a combination of the first [2 N + 1] functions of
    the trigonometric system, whose coefficients [pad_coef] pad with zeros.

    Original over [Fourier/PartialSums].

    Contents:
    1. Padding coefficients with zeros
    2. The mean is a trigonometric polynomial
    3. Examples

    Layer: Fourier.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations RangeSum CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Fourier Require Import RiemannLebesgue TrigFunctions PartialSums.

Local Open Scope hierarchy_scope.

(** * 1. Padding coefficients with zeros *)


Definition pad_coef (a : nat -> R) (M n : nat) : R
  := match dec (n < M)%nat with
     | inl _ => a n
     | inr _ => 0
     end.

Lemma pad_coef_lt (a : nat -> R) (M n : nat) (l : (n < M)%nat) : pad_coef a M n = a n.
Proof.
  unfold pad_coef. destruct (dec (n < M)%nat) as [_ | k]; [reflexivity | exact (Empty_rec (k l))].
Qed.

Lemma pad_coef_ge (a : nat -> R) (M n : nat) (l : (M <= n)%nat) : pad_coef a M n = 0.
Proof.
  unfold pad_coef. destruct (dec (n < M)%nat) as [k | _]; [| reflexivity].
  exact (Empty_rec (lt_irrefl n (leq_trans k l))).
Qed.

Lemma pad_coef_sum (a t : nat -> R) (M K : nat) (hK : (K <= M)%nat)
  : sum_range (fun n => pad_coef a M n * t n) K = sum_range (fun n => a n * t n) K.
Proof.
  induction K as [| K IH]; [reflexivity |].
  rewrite !sum_range_succ, (IH (leq_trans (leq_succ_r (leq_refl K)) hK)), (pad_coef_lt a M K hK).
  reflexivity.
Qed.

Lemma pad_coef_sum_ge `{lem : ExcludedMiddle} `{ua : Univalence}
    (a t : nat -> R) (N M : nat) (h : (N <= M)%nat)
  : sum_range (fun n => pad_coef a N n * t n) M = sum_range (fun n => a n * t n) N.
Proof.
  induction h as [| M h IH].
  - exact (pad_coef_sum a t N N (leq_refl N)).
  - rewrite sum_range_succ, IH, (pad_coef_ge a N M h). cring_paths.
Qed.

(** * 2. The mean is a trigonometric polynomial *)

Section Polynomial.

  Lemma sum_partial_trig `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (N : nat)
    : {a : nat -> R & forall x, sum_range (fun k => fourier_partial f k x) (S N)
         = trig_sum a (S (N + N))%nat x}.
  Proof.
    induction N as [| N [a IH]].
    - exists (fourier_coef f). intros x.
      change (0 + (0 + fourier_coef f 0 * trig 0 x) = 0 + fourier_coef f 0 * trig 0 x).
      cring_paths.
    - exists (fun n => pad_coef a (S (N + N))%nat n + fourier_coef f n). intros x.
      rewrite sum_range_succ, IH.
      unfold fourier_partial at 1. unfold trig_sum.
      change (S (S N + S N))%nat with (S (S (N + S N)))%nat. rewrite nat_add_succ_r.
      assert (e : (fun n => (pad_coef a (S (N + N))%nat n + fourier_coef f n) * trig n x)
                  = (fun n => pad_coef a (S (N + N))%nat n * trig n x
                              + fourier_coef f n * trig n x)).
      { apply path_forall. intros n. cring_paths. }
      rewrite e, sum_range_plus. apply (ap (fun u => u + _)).
      rewrite (sum_range_succ (fun n => pad_coef a (S (N + N))%nat n * trig n x) (S (S (N + N)))),
        (sum_range_succ (fun n => pad_coef a (S (N + N))%nat n * trig n x) (S (N + N))),
        (pad_coef_sum a (fun n => trig n x) _ _ (leq_refl _)),
        (pad_coef_ge a _ (S (N + N))%nat (leq_refl _)),
        (pad_coef_ge a _ (S (S (N + N)))%nat (leq_succ_r (leq_refl _))).
      cring_paths.
  Qed.

  Theorem fejer_mean_trig `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (N : nat)
    : {a : nat -> R & forall x, fejer_mean f N x = trig_sum a (S (N + N))%nat x}.
  Proof.
    destruct (sum_partial_trig f N) as [a e].
    exists (fun n => / INR (S N) * a n). intros x.
    unfold fejer_mean. rewrite (e x). unfold trig_sum. rewrite sum_range_mult_l.
    apply sum_range_ext. intros n _. cring_paths.
  Qed.

End Polynomial.

(** * 3. Examples *)

Example pad_coef_at (a : nat -> R) : pad_coef a 1%nat 0%nat = a 0%nat := idpath.

Example pad_coef_beyond (a : nat -> R) : pad_coef a 1%nat 1%nat = 0 := idpath.
