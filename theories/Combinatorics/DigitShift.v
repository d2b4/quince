(** Shifted digit families in base [r]: [digit_shift K e] is the
    family [e] moved up [K] places with [0] below, and [digit_unit x]
    is the digit [x] at place [0] and nothing else. Multiplying by [rᴷ]
    shifts the digits up [K] places ([base_val_shift]), a shifted unit
    has the value [x rᴷ] ([base_val_shift_unit]), zero digits past [N]
    change nothing ([base_val_extend]), and a factor multiplies every
    digit ([base_val_scale]). Combinatorics/SparseCipher builds the
    digits of a product of ciphers from them.

    Original. Moved from Combinatorics/SparseCipher on 2026-10-31
    (S4-17), where it served the reading of Larchey-Wendling and
    Forster, "Hilbert's tenth problem in Coq (extended version)",
    LMCS 18:1 (2022), arXiv 2003.04604v5, Appendix C.

    Contents:
    1. Shifted digit families
    2. Their values

    Layer: Combinatorics.
    Dependencies: Combinatorics BaseDigits, NatNormalize; HoTT Basics,
    Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Combinatorics Require Import BaseDigits NatNormalize.

Local Open Scope nat_scope.

(** * 1. Shifted digit families *)

(** [digit_shift K e]: the family [e] moved up [K] places, [0] below. *)
Fixpoint digit_shift (K : nat) (e : nat -> nat) : nat -> nat
  := match K with
     | O => e
     | S K => fun p => match p with O => O | S p => digit_shift K e p end
     end.

(** [digit_unit x]: the digit [x] at place [0] and nothing else. *)
Definition digit_unit (x p : nat) : nat := match p with O => x | S _ => O end.

Example digit_shift_example
  : (base_val 10 (digit_shift 2 S) 4, digit_unit 7 0, digit_unit 7 3) = (2100, 7, 0)
  := idpath.

Lemma digit_shift_lt (K : nat) (e : nat -> nat) (p : nat) (h : p < K) : digit_shift K e p = 0.
Proof.
  revert p h; induction K as [| K IH]; intros p h; [destruct (not_lt_zero_r _ h) |].
  destruct p as [| p]; [reflexivity |]. exact (IH p (leq_pred' h)).
Qed.

Lemma digit_shift_ge (K : nat) (e : nat -> nat) (p : nat) (h : K <= p)
  : digit_shift K e p = e (p - K).
Proof.
  revert p h; induction K as [| K IH]; intros p h; [cbn; rewrite nat_sub_zero_r; reflexivity |].
  destruct p as [| p]; [destruct (not_lt_zero_r _ h) |]. exact (IH p (leq_pred' h)).
Qed.

Lemma digit_shift_unit_ne (K x p : nat) (h : p <> K) : digit_shift K (digit_unit x) p = 0.
Proof.
  revert p h; induction K as [| K IH]; intros p h; destruct p as [| p].
  - destruct (h idpath).
  - reflexivity.
  - reflexivity.
  - exact (IH p (fun e => h (ap S e))).
Qed.

Lemma digit_shift_unit_eq (K x : nat) : digit_shift K (digit_unit x) K = x.
Proof. induction K as [| K IH]; [reflexivity | exact IH]. Qed.

(** * 2. Their values *)

Lemma base_val_zero (r N : nat) (d : nat -> nat) (h : forall i, d i = 0) : base_val r d N = 0.
Proof.
  revert d h; induction N as [| N IH]; intros d h; [reflexivity |].
  cbn [base_val]. rewrite (h 0), (IH _ (fun i => h (S i))). nat_norm.
Qed.

(** Multiplying by [rᴷ] shifts the digits up [K] places. *)
Lemma base_val_shift (r K N : nat) (e : nat -> nat)
  : nat_pow r K * base_val r e N = base_val r (digit_shift K e) (K + N).
Proof.
  induction K as [| K IH]; [cbn; nat_norm |].
  cbn [base_val digit_shift nat_add]. rewrite <- IH.
  change (nat_pow r (S K)) with (r * nat_pow r K). nat_norm.
Qed.

Lemma base_val_shift_unit (r K N x : nat) (h : K < N)
  : base_val r (digit_shift K (digit_unit x)) N = x * nat_pow r K.
Proof.
  revert N h; induction K as [| K IH]; intros N h; (destruct N as [| N];
    [destruct (not_lt_zero_r _ h) |]); cbn [base_val digit_shift].
  - rewrite (base_val_zero r N (fun i => digit_unit x (S i)) (fun i => idpath)).
    change (nat_pow r 0) with 1. cbn [digit_unit]. nat_norm.
  - rewrite (IH N (leq_pred' h)). change (nat_pow r (S K)) with (r * nat_pow r K). nat_norm.
Qed.

(** Zero digits past [N] change nothing. *)
Lemma base_val_extend (r N M : nat) (d : nat -> nat) (h : forall p, N <= p -> d p = 0)
  : base_val r d (N + M) = base_val r d N.
Proof.
  revert d h; induction N as [| N IH]; intros d h.
  - exact (base_val_zero r M d (fun p => h p (leq_zero_l p))).
  - cbn [base_val nat_add].
    rewrite (IH (fun i => d (S i)) (fun p hp => h (S p) (leq_succ hp))). reflexivity.
Qed.

Lemma base_val_scale (r N c : nat) (d : nat -> nat)
  : c * base_val r d N = base_val r (fun i => c * d i) N.
Proof.
  revert d; induction N as [| N IH]; intro d; [cbn; nat_norm |].
  cbn [base_val]. rewrite <- (IH (fun i => d (S i))). nat_norm.
Qed.
