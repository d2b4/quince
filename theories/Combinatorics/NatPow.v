(** Powers on the naturals and the order: [nat_pow n k] is positive for
    [0 < n] ([nat_pow_pos]), monotone in the exponent for [0 < n]
    ([nat_pow_le_exp]) and strictly for [1 < n] ([nat_pow_lt_exp]),
    strictly monotone in the base for a positive exponent
    ([nat_pow_lt_base]), and above its exponent for [1 < n]
    ([nat_lt_pow]). The kernel's Spaces.Nat.Core has the weak
    monotonicity ([nat_pow_l_monotone], [nat_pow_r_monotone]); the
    first is [nat_pow_le_exp] with the base written [k.+1], and the
    kernel has none of the others. The base-2 instances, which the ciphers of
    Combinatorics/SparseCipher and Logic/DioCipher use throughout, are
    [nat_pow_two_pos], [nat_pow_two_lt] and [nat_lt_pow_two].

    Original. The general lemmas were Logic/DioPow's and the base-2
    ones Combinatorics/SparseCipher's and CipherNat's, until 2026-10-31
    (fixing S4-15).

    Contents:
    1. Powers and the order
    2. Base two

    Layer: Combinatorics.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Spaces.Nat.Core.

Local Open Scope nat_scope.

(** * 1. Powers and the order *)

Example nat_pow_example : (nat_pow 3 4, nat_pow 2 10) = (81, 1024) := idpath.

Lemma nat_pow_pos (n k : nat) (hn : 0 < n) : 0 < nat_pow n k.
Proof.
  destruct n as [|n]; [destruct (not_lt_zero_r _ hn) |].
  exact (nat_pow_l_monotone n (leq_zero_l k)).
Qed.

Lemma nat_pow_le_exp (n k w : nat) (hn : 0 < n) (h : k <= w) : nat_pow n k <= nat_pow n w.
Proof.
  destruct n as [|n]; [destruct (not_lt_zero_r _ hn) |].
  exact (nat_pow_l_monotone n h).
Qed.

Lemma nat_pow_lt_base (n m k : nat) (h : n < m) : nat_pow n (S k) < nat_pow m (S k).
Proof.
  refine (lt_leq_lt_trans (nat_mul_l_monotone n (nat_pow_r_monotone k (leq_succ_l h))) _).
  exact (nat_mul_r_strictly_monotone _ (nat_pow_pos m k (lt_leq_lt_trans (leq_zero_l n) h)) h).
Qed.

Lemma nat_pow_lt_exp (n i j : nat) (hn : 1 < n) (h : i < j) : nat_pow n i < nat_pow n j.
Proof.
  refine (lt_lt_leq_trans _ (nat_pow_le_exp n (S i) j (leq_succ_l hn) h)).
  change (nat_pow n (S i)) with (n * nat_pow n i).
  refine (transport (fun t => t < _) (nat_mul_one_l _) _).
  exact (nat_mul_r_strictly_monotone _ (nat_pow_pos n i (leq_succ_l hn)) hn).
Qed.

Lemma nat_le_pow (n k : nat) (hk : 0 < k) : n <= nat_pow n k.
Proof.
  destruct n as [|n]; [exact (leq_zero_l _) |].
  refine (leq_trans _ (nat_pow_le_exp (S n) 1 k (leq_succ (leq_zero_l n)) hk)).
Qed.

Lemma nat_lt_pow (n k : nat) (hn : 1 < n) : k < nat_pow n k.
Proof.
  induction k as [|k IH]; [exact (leq_refl 1) |].
  exact (lt_leq_lt_trans IH (nat_pow_lt_exp n k (S k) hn (leq_refl _))).
Qed.

(** * 2. Base two *)

Lemma nat_pow_two_pos (n : nat) : 0 < nat_pow 2 n.
Proof. exact (nat_pow_pos 2 n (leq_succ_r (leq_refl 1))). Qed.

Lemma nat_pow_two_lt {i j : nat} (h : i < j) : nat_pow 2 i < nat_pow 2 j.
Proof. exact (nat_pow_lt_exp 2 i j (leq_refl 2) h). Qed.

Lemma nat_lt_pow_two (n : nat) : n < nat_pow 2 n.
Proof. exact (nat_lt_pow 2 n (leq_refl 2)). Qed.
