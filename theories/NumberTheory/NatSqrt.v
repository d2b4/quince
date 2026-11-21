(** The integer square root. [nat_sqrt n] is the [r] with
    [r² ≤ n < (r + 1)²], computed by stepping [n] up from [0]: the root
    of [n + 1] is [r + 1] when [(r + 1)² ≤ n + 1], else [r]. A prime is
    not a square, so its root [r] has [r² < p].

    Original. [Nat.sqrt] with Mathlib's [Nat.sqrt_le'] and
    [Nat.lt_succ_sqrt'] (Mathlib.Data.Nat.Sqrt, read at [56a00585]) is
    the statement, with [r · r] for [r ^ 2]; [Nat.sqrt] itself is
    defined upstream of Mathlib, not in that module, and its definition
    is not followed.

    Contents:
    1. The root
    2. Its bounds
    3. The root of a prime

    Layer: NumberTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Combinatorics Require Import NatDivision.

Local Open Scope nat_scope.

(** * 1. The root *)

(** One step: from the root [r] of [k] to the root of [k + 1]. *)
Definition nat_sqrt_step (k r : nat) : nat := if dec (S r * S r <= S k) then S r else r.

Fixpoint nat_sqrt (n : nat) : nat
  := match n with
     | O => O
     | S k => nat_sqrt_step k (nat_sqrt k)
     end.

(** The roots of [0, 1, 3, 4, 15, 16, 17] are [0, 1, 1, 2, 3, 4, 4]. *)
Example nat_sqrt_small
  : (nat_sqrt 0, nat_sqrt 1, nat_sqrt 3, nat_sqrt 4, nat_sqrt 15, nat_sqrt 16, nat_sqrt 17)
    = (0, 1, 1, 2, 3, 4, 4) := idpath.

(** * 2. Its bounds *)

Lemma nat_sqrt_spec (n : nat)
  : (nat_sqrt n * nat_sqrt n <= n) * (n < S (nat_sqrt n) * S (nat_sqrt n)).
Proof.
  induction n as [| k [l u]].
  - exact (leq_refl 0, _).
  - cbn [nat_sqrt]. unfold nat_sqrt_step.
    destruct (dec (S (nat_sqrt k) * S (nat_sqrt k) <= S k)) as [c | c].
    + split; [exact c |]. refine (leq_trans (leq_succ u) _).
      exact (leq_trans (nat_mul_l_strictly_monotone (S (nat_sqrt k)) (leq_succ (leq_zero_l _))
                          (leq_refl (S (S (nat_sqrt k)))))
               (nat_mul_monotone (leq_succ_r (leq_refl _)) (leq_refl _))).
    + exact (leq_succ_r l, fst gt_iff_not_leq c).
Qed.

Definition nat_sqrt_le (n : nat) : nat_sqrt n * nat_sqrt n <= n := fst (nat_sqrt_spec n).

Definition lt_succ_nat_sqrt (n : nat) : n < S (nat_sqrt n) * S (nat_sqrt n)
  := snd (nat_sqrt_spec n).

(** * 3. The root of a prime *)

(** A prime is not a square: [r · r = p] makes [r] a divisor, so [1] or
    [p], and neither squares to [p]. *)
Lemma prime_not_square (p : Prime) (r : nat) : r * r <> p.
Proof.
  intro e. destruct (@isprime p _ r (r; e)) as [c | c].
  - destruct c^. exact (lt_irrefl 1 (transport (fun w => 1 < w) e^ gt_one_isprime)).
  - rewrite c in e. refine (lt_irrefl _ (transport (fun w => p < w) e _)).
    refine (transport (fun w => w < p * p) (nat_mul_one_r p) _).
    exact (nat_mul_l_strictly_monotone p (leq_trans _ (gt_one_isprime (n := p))) gt_one_isprime).
Qed.

Lemma nat_sqrt_prime_lt (p : Prime) : nat_sqrt p * nat_sqrt p < p.
Proof.
  destruct (equiv_leq_lt_or_eq (nat_sqrt_le p)) as [l | e]; [exact l |].
  elim (prime_not_square p _ e).
Qed.
