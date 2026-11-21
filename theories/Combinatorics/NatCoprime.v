(** Coprime natural numbers. Gauss's lemma: if [gcd n m = 1] and
    [n | m k] then [n | k], from Bézout's identity. Two coprime divisors
    of [k] have their product dividing [k], since their least common
    multiple is the product. A number coprime to [m] and to [l] is
    coprime to [m l], hence to every power of a number it is coprime
    to; a number coprime to a prime [p] is one [p] does not divide. The
    cofactors [n / gcd n m] and [m / gcd n m] are coprime when the gcd
    is positive.

    Original. Gauss's lemma is one direction of Mathlib's
    [Nat.Coprime.dvd_mul_left] (line 110), and the product of coprime
    divisors comes from [Nat.Coprime.lcm_eq_mul] (line 99), both in
    Data/Nat/GCD/Basic.lean, read at [56a00585]; coprimality is stated
    as [nat_gcd n m = 1]. The other statements are the textbook ones;
    nothing is copied.

    Contents:
    1. Gauss's lemma
    2. Products and powers
    3. The cofactors of the gcd

    Layer: Combinatorics.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Combinatorics Require Import NatDivision.

Local Open Scope nat_scope.

(** * 1. Gauss's lemma *)

(** The only divisor of [1] is [1]. *)
Lemma nat_divides_one_r (d : nat) (h : (d | 1)) : d = 1.
Proof. exact (nat_divides_antisym d 1 h (nat_divides_one_l d)). Qed.

Theorem nat_coprime_divides_mul (n m k : nat) (c : nat_gcd n m = 1) (d : (n | m * k)) : (n | k).
Proof.
  destruct (nat_bezout n m) as [[a [b q]] | [a [b q]]]; rewrite c in q.
  - apply (nat_divides_add_l n k (b * m * k)).
    + rewrite <- nat_mul_assoc. exact (nat_divides_mul_r b d).
    + refine (transport (fun w => (n | w))
                (nat_dist_r 1 _ k @ ap (fun w => w + _) (nat_mul_one_l k)) _).
      rewrite <- q, <- nat_mul_assoc. exact (nat_divides_mul_r a (nat_divides_mul_l' _ _)).
  - apply (nat_divides_add_l n k (b * n * k)).
    + rewrite (nat_mul_comm b n), <- nat_mul_assoc. exact (nat_divides_mul_l' _ _).
    + refine (transport (fun w => (n | w))
                (nat_dist_r 1 _ k @ ap (fun w => w + _) (nat_mul_one_l k)) _).
      rewrite <- q, <- nat_mul_assoc. exact (nat_divides_mul_r a d).
Qed.

(** * 2. Products and powers *)

Theorem nat_coprime_mul_divides (n m k : nat) (c : nat_gcd n m = 1)
  (dn : (n | k)) (dm : (m | k)) : (n * m | k).
Proof.
  refine (transport (fun w => (w | k)) _ (nat_divides_l_lcm n m k dn dm)).
  unfold nat_lcm. rewrite c. exact (ap (nat_mul n) (nat_div_one_r m)).
Qed.

Lemma nat_coprime_mul_r (n m l : nat) (cm : nat_gcd n m = 1) (cl : nat_gcd n l = 1)
  : nat_gcd n (m * l) = 1.
Proof.
  apply nat_divides_one_r. rewrite <- cl. apply nat_divides_r_gcd. 1: exact _.
  apply (nat_coprime_divides_mul _ m). 2: exact _.
  apply nat_divides_one_r. rewrite <- cm. apply nat_divides_r_gcd. 2: exact _.
  exact (nat_divides_trans (nat_divides_l_gcd_l _ m) (nat_divides_l_gcd_l n _)).
Qed.

Lemma nat_coprime_pow_r (n p : nat) (c : nat_gcd n p = 1) (k : nat)
  : nat_gcd n (nat_pow p k) = 1.
Proof.
  induction k as [| k IH]. 1: exact (nat_gcd_one_r n).
  exact (nat_coprime_mul_r n p _ c IH).
Qed.

(** A number the prime [p] does not divide is coprime to [p]. *)
Lemma nat_coprime_prime_r (p : Prime) (n : nat) (nd : ~ (p | n)) : nat_gcd n p = 1.
Proof. exact (nat_gcd_comm _ _ @ snd (nat_coprime_iff_not_divides p n) nd). Qed.

(** * 3. The cofactors of the gcd *)

Theorem nat_coprime_cofactors (n m a b : nat) (hg : 0 < nat_gcd n m)
  (ha : a * nat_gcd n m = n) (hb : b * nat_gcd n m = m) : nat_gcd a b = 1.
Proof.
  apply nat_divides_one_r.
  assert (d : (nat_gcd a b * nat_gcd n m | nat_gcd n m)).
  { apply nat_divides_r_gcd.
    - refine (transport (fun w => (nat_gcd a b * nat_gcd n m | w)) ha _).
      exact (nat_divides_mul_monotone _ _ _ _ (nat_divides_l_gcd_l a b) (nat_divides_refl _)).
    - refine (transport (fun w => (nat_gcd a b * nat_gcd n m | w)) hb _).
      exact (nat_divides_mul_monotone _ _ _ _ (divides_l_nat_gcd_r a b) (nat_divides_refl _)). }
  destruct d as [t ht]. exists t.
  apply (isinj_nat_mul_r _ hg). refine (_ @ ht @ (nat_mul_one_l _)^).
  exact (nat_mul_assoc _ _ _)^.
Qed.

(** [4] and [9] are coprime, so [36] is divisible by their product. *)
Example nat_coprime_mul_divides_36 : (4 * 9 | 36)
  := nat_coprime_mul_divides 4 9 36 idpath (9; idpath) (4; idpath).
