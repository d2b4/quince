(** Numbers written in base [r] from a family of digits, and the
    digit-wise AND in base [r = 2ᵏ]. [base_val r d N] is [Σ_{i<N} dᵢ
    rⁱ], by recursion on [N] in Horner's form. For digits below [2ᵏ]
    the AND of two such numbers is the number of the digit-wise ANDs
    ([base_val_meet]), because the AND splits at [2ᵏ]
    ([nat_meet_block]); [+] acts digit by digit for any digits
    ([base_val_add]); and digits below [r] are unique
    ([base_val_unique]), so [a = b + c] and [c = a & b] can be read
    digit by digit ([base_val_add_iff], [base_val_meet_iff]).

    Original, following Larchey-Wendling and Forster, "Hilbert's tenth
    problem in Coq (extended version)", LMCS 18:1 (2022), arXiv
    2003.04604v5, Appendix C, pp. 35:39-35:40: the AND commutes with a
    sum of base-[r] digits at distinct places when every digit is below
    [r], for [r] a power of [2]. The source states it for digits at
    places [φ(i)] with [φ] injective; here the places are [0, …, N − 1]
    and a digit that is [0] fills each unused place.

    Contents:
    1. The AND by blocks
    2. Numbers from digits
    3. Reading a number digit by digit

    Layer: Combinatorics.
    Dependencies: Combinatorics BinaryMeet, NatCongruence,
    NatDivModLaws, NatDouble, NatNormalize; HoTT Basics, Types,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Combinatorics Require Import BinaryMeet NatCongruence NatDivModLaws NatDouble
  NatNormalize.

Local Open Scope nat_scope.

(** * 1. The AND by blocks *)

Lemma nat_meet_le_l (a b : nat) : nat_meet a b <= a.
Proof.
  revert b; induction a as [a IH] using nat_ind_strong; intro b.
  destruct (nat_parity a) as [[a' ea] | [a' ea]], (nat_parity b) as [[b' eb] | [b' eb]];
    destruct ea^, eb^.
  1, 2: destruct a' as [| a0]; [exact _ |].
  1: rewrite nat_meet_even_even. 2: rewrite nat_meet_even_odd.
  3: rewrite nat_meet_odd_even. 4: rewrite nat_meet_odd_odd.
  1, 2: exact (nat_double_leq _ _ (IH _ (nat_half_lt _) b')).
  - exact (leq_succ_r (nat_double_leq _ _ (IH _ (leq_succ (nat_le_double a')) b'))).
  - exact (leq_succ (nat_double_leq _ _ (IH _ (leq_succ (nat_le_double a')) b'))).
Qed.

Lemma nat_double_lt_odd {a b : nat} (l : S (nat_double a) < nat_double b) : a < b.
Proof. exact (nat_double_lt_inv _ _ (leq_succ_l l)). Qed.

Local Ltac nat_double_eq := rewrite ?nat_double_plus; nat_norm.

Lemma nat_double_block_even (a P y : nat)
  : nat_double a + nat_double P * y = nat_double (a + P * y).
Proof. nat_double_eq. Qed.

Lemma nat_double_block_odd (a P y : nat)
  : S (nat_double a) + nat_double P * y = S (nat_double (a + P * y)).
Proof. nat_double_eq. Qed.

(** Below [2ᵏ] and from [2ᵏ] on, the AND is taken separately. *)
Lemma nat_meet_block (k x y m n : nat) (hx : x < nat_pow 2 k) (hm : m < nat_pow 2 k)
  : nat_meet (x + nat_pow 2 k * y) (m + nat_pow 2 k * n)
    = nat_meet x m + nat_pow 2 k * nat_meet y n.
Proof.
  revert x m hx hm; induction k as [| k IH]; intros x m hx hm.
  - destruct (path_zero_leq_zero_r _ (leq_pred' hx))^, (path_zero_leq_zero_r _ (leq_pred' hm))^.
    cbn [nat_pow]. rewrite !nat_mul_one_l. reflexivity.
  - rewrite nat_pow_two_succ in hx, hm |- *. set (P := nat_pow 2 k) in *.
    destruct (nat_parity x) as [[x' ex] | [x' ex]], (nat_parity m) as [[m' em] | [m' em]];
      destruct ex^, em^;
      rewrite ?nat_double_block_even, ?nat_double_block_odd;
      rewrite ?nat_meet_even_even, ?nat_meet_even_odd, ?nat_meet_odd_even, ?nat_meet_odd_odd;
      rewrite IH by first [ exact (nat_double_lt_inv _ _ hx) | exact (nat_double_lt_odd hx)
                          | exact (nat_double_lt_inv _ _ hm) | exact (nat_double_lt_odd hm) ];
      nat_double_eq.
Qed.

(** [(3 + 4·5) & (2 + 4·7) = (3 & 2) + 4·(5 & 7) = 2 + 4·5]. *)
Example nat_meet_block_example : nat_meet (3 + 4 * 5) (2 + 4 * 7) = 2 + 4 * 5 := idpath.

(** * 2. Numbers from digits *)

(** [base_val r d N]: [d₀ + r·(d₁ + r·(⋯ + r·d_{N−1}))]. *)
Fixpoint base_val (r : nat) (d : nat -> nat) (N : nat) : nat
  := match N with
     | O => O
     | S N => d 0 + r * base_val r (fun i => d (S i)) N
     end.

Example base_val_example : base_val 10 (fun i => S i) 3 = 321 := idpath.

Lemma nat_mul_succ_r_add (r X : nat) : r * S X = r + r * X.
Proof. nat_norm. Qed.

Lemma base_val_lt (r N : nat) (d : nat -> nat) (hd : forall i, d i < r)
  : base_val r d N < nat_pow r N.
Proof.
  revert d hd; induction N as [| N IH]; intros d hd; [exact _ |].
  change (d 0 + r * base_val r (fun i => d (S i)) N < r * nat_pow r N).
  refine (leq_trans _ (nat_mul_l_monotone r (IH _ (fun i => hd (S i))))).
  rewrite nat_mul_succ_r_add. exact (nat_add_r_monotone _ (hd 0)).
Qed.

Lemma base_val_ext (r N : nat) (d e : nat -> nat) (h : forall i, i < N -> d i = e i)
  : base_val r d N = base_val r e N.
Proof.
  revert d e h; induction N as [| N IH]; intros d e h; [reflexivity |].
  cbn [base_val]. rewrite (h 0 _), (IH (fun i => d (S i)) (fun i => e (S i))).
  - reflexivity.
  - intros i hi. exact (h (S i) (leq_succ hi)).
Qed.

(** [+] acts digit by digit, carries included. *)
Lemma base_val_add (r N : nat) (d e : nat -> nat)
  : base_val r d N + base_val r e N = base_val r (fun i => d i + e i) N.
Proof.
  revert d e; induction N as [| N IH]; intros d e; [reflexivity |].
  cbn [base_val]. rewrite <- (IH (fun i => d (S i)) (fun i => e (S i))). nat_norm.
Qed.

(** In base [2ᵏ], the AND acts digit by digit when the digits are below [2ᵏ]. *)
Theorem base_val_meet (k N : nat) (d e : nat -> nat)
  (hd : forall i, d i < nat_pow 2 k) (he : forall i, e i < nat_pow 2 k)
  : nat_meet (base_val (nat_pow 2 k) d N) (base_val (nat_pow 2 k) e N)
    = base_val (nat_pow 2 k) (fun i => nat_meet (d i) (e i)) N.
Proof.
  revert d e hd he; induction N as [| N IH]; intros d e hd he; [reflexivity |].
  cbn [base_val]. rewrite (nat_meet_block k _ _ _ _ (hd 0) (he 0)).
  rewrite (IH _ _ (fun i => hd (S i)) (fun i => he (S i))). reflexivity.
Qed.

(** In base [4], digits [3, 2, 1] and [1, 2, 3] (lowest digit first) give
    [27 & 57 = 25], digits [1, 2, 1]. *)
Example base_val_meet_example
  : (nat_meet (base_val 4 (fun i => 3 - i) 3) (base_val 4 S 3),
     base_val 4 (fun i => nat_meet (3 - i) (S i)) 3) = (25, 25)
  := idpath.

(** * 3. Reading a number digit by digit *)

Lemma base_digit_unique {r x y X Y : nat} (hx : x < r) (hy : y < r)
  (e : x + r * X = y + r * Y)
  : (x = y) * (X = Y).
Proof.
  assert (exy : x = y) by exact (nat_cong_lt_eq (X; (Y; e)) hx hy).
  refine (exy, _). destruct exy.
  exact (isinj_nat_mul_l r (leq_trans (leq_succ (leq_zero_l x)) hx) _ _
           (isinj_nat_add_l x _ _ e)).
Qed.

(** Digits below [r] are unique. *)
Theorem base_val_unique (r N : nat) (d e : nat -> nat) (hd : forall i, d i < r)
  (he : forall i, e i < r) (h : base_val r d N = base_val r e N)
  : forall i, i < N -> d i = e i.
Proof.
  revert d e hd he h; induction N as [| N IH]; intros d e hd he h i hi.
  - destruct (not_lt_zero_r _ hi).
  - destruct (base_digit_unique (hd 0) (he 0) h) as [e0 et].
    destruct i as [| i]; [exact e0 |].
    exact (IH (fun i => d (S i)) (fun i => e (S i)) (fun i => hd (S i)) (fun i => he (S i)) et
             i (leq_pred' hi)).
Qed.

(** Parallel addition: with no carries, [a = b + c] digit by digit. *)
Theorem base_val_add_iff (r N : nat) (a b c : nat -> nat) (ha : forall i, a i < r)
  (hbc : forall i, b i + c i < r)
  : base_val r a N = base_val r b N + base_val r c N
    <-> (forall i, i < N -> a i = b i + c i).
Proof.
  rewrite base_val_add. split.
  - exact (base_val_unique r N a _ ha hbc).
  - exact (base_val_ext r N a _).
Qed.

(** Parallel AND: in base [2ᵏ], [c = a & b] digit by digit. *)
Theorem base_val_meet_iff (k N : nat) (c d e : nat -> nat)
  (hc : forall i, c i < nat_pow 2 k) (hd : forall i, d i < nat_pow 2 k)
  (he : forall i, e i < nat_pow 2 k)
  : base_val (nat_pow 2 k) c N
      = nat_meet (base_val (nat_pow 2 k) d N) (base_val (nat_pow 2 k) e N)
    <-> (forall i, i < N -> c i = nat_meet (d i) (e i)).
Proof.
  rewrite (base_val_meet k N d e hd he). split.
  - exact (base_val_unique _ N c _ hc (fun i => leq_trans (leq_succ (nat_meet_le_l _ _)) (hd i))).
  - exact (base_val_ext _ N c _).
Qed.
