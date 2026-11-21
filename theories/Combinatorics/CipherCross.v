(** The expansions (C.1) and (C.2) of two products of sparse ciphers,
    cross terms included. For [b = [b₁; …; bₙ]] and [c = [c₁; …; cₙ]],

    [bc = Σᵢ bᵢcᵢ r^(2ⁱ⁺¹) + Σ_{1 ≤ i < j ≤ n} (bᵢcⱼ + bⱼcᵢ) r^(2ⁱ+2ʲ)]

    with [b] and [c] the ciphers [cipher r b n] and [cipher r c n]. The
    digit family [cipher_cross b c n] is defined by recursion on [n], as
    [SparseCipher]'s [sparse] is; the product is [base_val] of it in any
    base ([cipher_mul_cross]); its digit at [2ⁱ⁺¹] is [bᵢcᵢ]
    ([cipher_cross_diag]), at [2ⁱ + 2ʲ] for [i < j] it is [bᵢcⱼ + bⱼcᵢ]
    ([cipher_cross_pair]), and every other digit is [0]
    ([cipher_cross_other]). With the cross sums below [r] every digit
    is below [r] ([cipher_cross_lt]), so the expansion is the base-[r]
    representation of the product; for [r = 2^(4q)] and components below
    [2^q] this holds ([cipher_cross_pow_lt]). (C.1) is the case [c =
    [1; …; 1]], whose cipher is [u] ([cipher_cross_ones_pair]: the cross
    digit is [aᵢ + aⱼ]).

    Original, following Larchey-Wendling and Forster, "Hilbert's tenth
    problem in Coq (extended version)", LMCS 18:1 (2022), arXiv
    2003.04604v5, Appendix C: equations (C.1) and (C.2), p. 35:39, and
    the base [r = 2^(4q)], p. 35:38. The source writes the sums and
    leaves implicit that they are base-[r] representations; here the
    digits are a function of the place, and the places [2ⁱ + 2ʲ] are
    shown to carry exactly these digits, which the source does not
    prove. [cipher_mul_digits] in [Combinatorics/SparseCipher] builds the
    same family inside its proof and keeps only its digits at [2ⁱ⁺¹].

    Contents:
    1. The digits of a product
    2. The product as their base-r value
    3. The digit at each place
    4. Digits below r

    Layer: Combinatorics.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Spaces.Nat.Core.
From Quince.Combinatorics Require Import NatPow BaseDigits NatDouble NatNormalize
  DigitShift SparseCipher CipherMask.

Local Open Scope nat_scope.

(** * 1. The digits of a product *)

(** [cipher_cross b c n]: the digits of [cipher r b n · cipher r c n].
    Going from [n] to [n + 1] adds [c_{n+1}·b + b_{n+1}·c'] shifted to
    the place [2ⁿ⁺¹], where [b] has [n] components and [c'] has [n + 1]:
    the product [(X + βR)(Y + γR) = XY + R(γX + β(Y + γR))] with [R =
    r^(2ⁿ⁺¹)]. *)
Fixpoint cipher_cross (b c : nat -> nat) (n : nat) : nat -> nat
  := match n with
     | O => fun _ => O
     | S n => fun p => cipher_cross b c n p
                + digit_shift (nat_pow 2 (S n))
                    (fun s => c (S n) * sparse b n s + b (S n) * sparse c (S n) s) p
     end.

(** With [b = c = [1; 2]]: [1·1] at the place [4], [1·2 + 2·1] at [6],
    [2·2] at [8], and [0] at [5]. *)
Example cipher_cross_example
  : (cipher_cross (fun i => i) (fun i => i) 2 4, cipher_cross (fun i => i) (fun i => i) 2 6,
     cipher_cross (fun i => i) (fun i => i) 2 8, cipher_cross (fun i => i) (fun i => i) 2 5)
    = (1, 4, 4, 0) := idpath.

(** The digits vanish above the place [2ⁿ⁺¹]. *)
Lemma cipher_cross_above (b c : nat -> nat) (n p : nat)
  : nat_pow 2 (S n) < p -> cipher_cross b c n p = 0.
Proof.
  revert p; induction n as [|n IH]; intros p hp; [reflexivity |].
  set (K := nat_pow 2 (S n)) in *.
  assert (eKK : nat_pow 2 (S (S n)) = K + K)
    by exact (nat_pow_two_succ (S n) @ nat_double_plus K).
  rewrite eKK in hp.
  assert (l : K < p) by exact (lt_leq_lt_trans (leq_add_r K K) hp).
  cbn [cipher_cross]. rewrite (IH p l), (digit_shift_ge K _ p (leq_succ_l l)).
  pose proof (lt_moveL_nV K hp) as h.
  rewrite (sparse_above b n _ (lt_trans (nat_pow_two_lt (leq_refl _)) h)),
    (sparse_above c (S n) _ h). nat_norm.
Qed.

(** Up to the place [2ⁿ⁺¹], adding the component [n + 1] changes no
    digit. *)
Lemma cipher_cross_low (b c : nat -> nat) (n p : nat)
  : p <= nat_pow 2 (S n) -> cipher_cross b c (S n) p = cipher_cross b c n p.
Proof.
  intro hp. cbn [cipher_cross].
  destruct (leq_dichotomy (nat_pow 2 (S n)) p) as [l | l].
  - rewrite (digit_shift_ge _ _ p l), (leq_antisym hp l), nat_sub_cancel.
    rewrite !sparse_zero. nat_norm.
  - rewrite (digit_shift_lt _ _ p l). nat_norm.
Qed.

(** Above it, the digits are the new ones. *)
Lemma cipher_cross_high (b c : nat -> nat) (n s : nat)
  : 0 < s -> cipher_cross b c (S n) (nat_pow 2 (S n) + s)
             = c (S n) * sparse b n s + b (S n) * sparse c (S n) s.
Proof.
  intro hs. cbn [cipher_cross]. set (K := nat_pow 2 (S n)).
  assert (h : K < K + s).
  { destruct s as [|t]; [contradiction (not_lt_zero_r _ hs) |].
    rewrite nat_add_succ_r. exact (leq_succ (leq_add_r K t)). }
  rewrite (cipher_cross_above b c n _ h).
  rewrite (digit_shift_ge _ _ _ (leq_add_r _ _)), nat_add_sub_cancel_l.
  reflexivity.
Qed.

(** * 2. The product as their base-r value *)

(** [cipher r b n · cipher r c n] is the base-[r] value of
    [cipher_cross b c n], in every base [r]. *)
Theorem cipher_mul_cross (r : nat) (b c : nat -> nat) (n : nat)
  : cipher r b n * cipher r c n
    = base_val r (cipher_cross b c n) (S (nat_pow 2 (S n))).
Proof.
  induction n as [|n IH].
  - unfold cipher. rewrite !(base_val_zero r _ _ (fun i => idpath)). reflexivity.
  - assert (eXY : cipher r b (S n) * cipher r c (S n)
                  = cipher r b n * cipher r c n
                    + nat_pow r (nat_pow 2 (S n))
                      * (c (S n) * cipher r b n + b (S n) * cipher r c (S n))).
    { rewrite !cipher_succ. nat_norm. }
    pose (Z p := c (S n) * sparse b n p + b (S n) * sparse c (S n) p).
    assert (eZ : c (S n) * cipher r b n + b (S n) * cipher r c (S n)
                 = base_val r Z (S (nat_pow 2 (S n)))).
    { rewrite <- (cipher_extend r b n _ (leq_succ_l (nat_pow_two_lt (leq_refl _)))).
      unfold cipher. rewrite !base_val_scale, base_val_add. reflexivity. }
    rewrite eXY, eZ, IH, base_val_shift.
    set (K := nat_pow 2 (S n)) in *.
    assert (eKK : nat_pow 2 (S (S n)) = K + K)
      by exact (nat_pow_two_succ (S n) @ nat_double_plus K).
    rewrite <- (base_val_extend r (S K) K (cipher_cross b c n)
                  (fun p hp => cipher_cross_above b c n p hp)).
    rewrite eKK. change (S K + K) with (S (K + K)).
    rewrite <- (nat_add_succ_r K K). exact (base_val_add _ _ _ _).
Qed.

(** * 3. The digit at each place *)

Lemma nat_pow_two_add_le (i j n : nat)
  : i <= n -> j <= n -> nat_pow 2 i + nat_pow 2 j <= nat_pow 2 (S n).
Proof.
  intros hi hj. rewrite (nat_pow_two_succ n), nat_double_plus.
  exact (leq_trans (nat_add_r_monotone _ (nat_pow_l_monotone 1 hi))
           (nat_add_l_monotone _ (nat_pow_l_monotone 1 hj))).
Qed.

(** The cross digit: [bᵢcⱼ + bⱼcᵢ] at the place [2ⁱ + 2ʲ], [1 ≤ i < j ≤
    n]. *)
Lemma cipher_cross_pair (b c : nat -> nat) (n i j : nat)
  : 0 < i -> i < j -> j <= n
    -> cipher_cross b c n (nat_pow 2 i + nat_pow 2 j) = b i * c j + b j * c i.
Proof.
  intros hi hij hjn. induction n as [|n IH].
  - destruct (not_lt_zero_r _ (lt_lt_leq_trans hij hjn)).
  - destruct (leq_succ_dichotomy hjn) as [e | l].
    + destruct e^. rewrite (nat_add_comm (nat_pow 2 i)).
      rewrite (cipher_cross_high b c n _ (nat_pow_two_pos i)).
      rewrite (sparse_at b n i hi (leq_pred' hij)),
        (sparse_at c (S n) i hi (leq_succ_l hij)).
      nat_norm.
    + rewrite (cipher_cross_low b c n _
                 (nat_pow_two_add_le i j n (leq_trans (leq_succ_l hij) l) l)).
      exact (IH l).
Qed.

(** The digit [bᵢcᵢ] at the place [2ⁱ⁺¹], [1 ≤ i ≤ n]. *)
Lemma cipher_cross_diag (b c : nat -> nat) (n i : nat)
  : 0 < i -> i <= n -> cipher_cross b c n (nat_pow 2 (S i)) = b i * c i.
Proof.
  intros hi hin. rewrite (nat_pow_two_succ i), nat_double_plus.
  induction n as [|n IH].
  - destruct (not_lt_zero_r _ (lt_lt_leq_trans hi hin)).
  - destruct (leq_succ_dichotomy hin) as [e | l].
    + destruct e^.
      rewrite (cipher_cross_high b c n _ (nat_pow_two_pos _)).
      rewrite (sparse_above b n _ (nat_pow_two_lt (leq_refl _))).
      rewrite (sparse_at c (S n) (S n) hi (leq_refl _)). nat_norm.
    + rewrite (cipher_cross_low b c n _ (nat_pow_two_add_le i i n l l)).
      exact (IH l).
Qed.

(** Every place not of the form [2ⁱ + 2ʲ], [1 ≤ i ≤ j ≤ n], holds [0]. *)
Lemma cipher_cross_other (b c : nat -> nat) (n p : nat)
  : (forall i j, 0 < i -> i <= j -> j <= n -> p <> nat_pow 2 i + nat_pow 2 j)
    -> cipher_cross b c n p = 0.
Proof.
  intro h. induction n as [|n IH]; [reflexivity |].
  cbn [cipher_cross].
  rewrite (IH (fun i j hi hij hjn => h i j hi hij (leq_succ_r hjn))).
  set (K := nat_pow 2 (S n)).
  destruct (leq_dichotomy K p) as [l | l].
  2: { rewrite (digit_shift_lt _ _ p l). reflexivity. }
  rewrite (digit_shift_ge _ _ p l).
  assert (ne : forall i, 0 < i -> i <= S n -> p - K <> nat_pow 2 i).
  { intros i hi hin e. apply (h i (S n) hi hin (leq_refl _)).
    rewrite <- e. exact (nat_add_sub_l_cancel l)^. }
  assert (zb : sparse b n (p - K) = 0).
  { destruct (sparse_cases n (p - K)) as [z | [i [[hi hin] e]]]; [exact (z b) |].
    contradiction (ne i hi (leq_succ_r hin) e). }
  assert (zc : sparse c (S n) (p - K) = 0).
  { destruct (sparse_cases (S n) (p - K)) as [z | [i [[hi hin] e]]]; [exact (z c) |].
    contradiction (ne i hi hin e). }
  rewrite zb, zc. nat_norm.
Qed.

(** (C.1): multiplying by [u = cipher r vec_one n], the cross digit at
    [2ⁱ + 2ʲ] is [aᵢ + aⱼ]. *)
Corollary cipher_cross_ones_pair (a : nat -> nat) (n i j : nat)
  : 0 < i -> i < j -> j <= n
    -> cipher_cross a vec_one n (nat_pow 2 i + nat_pow 2 j) = a i + a j.
Proof.
  intros hi hij hjn. rewrite (cipher_cross_pair a vec_one n i j hi hij hjn).
  unfold vec_one. nat_norm.
Qed.

(** * 4. Digits below r *)

(** With every cross sum [bᵢcⱼ + bⱼcᵢ] below [r], every digit is below
    [r]: the expansion is the base-[r] representation of the product. *)
Lemma cipher_cross_lt (r : nat) (b c : nat -> nat) (n : nat)
  (hbc : forall i j, b i * c j + b j * c i < r)
  : forall p, cipher_cross b c n p < r.
Proof.
  assert (hr : 0 < r) by exact (lt_leq_lt_trans (leq_zero_l _) (hbc 0 0)).
  induction n as [|n IH]; intro p; [exact hr |].
  set (K := nat_pow 2 (S n)).
  destruct (leq_dichotomy p K) as [l | l].
  - rewrite (cipher_cross_low b c n p l). exact (IH p).
  - rewrite <- (nat_add_sub_r_cancel (leq_succ_l l)).
    assert (hs : 0 < p - K) by exact (lt_moveL_nV K (l : 0 + K < p)).
    rewrite (cipher_cross_high b c n _ hs).
    destruct (sparse_cases n (p - K)) as [z | [i [[hi hin] e]]].
    + rewrite (z b), nat_mul_zero_r, nat_add_zero_l.
      destruct (sparse_cases (S n) (p - K)) as [z' | [i [[hi hin'] e]]].
      * rewrite (z' c), nat_mul_zero_r. exact hr.
      * rewrite e, (sparse_at c (S n) i hi hin').
        exact (leq_trans (leq_succ (leq_add_r _ _)) (hbc (S n) i)).
    + rewrite e, (sparse_at b n i hi hin), (sparse_at c (S n) i hi (leq_succ_r hin)).
      rewrite (nat_mul_comm (c (S n)) (b i)). exact (hbc i (S n)).
Qed.

(** For [r = 2^(4q)], [q ≥ 1], and components below [2^q], the digits of
    (C.2) are below [r]. *)
Theorem cipher_cross_pow_lt (q n : nat) (hq : 0 < q) (b c : nat -> nat)
  (hb : forall i, b i < nat_pow 2 q) (hc : forall i, c i < nat_pow 2 q)
  : forall p, cipher_cross b c n p < nat_pow 2 (4 * q).
Proof.
  apply cipher_cross_lt. intros i j.
  exact (digit_cross_lt q _ _ _ _ hq (hb i) (hc j) (hb j) (hc i)).
Qed.

(** And those of (C.1), for components [aᵢ < 2^q]. *)
Corollary cipher_cross_ones_pow_lt (q n : nat) (hq : 0 < q) (a : nat -> nat)
  (ha : forall i, a i < nat_pow 2 q)
  : forall p, cipher_cross a vec_one n p < nat_pow 2 (4 * q).
Proof.
  refine (cipher_cross_pow_lt q n hq a vec_one ha _).
  intro i. exact (lt_leq_lt_trans (leq_refl 1) (nat_pow_l_monotone 1 hq)).
Qed.
