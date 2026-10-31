(** Sparse ciphers: a vector [[a₁; …; aₙ]] written as the number [a₁
    r^(2¹) + ⋯ + aₙ r^(2ⁿ)], its components at the places [2ⁱ] of base
    [r]. With no carries, [+] of ciphers is [+] of vectors
    ([cipher_add_iff]). The product of two ciphers has [bᵢcᵢ] at the
    place [2ⁱ⁺¹] and the cross terms [bᵢcⱼ + bⱼcᵢ] at the places [2ⁱ +
    2ʲ], [i < j] ([cipher_mul_digits]); Combinatorics/CipherMask masks
    the cross terms away. The shifted digit families the product is
    built from are Combinatorics/DigitShift's.

    Original, following Larchey-Wendling and Forster, "Hilbert's tenth
    problem in Coq (extended version)", LMCS 18:1 (2022), arXiv
    2003.04604v5, Appendix C, equations (C.1)-(C.3), pp. 35:38-35:40,
    which reformulate Matiyasevich's equation (40). The source shows
    that with [r = 2^(4q)] no digit of (C.1) or (C.2) overflows and
    gives no proof; here the digits of the product are built by
    induction on [n], and the cross terms are never named: the mask
    needs only that every digit is below [r] and that the digit at
    [2ⁱ⁺¹] is [bᵢcᵢ]. The bound on the digits is a hypothesis
    ([bᵢcⱼ + bⱼcᵢ < r]), which [r = 2^(4q)] meets. The shifted digit
    families moved to DigitShift and the masks to CipherMask on
    2026-10-31 (S4-17).

    Contents:
    1. Sparse ciphers
    2. The digits of a product
    3. Parallel sum

    Layer: Combinatorics.
    Dependencies: Combinatorics NatPow, BaseDigits, DigitShift,
    NatDouble, NatNormalize; HoTT Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Combinatorics Require Import NatPow BaseDigits NatDouble NatNormalize DigitShift.

Local Open Scope nat_scope.

(** * 1. Sparse ciphers *)

Lemma nat_lt_neq {m n : nat} (h : m < n) : m <> n.
Proof. intro e; destruct e; exact (lt_irrefl _ h). Qed.

(** [sparse b n]: the digit [bᵢ] at the place [2ⁱ] for [1 ≤ i ≤ n], [0]
    elsewhere. *)
Fixpoint sparse (b : nat -> nat) (n : nat) : nat -> nat
  := match n with
     | O => fun _ => O
     | S n => fun p => sparse b n p + digit_shift (nat_pow 2 (S n)) (digit_unit (b (S n))) p
     end.

(** The cipher of [[b₁; …; bₙ]]: [b₁r² + b₂r⁴ + ⋯ + bₙr^(2ⁿ)]. *)
Definition cipher (r : nat) (b : nat -> nat) (n : nat) : nat
  := base_val r (sparse b n) (S (nat_pow 2 n)).

(** [[1; 2]] in base [4] is [1·4² + 2·4⁴ = 528]. *)
Example cipher_example
  : ((sparse (fun i => i) 2 2, sparse (fun i => i) 2 3, sparse (fun i => i) 2 4),
     cipher 4 (fun i => i) 2) = ((1, 0, 2), 528)
  := idpath.

Lemma sparse_above (b : nat -> nat) (n p : nat) (h : nat_pow 2 n < p) : sparse b n p = 0.
Proof.
  revert h; induction n as [| n IH]; intro h; [reflexivity |].
  cbn [sparse]. rewrite (IH (lt_trans (nat_pow_two_lt (leq_refl _)) h)).
  exact (digit_shift_unit_ne _ _ _ (fun e => nat_lt_neq h e^)).
Qed.

Lemma sparse_at (b : nat -> nat) (n i : nat) (hi : 0 < i) (hin : i <= n)
  : sparse b n (nat_pow 2 i) = b i.
Proof.
  revert hin; induction n as [| n IH]; intro hin.
  - destruct (not_lt_zero_r _ (lt_lt_leq_trans hi hin)).
  - cbn [sparse]. destruct (leq_succ_dichotomy hin) as [e | l].
    + destruct e^. rewrite (sparse_above b n _ (nat_pow_two_lt (leq_refl _))).
      exact (digit_shift_unit_eq _ _).
    + rewrite (IH l), (digit_shift_unit_ne _ _ _ (nat_lt_neq (nat_pow_two_lt (leq_succ l)))).
      exact (nat_add_zero_r _).
Qed.

(** Every place is [2ⁱ] for some [1 ≤ i ≤ n], or holds [0] in every
    sparse family. *)
Lemma sparse_cases (n p : nat)
  : ((forall b, sparse b n p = 0) + {i : nat & (0 < i) * (i <= n) * (p = nat_pow 2 i)})%type.
Proof.
  induction n as [| n IH]; [left; reflexivity |].
  destruct (dec (p = nat_pow 2 (S n))) as [e | ne].
  - right. exact (S n; (leq_succ (leq_zero_l n), leq_refl _, e)).
  - destruct IH as [z | [i [[hi hin] e]]].
    + left. intro b. cbn [sparse]. rewrite z. exact (digit_shift_unit_ne _ _ _ ne).
    + right. exact (i; (hi, leq_succ_r hin, e)).
Qed.

Lemma sparse_lt (b : nat -> nat) (n B : nat) (hB : 0 < B) (hb : forall i, b i < B) (p : nat)
  : sparse b n p < B.
Proof.
  destruct (sparse_cases n p) as [z | [i [[hi hin] e]]].
  - rewrite z. exact hB.
  - destruct e^. rewrite (sparse_at b n i hi hin). exact (hb i).
Qed.

Lemma sparse_zero (b : nat -> nat) (n : nat) : sparse b n 0 = 0.
Proof.
  destruct (sparse_cases n 0) as [z | [i [[hi hin] e]]]; [exact (z b) |].
  destruct (lt_irrefl 0 (transport (fun t => 0 < t) e^ (nat_pow_two_pos i))).
Qed.

Lemma cipher_extend (r : nat) (b : nat -> nat) (n M : nat) (h : nat_pow 2 n <= M)
  : base_val r (sparse b n) (S M) = cipher r b n.
Proof.
  unfold cipher. rewrite <- (nat_add_sub_r_cancel h).
  exact (base_val_extend r (S (nat_pow 2 n)) _ _ (fun p hp => sparse_above b n p hp)).
Qed.

Lemma cipher_succ (r : nat) (b : nat -> nat) (n : nat)
  : cipher r b (S n) = cipher r b n + b (S n) * nat_pow r (nat_pow 2 (S n)).
Proof.
  unfold cipher at 1. cbn [sparse]. rewrite <- base_val_add.
  rewrite (cipher_extend r b n _ (leq_succ_l (nat_pow_two_lt (leq_refl _)))).
  rewrite (base_val_shift_unit r _ _ _ (leq_refl _)). reflexivity.
Qed.

(** * 2. The digits of a product *)

(** The product of two ciphers has a digit family below [r] with
    [bᵢcᵢ] at the place [2ⁱ⁺¹], provided the cross sums [bᵢcⱼ + bⱼcᵢ]
    are below [r]. *)
Theorem cipher_mul_digits (r n : nat) (b c : nat -> nat)
  (hbc : forall i j, b i * c j + b j * c i < r)
  : {D : nat -> nat & (cipher r b n * cipher r c n = base_val r D (S (nat_pow 2 (S n))))%nat
      * (forall p, D p < r)
      * (forall p, nat_pow 2 (S n) < p -> D p = 0)
      * (forall i, 0 < i -> i <= n -> D (nat_pow 2 (S i)) = b i * c i)%nat}%type.
Proof.
  assert (hr : 0 < r) by exact (lt_leq_lt_trans (leq_zero_l _) (hbc 0 0)).
  induction n as [| n [D [[[eD hD] hDz] hDi]]].
  - exists (fun _ => 0). refine (_, fun _ => hr, _, _).
    + unfold cipher. rewrite !(base_val_zero r _ _ (fun i => idpath)). reflexivity.
    + reflexivity.
    + intros i hi hin. destruct (not_lt_zero_r _ (lt_lt_leq_trans hi hin)).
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
    rewrite eXY, eZ, eD, base_val_shift.
    set (K := nat_pow 2 (S n)) in *.
    assert (hK : nat_pow 2 n < K) by exact (nat_pow_two_lt (leq_refl _)).
    assert (eKK : nat_pow 2 (S (S n)) = K + K)
      by exact (nat_pow_two_succ (S n) @ nat_double_plus K).
    assert (hZ0 : Z 0 = 0).
    { unfold Z. rewrite !sparse_zero. nat_norm. }
    assert (hZlo : forall p, p <= K -> digit_shift K Z p = 0).
    { intros p hp. destruct (leq_dichotomy K p) as [l | l].
      - rewrite (digit_shift_ge K Z p l), (leq_antisym hp l), nat_sub_cancel. exact hZ0.
      - exact (digit_shift_lt K Z p l). }
    assert (hZhi : forall p, K < p -> Z p = 0).
    { intros p hp. unfold Z.
      rewrite (sparse_above b n p (lt_trans hK hp)), (sparse_above c (S n) p hp). nat_norm. }
    assert (hZlt : forall p, Z p < r).
    { intro p. unfold Z. destruct (dec (p = K)) as [e | ne].
      - destruct e^. rewrite (sparse_above b n K hK).
        rewrite (sparse_at c (S n) (S n) (leq_succ (leq_zero_l n)) (leq_refl _)).
        rewrite nat_mul_zero_r. exact (leq_trans (leq_succ (leq_add_r _ _)) (hbc (S n) (S n))).
      - assert (es : sparse c (S n) p = sparse c n p).
        { cbn [sparse]. rewrite (digit_shift_unit_ne _ _ _ ne). exact (nat_add_zero_r _). }
        rewrite es. destruct (sparse_cases n p) as [z | [i [[hi hin] e]]].
        + rewrite !z. rewrite !nat_mul_zero_r. exact hr.
        + destruct e^. rewrite (sparse_at b n i hi hin), (sparse_at c n i hi hin).
          rewrite (nat_mul_comm (c (S n)) (b i)). exact (hbc i (S n)). }
    exists (fun p => D p + digit_shift K Z p). refine (_, _, _, _).
    + rewrite <- (base_val_extend r (S K) K D hDz).
      rewrite eKK. change (S K + K) with (S (K + K)).
      rewrite <- (nat_add_succ_r K K). exact (base_val_add _ _ _ _).
    + intro p. destruct (leq_dichotomy p K) as [l | l].
      * rewrite (hZlo p l), nat_add_zero_r. exact (hD p).
      * rewrite (hDz p l), (digit_shift_ge K Z p (leq_succ_l l)). exact (hZlt _).
    + intros p hp. rewrite eKK in hp.
      assert (l : K < p) by exact (lt_leq_lt_trans (leq_add_r K K) hp).
      rewrite (hDz p l), (digit_shift_ge K Z p (leq_succ_l l)).
      exact (hZhi _ (lt_moveL_nV K hp)).
    + intros i hi hin. destruct (leq_succ_dichotomy hin) as [e | l].
      * destruct e^. rewrite eKK.
        rewrite (hDz _ (transport (fun t => K < t) eKK
                          (nat_pow_two_lt (i := S n) (j := S (S n)) (leq_refl _)))).
        rewrite (digit_shift_ge K Z _ (leq_add_r K K)), nat_add_sub_cancel_r.
        unfold Z. rewrite (sparse_above b n K hK).
        rewrite (sparse_at c (S n) (S n) (leq_succ (leq_zero_l n)) (leq_refl _)). nat_norm.
      * rewrite (hZlo _ (nat_pow_l_monotone 1 (leq_succ l))), nat_add_zero_r.
        exact (hDi i hi l).
Qed.

(** * 3. Parallel sum *)

(** Parallel sum: with no carries, [a = b + c] component by component. *)
Theorem cipher_add_iff (r n : nat) (a b c : nat -> nat) (ha : forall i, a i < r)
  (hbc : forall i, b i + c i < r)
  : cipher r a n = cipher r b n + cipher r c n
    <-> (forall i, 0 < i -> i <= n -> a i = b i + c i).
Proof.
  assert (hr : 0 < r) by exact (lt_leq_lt_trans (leq_zero_l _) (ha 0)).
  assert (hs : forall p, sparse b n p + sparse c n p < r).
  { intro p. destruct (sparse_cases n p) as [z | [i [[hi hin] e]]].
    - rewrite !z. exact hr.
    - destruct e^. rewrite (sparse_at b n i hi hin), (sparse_at c n i hi hin). exact (hbc i). }
  refine (iff_compose (base_val_add_iff r _ _ _ _ (sparse_lt a n r hr ha) hs) _). split.
  - intros h i hi hin.
    pose proof (h (nat_pow 2 i) (leq_succ (nat_pow_l_monotone 1 hin))) as e.
    rewrite !(sparse_at _ n i hi hin) in e. exact e.
  - intros h p hp. destruct (sparse_cases n p) as [z | [i [[hi hin] e]]].
    + rewrite !z. reflexivity.
    + destruct e^. rewrite !(sparse_at _ n i hi hin). exact (h i hi hin).
Qed.
