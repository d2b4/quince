(** Sparse ciphers: a vector [[a₁; …; aₙ]] written as the number [a₁
    r^(2¹) + ⋯ + aₙ r^(2ⁿ)], its components at the places [2ⁱ] of base
    [r]. With no carries, [+] of ciphers is [+] of vectors
    ([cipher_add_iff]). The product of two ciphers has [bᵢcᵢ] at the
    place [2ⁱ⁺¹] and the cross terms [bᵢcⱼ + bⱼcᵢ] at the places [2ⁱ +
    2ʲ], [i < j] ([cipher_mul_digits]); masking by [(r − 1)u′], where
    [u′] is the cipher of [[0; 1; …; 1]], keeps the first and erases
    the second, so [au & (r − 1)u′ = bc & (r − 1)u′] holds exactly when
    [aᵢ = bᵢcᵢ] for every [i] ([cipher_mask_iff], [cipher_mask_iff_pow]
    for [r = 2^(4q)] and digits below [2^q]).

    Original, following Larchey-Wendling and Forster, "Hilbert's tenth
    problem in Coq (extended version)", LMCS 18:1 (2022), arXiv
    2003.04604v5, Appendix C, equations (C.1)-(C.3), pp. 35:38-35:40,
    which reformulate Matiyasevich's equation (40). The source shows
    that with [r = 2^(4q)] no digit of (C.1) or (C.2) overflows and
    gives no proof; here the digits of the product are built by
    induction on [n], and the cross terms are never named: the mask
    needs only that every digit is below [r] and that the digit at
    [2ⁱ⁺¹] is [bᵢcᵢ]. The bound on the digits is a hypothesis
    ([bᵢcⱼ + bⱼcᵢ < r]), which [r = 2^(4q)] meets.

    Contents:
    1. Shifted digit families
    2. Sparse ciphers
    3. The digits of a product
    4. Parallel sum and product

    Layer: Combinatorics.
    Dependencies: Combinatorics BaseDigits, BinaryMeet, NatDouble,
    NatNormalize; HoTT Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Combinatorics Require Import BaseDigits BinaryMeet NatDouble NatNormalize.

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

(** * 2. Sparse ciphers *)

Lemma nat_pow_two_pos (n : nat) : 0 < nat_pow 2 n.
Proof. exact (nat_pow_l_monotone 1 (leq_zero_l n)). Qed.

Lemma nat_pow_two_lt {i j : nat} (h : i < j) : nat_pow 2 i < nat_pow 2 j.
Proof.
  refine (lt_lt_leq_trans _ (nat_pow_l_monotone 1 h)).
  exact (transport (fun t => _ < t) (nat_pow_two_succ i)^ (nat_half_lt (nat_pow_two_pos i))).
Qed.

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

(** * 3. The digits of a product *)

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

(** * 4. Parallel sum and product *)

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

(** The vectors [[1; …; 1]] and [[0; 1; …; 1]], read from place [1]. *)
Definition vec_one (i : nat) : nat := 1.

Definition vec_one' (i : nat) : nat
  := match i with O | S O => O | S (S _) => 1 end.

(** [u′] for [n = 1] in base [4] is [0·4² + 1·4⁴]. *)
Example vec_one_example : (cipher 4 vec_one 2, cipher 4 vec_one' 2) = (272, 256) := idpath.

Lemma mask_digit_lt (k s : nat) (hs : s < 2) : (nat_pow 2 k - 1) * s < nat_pow 2 k.
Proof.
  pose proof (nat_pow_two_pos k) as hp.
  destruct s as [| [| s]].
  - rewrite nat_mul_zero_r. exact hp.
  - rewrite nat_mul_one_r. destruct (nat_pow 2 k) as [| m]; [destruct (not_lt_zero_r _ hp) |].
    cbn. rewrite nat_sub_zero_r. exact (leq_refl _).
  - destruct (not_lt_zero_r _ (leq_pred' (leq_pred' hs))).
Qed.

Lemma nat_meet_zero_r (x : nat) : nat_meet x 0 = 0.
Proof.
  unfold nat_meet. generalize x at 1 as k. intro k. revert x.
  induction k as [| k IH]; intro a; [reflexivity |].
  cbn; destruct (nat_split a); rewrite IH; reflexivity.
Qed.

(** [2ᵏ − 1] has all [k] binary digits set, so it keeps any [x < 2ᵏ]. *)
Lemma nat_meet_ones (k x : nat) (h : x < nat_pow 2 k) : nat_meet x (nat_pow 2 k - 1) = x.
Proof.
  revert x h; induction k as [| k IH]; intros x h.
  - destruct x as [| x]; [reflexivity | destruct (not_lt_zero_r _ (leq_pred' h))].
  - assert (e : nat_pow 2 (S k) - 1 = S (nat_double (nat_pow 2 k - 1))).
    { pose proof (nat_pow_two_pos k) as hp. rewrite nat_pow_two_succ.
      destruct (nat_pow 2 k) as [| m]; [destruct (not_lt_zero_r _ hp) |].
      cbn. rewrite nat_sub_zero_r. reflexivity. }
    rewrite e, nat_pow_two_succ in *. clear e.
    destruct (nat_parity x) as [[a ea] | [a ea]]; destruct ea^.
    + rewrite nat_meet_even_odd, (IH a (nat_double_lt_inv _ _ h)). reflexivity.
    + rewrite nat_meet_odd_odd, (IH a (nat_double_lt_odd h)). reflexivity.
Qed.

Example nat_meet_ones_example : (nat_meet 5 (nat_pow 2 3 - 1), nat_meet 9 0) = (5, 0) := idpath.

Lemma mask_digit_meet (k x s : nat) (hx : x < nat_pow 2 k) (hs : s < 2)
  : nat_meet x ((nat_pow 2 k - 1) * s) = x * s.
Proof.
  destruct s as [| [| s]].
  - rewrite !nat_mul_zero_r. exact (nat_meet_zero_r x).
  - rewrite !nat_mul_one_r. exact (nat_meet_ones k x hx).
  - destruct (not_lt_zero_r _ (leq_pred' (leq_pred' hs))).
Qed.

(** Parallel product (Matiyasevich's equation (40) as (C.3)): masking
    by [(r − 1)u′] reads off [aᵢ = bᵢcᵢ], for [r = 2ᵏ] and digits whose
    cross sums stay below [r]. *)
Theorem cipher_mask_iff (k n : nat) (a b c : nat -> nat)
  (ha : forall i j, a i + a j < nat_pow 2 k)
  (hbc : forall i j, b i * c j + b j * c i < nat_pow 2 k)
  : nat_meet (cipher (nat_pow 2 k) a n * cipher (nat_pow 2 k) vec_one n)
      ((nat_pow 2 k - 1) * cipher (nat_pow 2 k) vec_one' (S n))
    = nat_meet (cipher (nat_pow 2 k) b n * cipher (nat_pow 2 k) c n)
        ((nat_pow 2 k - 1) * cipher (nat_pow 2 k) vec_one' (S n))
    <-> (forall i, 0 < i -> i <= n -> a i = b i * c i).
Proof.
  assert (ha' : forall i j, a i * vec_one j + a j * vec_one i < nat_pow 2 k).
  { intros i j. unfold vec_one. rewrite !nat_mul_one_r. exact (ha i j). }
  destruct (cipher_mul_digits _ n a vec_one ha') as [Da [[[eA hA] _] hAi]].
  destruct (cipher_mul_digits _ n b c hbc) as [Db [[[eB hB] _] hBi]].
  assert (hv : forall p, sparse vec_one' (S n) p < 2).
  { refine (sparse_lt _ _ _ _ _). intros [| [| i]]; exact _. }
  assert (hm : forall p, (nat_pow 2 k - 1) * sparse vec_one' (S n) p < nat_pow 2 k)
    by exact (fun p => mask_digit_lt k _ (hv p)).
  rewrite eA, eB. unfold cipher. rewrite base_val_scale.
  rewrite (base_val_meet k _ _ _ hA hm), (base_val_meet k _ _ _ hB hm).
  rewrite (base_val_ext _ _ (fun p => nat_meet (Da p) _) (fun p => Da p * sparse vec_one' (S n) p)
             (fun p _ => mask_digit_meet k _ _ (hA p) (hv p))).
  rewrite (base_val_ext _ _ (fun p => nat_meet (Db p) _) (fun p => Db p * sparse vec_one' (S n) p)
             (fun p _ => mask_digit_meet k _ _ (hB p) (hv p))).
  assert (hlt : forall x s, x < nat_pow 2 k -> s < 2 -> x * s < nat_pow 2 k).
  { intros x [| [| s]] hx hs.
    - rewrite nat_mul_zero_r. exact (lt_leq_lt_trans (leq_zero_l x) hx).
    - rewrite nat_mul_one_r. exact hx.
    - destruct (not_lt_zero_r _ (leq_pred' (leq_pred' hs))). }
  split.
  - intros e i hi hin.
    pose proof (base_val_unique _ _ _ _ (fun p => hlt _ _ (hA p) (hv p))
                  (fun p => hlt _ _ (hB p) (hv p)) e
                  (nat_pow 2 (S i)) (leq_succ (nat_pow_l_monotone 1 (leq_succ hin)))) as h.
    cbn beta in h.
    rewrite (sparse_at _ (S n) (S i) (leq_succ (leq_zero_l _)) (leq_succ hin)) in h.
    destruct i as [| i]; [destruct (not_lt_zero_r _ hi) |].
    cbn [vec_one'] in h. rewrite !nat_mul_one_r, (hAi _ hi hin), (hBi _ hi hin) in h.
    unfold vec_one in h. rewrite nat_mul_one_r in h. exact h.
  - intro h. apply base_val_ext. intros p hp.
    destruct (sparse_cases (S n) p) as [z | [j [[hj hjn] e]]].
    + rewrite !z, !nat_mul_zero_r. reflexivity.
    + destruct e^. rewrite (sparse_at _ (S n) j hj hjn).
      destruct j as [| [| j]];
        [destruct (not_lt_zero_r _ hj) | cbn [vec_one']; rewrite !nat_mul_zero_r; reflexivity |].
      assert (hj' : 0 < S j) by exact (leq_succ (leq_zero_l _)).
      cbn [vec_one']. rewrite !nat_mul_one_r, (hAi _ hj' (leq_pred' hjn)), (hBi _ hj' (leq_pred' hjn)).
      unfold vec_one. rewrite nat_mul_one_r. exact (h _ hj' (leq_pred' hjn)).
Qed.

(** For [x, y, z, w < 2^q] with [q ≥ 1], [xy + zw < 2^(2q+1) ≤ 2^(4q)]. *)
Lemma digit_cross_lt (q x y z w : nat) (hq : 0 < q) (hx : x < nat_pow 2 q)
  (hy : y < nat_pow 2 q) (hz : z < nat_pow 2 q) (hw : w < nat_pow 2 q)
  : x * y + z * w < nat_pow 2 (4 * q).
Proof.
  assert (hm : forall u v, u < nat_pow 2 q -> v < nat_pow 2 q
                           -> u * v < nat_pow 2 q * nat_pow 2 q).
  { intros u v hu hv.
    assert (e : S u * S v = S (u * v + u + v)) by nat_norm.
    refine (leq_trans _ (leq_trans (nat_mul_r_monotone (S v) hu) (nat_mul_l_monotone _ hv))).
    rewrite e. exact (leq_succ (leq_trans (leq_add_r _ u) (leq_add_r _ v))). }
  refine (leq_trans (nat_add_r_monotone (z * w) (hm x y hx hy)) _).
  refine (leq_trans (nat_add_l_monotone _ (leq_succ_l (hm z w hz hw))) _).
  destruct q as [| q]; [destruct (not_lt_zero_r _ hq) |].
  assert (e : nat_pow 2 (S q) * nat_pow 2 (S q) + nat_pow 2 (S q) * nat_pow 2 (S q)
              = nat_pow 2 (S (S q + S q))).
  { rewrite (nat_pow_two_succ (S q + S q)), nat_double_plus, nat_pow_add_r. reflexivity. }
  rewrite e. refine (nat_pow_l_monotone 1 _).
  assert (e4 : 4 * S q = S (S q + S q) + S (q + q)) by nat_norm.
  rewrite e4. exact (leq_add_r _ _).
Qed.

(** The source's choice (Appendix C): [r = 2^(4q)], every component
    below [2^q], [q ≥ 1]. *)
Theorem cipher_mask_iff_pow (q n : nat) (hq : 0 < q) (a b c : nat -> nat)
  (ha : forall i, a i < nat_pow 2 q) (hb : forall i, b i < nat_pow 2 q)
  (hc : forall i, c i < nat_pow 2 q)
  : nat_meet (cipher (nat_pow 2 (4 * q)) a n * cipher (nat_pow 2 (4 * q)) vec_one n)
      ((nat_pow 2 (4 * q) - 1) * cipher (nat_pow 2 (4 * q)) vec_one' (S n))
    = nat_meet (cipher (nat_pow 2 (4 * q)) b n * cipher (nat_pow 2 (4 * q)) c n)
        ((nat_pow 2 (4 * q) - 1) * cipher (nat_pow 2 (4 * q)) vec_one' (S n))
    <-> (forall i, 0 < i -> i <= n -> a i = b i * c i).
Proof.
  assert (h1 : 1 < nat_pow 2 q) by exact (nat_pow_two_lt (i := 0) hq).
  refine (cipher_mask_iff _ n a b c _ _).
  - intros i j. rewrite <- (nat_mul_one_r (a i)), <- (nat_mul_one_r (a j)).
    exact (digit_cross_lt q _ _ _ _ hq (ha i) h1 (ha j) h1).
  - intros i j. exact (digit_cross_lt q _ _ _ _ hq (hb i) (hc j) (hb j) (hc i)).
Qed.

(** In base [4], [[1]]: [au & 3u′ = 256 = bc & 3u′] for [b = c = [1]]. *)
Example cipher_mask_example
  : (nat_meet (cipher 4 vec_one 1 * cipher 4 vec_one 1) (3 * cipher 4 vec_one' 2),
     nat_meet (cipher 4 (fun _ => 2) 1 * cipher 4 vec_one 1) (3 * cipher 4 vec_one' 2))
    = (256, 512)
  := idpath.
