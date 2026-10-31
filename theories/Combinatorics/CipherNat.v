(** The cipher of [[0; 1; …; n − 1]]. In base [r = 2^(4q)], with [u]
    the cipher of [[1; …; 1]] and [u′] the cipher of [[0; 1; …; 1]],
    masking a product by [(r − 1)u′] keeps its digits [aᵢ] at the
    places [2ⁱ⁺¹], so [(a·u) & (r − 1)u′] is the cipher of [a] moved up
    one place ([cipher_mask_up]). The vector [[0; 1; …; n − 1]] is the
    one whose entries, each raised by [1] and moved up one place, give
    it back with [n] appended: [y] is its cipher exactly when [y] is
    the cipher of a vector below [2^q] and [y + n·r^(2ⁿ⁺¹) = ((y +
    u)·u) & (r − 1)u′] ([cipher_nat_iff]).

    Original, following Larchey-Wendling and Forster, "Hilbert's tenth
    problem in Coq (extended version)", LMCS 18:1 (2022), arXiv
    2003.04604v5, section 5.2, p. 35:16, and the statement of
    [CodeNat] in the authors' Coq library of undecidability (MPL-2.0,
    commit 11c41e06, [theories/H10/Matija/cipher.v]), read for its
    statement only. The library takes the cipher [z] of [[1; …; n]] as
    a second unknown, with [y + u′ + r² = z + r^(2ⁿ⁺¹)]; here [z] is
    [y + u], since [[1; …; n]] is [[0; …; n − 1]] plus [[1; …; 1]].

    Contents:
    1. Vectors and their ciphers
    2. The masked product as a shift
    3. The cipher of [[0; 1; …; n − 1]]

    Layer: Combinatorics.
    Dependencies: Combinatorics SparseCipher, CipherCode, BaseDigits,
    BaseSquare, BinaryMeet, NatNormalize; HoTT Basics, Types,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Combinatorics Require Import SparseCipher CipherCode BaseDigits BaseSquare BinaryMeet
  NatNormalize.

Local Open Scope nat_scope.

(** * 1. Vectors and their ciphers *)

(** [[0; 1; …; n − 1]], read from place [1]. *)
Definition vec_pred (i : nat) : nat := match i with O => O | S j => j end.

(** [[0; a₁; …; aₙ]]: [a] moved up one place. *)
Definition vec_up (a : nat -> nat) (i : nat) : nat
  := match i with O | S O => O | S (S j) => a (S j) end.

(** [a] with the entry at place [m] replaced by [x]. *)
Definition vec_set (a : nat -> nat) (m x i : nat) : nat
  := match dec (i = m) with inl _ => x | inr _ => a i end.

Example vec_example
  : (vec_pred 3, vec_up vec_pred 3, vec_set vec_pred 2 7 2, vec_set vec_pred 2 7 3)
    = (2, 1, 7, 2)
  := idpath.

Lemma vec_set_eq (a : nat -> nat) (m x : nat) : vec_set a m x m = x.
Proof. unfold vec_set. destruct (dec (m = m)) as [_ | ne]; [reflexivity | destruct (ne idpath)]. Qed.

Lemma vec_set_ne (a : nat -> nat) (m x i : nat) (h : i <> m) : vec_set a m x i = a i.
Proof. unfold vec_set. destruct (dec (i = m)) as [e | _]; [destruct (h e) | reflexivity]. Qed.

Lemma vec_pred_le (i : nat) : vec_pred i <= i.
Proof. destruct i as [| i]; [exact (leq_refl 0) | exact (leq_succ_r (leq_refl i))]. Qed.

Lemma nat_lt_pow_two (n : nat) : n < nat_pow 2 n.
Proof.
  induction n as [| n IH]; [exact (leq_refl 1) |].
  refine (leq_trans (leq_succ IH) _). change (nat_pow 2 (S n)) with (2 * nat_pow 2 n).
  pose proof (nat_pow_two_pos n) as hp.
  destruct (nat_pow 2 n) as [| m]; [destruct (not_lt_zero_r _ hp) |].
  assert (e : 2 * S m = S (S (m + m))) by nat_norm.
  rewrite e. exact (leq_succ (leq_succ (leq_add_r m m))).
Qed.

Lemma cipher_ext (r n : nat) (b c : nat -> nat) (h : forall i, 0 < i -> i <= n -> b i = c i)
  : cipher r b n = cipher r c n.
Proof.
  unfold cipher. apply base_val_ext. intros p _.
  destruct (sparse_cases n p) as [z | [i [[hi hin] e]]].
  - rewrite !z. reflexivity.
  - destruct e^. rewrite !(sparse_at _ n i hi hin). exact (h i hi hin).
Qed.

(** Ciphers of vectors below [r] are equal exactly when their entries
    are. *)
Lemma cipher_eq_iff (r n : nat) (b c : nat -> nat) (hb : forall i, b i < r) (hc : forall i, c i < r)
  : cipher r b n = cipher r c n <-> (forall i, 0 < i -> i <= n -> b i = c i).
Proof.
  assert (hr : 0 < r) by exact (lt_leq_lt_trans (leq_zero_l _) (hb 0)).
  split; [| exact (cipher_ext r n b c)].
  intros e i hi hin.
  pose proof (base_val_unique r _ _ _ (sparse_lt b n r hr hb) (sparse_lt c n r hr hc) e
                (nat_pow 2 i) (leq_succ (nat_pow_l_monotone 1 hin))) as h.
  rewrite !(sparse_at _ n i hi hin) in h. exact h.
Qed.

(** A vector whose first [n] entries are below [B] agrees there with
    one whose entries are all below [B]. *)
Lemma cipher_bounded (n B : nat) (b : nat -> nat) (hB : 0 < B)
  (h : forall i, 0 < i -> i <= n -> b i < B)
  : {c : nat -> nat & (forall i, c i < B) * (forall i, 0 < i -> i <= n -> c i = b i)}%type.
Proof.
  exists (fun i => match dec (b i < B) with inl _ => b i | inr _ => 0 end). split.
  - intro i. destruct (dec (b i < B)) as [l | _]; [exact l | exact hB].
  - intros i hi hin. destruct (dec (b i < B)) as [_ | nl];
      [reflexivity | destruct (nl (h i hi hin))].
Qed.

Lemma cipher_set_succ (r n x : nat) (b : nat -> nat)
  : cipher r (vec_set b (S n) x) (S n) = cipher r b n + x * nat_pow r (nat_pow 2 (S n)).
Proof.
  rewrite cipher_succ, vec_set_eq.
  refine (ap (fun t => t + _) (cipher_ext r n _ _ _)). intros i _ hin.
  exact (vec_set_ne b _ x i (nat_lt_neq (leq_succ hin))).
Qed.

(** * 2. The masked product as a shift *)

(** [(a·u) & (r − 1)u′] is the cipher of [[0; a₁; …; aₙ]], for [r =
    2ᵏ] and entries whose pairwise sums stay below [r]. *)
Theorem cipher_mask_up (k n : nat) (a : nat -> nat) (ha : forall i j, a i + a j < nat_pow 2 k)
  : nat_meet (cipher (nat_pow 2 k) a n * cipher (nat_pow 2 k) vec_one n)
      ((nat_pow 2 k - 1) * cipher (nat_pow 2 k) vec_one' (S n))
    = cipher (nat_pow 2 k) (vec_up a) (S n).
Proof.
  assert (ha' : forall i j, a i * vec_one j + a j * vec_one i < nat_pow 2 k).
  { intros i j. unfold vec_one. rewrite !nat_mul_one_r. exact (ha i j). }
  destruct (cipher_mul_digits _ n a vec_one ha') as [Da [[[eA hA] _] hAi]].
  assert (hv : forall p, sparse vec_one' (S n) p < 2).
  { refine (sparse_lt _ _ _ _ _). intros [| [| i]]; exact _. }
  assert (hm : forall p, (nat_pow 2 k - 1) * sparse vec_one' (S n) p < nat_pow 2 k)
    by exact (fun p => mask_digit_lt k _ (hv p)).
  rewrite eA. unfold cipher. rewrite base_val_scale, (base_val_meet k _ _ _ hA hm).
  apply base_val_ext. intros p _. rewrite (mask_digit_meet k _ _ (hA p) (hv p)).
  destruct (sparse_cases (S n) p) as [z | [j [[hj hjn] e]]].
  - rewrite !z. exact (nat_mul_zero_r _).
  - destruct e^. rewrite !(sparse_at _ (S n) j hj hjn).
    destruct j as [| [| j]];
      [destruct (not_lt_zero_r _ hj) | exact (nat_mul_zero_r _) |].
    cbn [vec_one' vec_up]. rewrite nat_mul_one_r.
    rewrite (hAi _ (leq_succ (leq_zero_l _)) (leq_pred' hjn)). exact (nat_mul_one_r _).
Qed.

(** In base [4], [[1]] moved up is [[0; 1]], the number [4⁴]. *)
Example cipher_mask_up_example
  : nat_meet (cipher 4 vec_one 1 * cipher 4 vec_one 1) (3 * cipher 4 vec_one' 2)
    = cipher 4 (vec_up vec_one) 2
  := idpath.

(** * 3. The cipher of [[0; 1; …; n − 1]] *)

Lemma nat_pow_two_double_lt (q : nat) (hq : 0 < q)
  : nat_pow 2 q + nat_pow 2 q < nat_pow 2 (4 * q).
Proof.
  assert (e : nat_pow 2 q + nat_pow 2 q = nat_pow 2 (S q)).
  { change (nat_pow 2 (S q)) with (2 * nat_pow 2 q). nat_norm. }
  rewrite e. refine (nat_pow_two_lt _).
  destruct q as [| q]; [destruct (not_lt_zero_r _ hq) |].
  assert (e4 : 4 * S q = S (S (S q)) + S (q + q + q)) by nat_norm.
  rewrite e4. exact (leq_add_r _ _).
Qed.

(** For [b] below [2^q] with cipher [y], the equation [y + n·r^(2ⁿ⁺¹)
    = ((y + u)·u) & (r − 1)u′] says that [b] with [n] appended is [[0;
    b₁ + 1; …; bₙ + 1]]. *)
Lemma cipher_nat_digits (q n : nat) (hq : 0 < q) (hn : n < nat_pow 2 q) (b : nat -> nat)
  (hb : forall i, b i < nat_pow 2 q)
  : cipher (nat_pow 2 (4 * q)) b n + n * nat_pow (nat_pow 2 (4 * q)) (nat_pow 2 (S n))
    = nat_meet ((cipher (nat_pow 2 (4 * q)) b n + cipher (nat_pow 2 (4 * q)) vec_one n)
                * cipher (nat_pow 2 (4 * q)) vec_one n)
        ((nat_pow 2 (4 * q) - 1) * cipher (nat_pow 2 (4 * q)) vec_one' (S n))
    <-> (forall i, 0 < i -> i <= S n -> vec_set b (S n) n i = vec_up (fun j => S (b j)) i).
Proof.
  assert (h2 : nat_pow 2 q + nat_pow 2 q < nat_pow 2 (4 * q)) by exact (nat_pow_two_double_lt q hq).
  assert (hqr : nat_pow 2 q < nat_pow 2 (4 * q)) by exact (lt_leq_lt_trans (leq_add_r _ _) h2).
  assert (hb1 : forall i, S (b i) < nat_pow 2 (4 * q)) by exact (fun i => lt_leq_lt_trans (hb i) hqr).
  assert (hb2 : forall i j, S (b i) + S (b j) < nat_pow 2 (4 * q)).
  { intros i j. refine (lt_leq_lt_trans (nat_add_l_monotone _ (hb j)) _).
    exact (lt_leq_lt_trans (nat_add_r_monotone _ (hb i)) h2). }
  assert (eadd : cipher (nat_pow 2 (4 * q)) b n + cipher (nat_pow 2 (4 * q)) vec_one n
                 = cipher (nat_pow 2 (4 * q)) (fun j => S (b j)) n).
  { symmetry. refine (snd (cipher_add_iff _ n _ b vec_one hb1 _) _).
    - intro i. unfold vec_one. rewrite nat_add_comm. exact (hb1 i).
    - intros i _ _. unfold vec_one. exact (nat_add_comm 1 (b i)). }
  rewrite <- cipher_set_succ, eadd, (cipher_mask_up (4 * q) n _ hb2).
  refine (cipher_eq_iff _ (S n) _ _ _ _).
  - intro i. unfold vec_set. destruct (dec (i = S n)) as [_ | _].
    + exact (lt_trans hn hqr).
    + exact (lt_trans (hb i) hqr).
  - intros [| [| i]]; [exact (nat_pow_two_pos _) | exact (nat_pow_two_pos _) | exact (hb1 _)].
Qed.

(** [y] is the cipher of [[0; 1; …; n − 1]] in base [2^(4q)] exactly
    when it is the cipher of a vector below [2^q] and [y + n·r^(2ⁿ⁺¹)
    = ((y + u)·u) & (r − 1)u′]. *)
Theorem cipher_nat_iff (q n y : nat) (hq : n + 1 < q)
  : y = cipher (nat_pow 2 (4 * q)) vec_pred n
    <-> (y = nat_meet y ((nat_pow 2 q - 1) * cipher (nat_pow 2 (4 * q)) vec_one n))
        * (y + n * nat_pow (nat_pow 2 (4 * q)) (nat_pow 2 (S n))
           = nat_meet ((y + cipher (nat_pow 2 (4 * q)) vec_one n) * cipher (nat_pow 2 (4 * q)) vec_one n)
               ((nat_pow 2 (4 * q) - 1) * cipher (nat_pow 2 (4 * q)) vec_one' (S n))).
Proof.
  assert (hq' : S n < q) by exact (transport (fun x => x < q) (nat_add_comm n 1) hq).
  assert (hq0 : 0 < q) by exact (lt_leq_lt_trans (leq_zero_l _) (lt_trans (leq_refl _) hq')).
  assert (hnq : n < nat_pow 2 q)
    by exact (lt_trans (lt_trans (leq_refl _) hq') (nat_lt_pow_two q)).
  split.
  - intro ey.
    destruct (cipher_bounded n (nat_pow 2 q) vec_pred (nat_pow_two_pos q)
                (fun i _ hin => lt_leq_lt_trans (vec_pred_le i) (lt_leq_lt_trans hin hnq)))
      as [c [hc ec]].
    rewrite ey, (cipher_ext _ n vec_pred c (fun i hi hin => (ec i hi hin)^)).
    split; [exact (snd (cipher_code_iff q n _) (c; (hc, idpath))) |].
    refine (snd (cipher_nat_digits q n hq0 hnq c hc) _).
    intros [| [| i]] hi hin; [destruct (not_lt_zero_r _ hi) | |].
    + destruct n as [| n]; [exact (vec_set_eq _ _ _) |].
      rewrite (vec_set_ne _ _ _ _ (nat_lt_neq (leq_succ (leq_succ (leq_zero_l n))))).
      exact (ec 1 hi (leq_succ (leq_zero_l n))).
    + cbn [vec_up]. rewrite (ec (S i) (leq_succ (leq_zero_l _)) (leq_pred' hin)).
      destruct (leq_succ_dichotomy hin) as [e | l].
      * rewrite e, vec_set_eq. exact (ap nat_pred e)^.
      * rewrite (vec_set_ne _ _ _ _ (nat_lt_neq (leq_succ l))). exact (ec _ hi l).
  - intros [ecode eeq].
    destruct (fst (cipher_code_iff q n y) ecode) as [b [hb eb]].
    rewrite eb in eeq. pose proof (fst (cipher_nat_digits q n hq0 hnq b hb) eeq) as hd.
    (* [b₁ = 0] and [bᵢ₊₁ = bᵢ + 1], read off the digits. *)
    assert (hs : forall i, S i <= n -> b (S i) = i).
    { intro i; induction i as [| i IH]; intro hin.
      - pose proof (hd 1 (leq_refl 1) (leq_succ_r hin)) as h.
        rewrite (vec_set_ne _ _ _ _ (nat_lt_neq (leq_succ hin))) in h. exact h.
      - pose proof (hd (S (S i)) (leq_succ (leq_zero_l _)) (leq_succ_r hin)) as h.
        rewrite (vec_set_ne _ _ _ _ (nat_lt_neq (leq_succ hin))) in h. cbn [vec_up] in h.
        rewrite (IH (leq_succ_l hin)) in h. exact h. }
    rewrite eb. apply cipher_ext. intros [| i] hi hin; [destruct (not_lt_zero_r _ hi) |].
    exact (hs i hin).
Qed.

(** In base [4], [[0; 1]] is [0·4² + 1·4⁴]. *)
Example cipher_vec_pred_example : cipher 4 vec_pred 2 = 256 := idpath.
