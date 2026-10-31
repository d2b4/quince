(** Masks on sparse ciphers. With [u] the cipher of [[1; …; 1]]
    ([vec_one]) and [u′] that of [[0; 1; …; 1]] ([vec_one']), masking
    by [(r − 1)u′] in base [r = 2ᵏ] keeps the digits [bᵢcᵢ] at the
    places [2ⁱ⁺¹] of a product of ciphers and erases the cross terms,
    so [au & (r − 1)u′ = bc & (r − 1)u′] holds exactly when
    [aᵢ = bᵢcᵢ] for every [i] ([cipher_mask_iff]); for [r = 2^(4q)]
    and components below [2^q] the bound on the digits holds
    ([digit_cross_lt], [cipher_mask_iff_pow]). A digit below [2ᵏ] is
    kept by a mask of [k] ones ([nat_meet_ones]).

    Original, following Larchey-Wendling and Forster, "Hilbert's tenth
    problem in Coq (extended version)", LMCS 18:1 (2022), arXiv
    2003.04604v5, Appendix C, equation (C.3), pp. 35:38-35:40, which
    reformulates Matiyasevich's equation (40) and gives no proof that
    no digit overflows. Moved from Combinatorics/SparseCipher on
    2026-10-31 (S4-17).

    Contents:
    1. Masks of ones
    2. Parallel product

    Layer: Combinatorics.
    Dependencies: Combinatorics SparseCipher, DigitShift, BaseDigits,
    BinaryMeet, NatPow, NatDouble, NatNormalize; HoTT Basics, Types,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Combinatorics Require Import NatPow BaseDigits BinaryMeet NatDouble NatNormalize
  DigitShift SparseCipher.

Local Open Scope nat_scope.

(** * 1. Masks of ones *)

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

(** * 2. Parallel product *)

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
