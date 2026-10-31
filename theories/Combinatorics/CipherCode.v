(** Recognising ciphers. In base [r = 2^(4q)], with [u] the cipher of
    [[1; …; 1]] ([n] places), a number [a] is the cipher of a vector
    whose entries are below [2^q] exactly when [a = a & (2^q − 1)u]
    ([cipher_code_iff]): the mask [(2^q − 1)u] has the digit [2^q − 1]
    at each place [2ⁱ] and [0] elsewhere ([cipher_const]), so the AND
    keeps [a] only when [a] has no other digits and those are below
    [2^q]. The constant vector [[x; …; x]] has the cipher [x·u]
    ([cipher_const]), and [+] acts entry by entry on such ciphers
    ([cipher_add_iff_pow]).

    Original, following Larchey-Wendling and Forster, "Hilbert's tenth
    problem in Coq (extended version)", LMCS 18:1 (2022), arXiv
    2003.04604v5, section 5.2, p. 35:16, and the statements of
    [Code_dio] and [Const_dio] in the authors' Coq library of
    undecidability (MPL-2.0, commit 11c41e06,
    [theories/H10/Matija/cipher.v]), read for their statements only.
    The library writes [a ≲ (2^q − 1)u] for the bitwise order; here it
    is [a = a & (2^q − 1)u].

    Contents:
    1. Constant vectors
    2. Ciphers of vectors below [2^q]
    3. Addition

    Layer: Combinatorics.
    Dependencies: Combinatorics NatPow, SparseCipher, DigitShift,
    CipherMask, BaseDigits, BaseSquare, BinaryMeet; HoTT Basics, Types,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Combinatorics Require Import NatPow SparseCipher DigitShift CipherMask BaseDigits
  BaseSquare BinaryMeet.

Local Open Scope nat_scope.

(** * 1. Constant vectors *)

Lemma digit_shift_unit_scale (K x p : nat)
  : digit_shift K (digit_unit x) p = x * digit_shift K (digit_unit 1) p.
Proof.
  revert p; induction K as [|K IH]; intro p.
  - destruct p as [|p].
    + exact (nat_mul_one_r x)^.
    + exact (nat_mul_zero_r x)^.
  - destruct p as [|p].
    + exact (nat_mul_zero_r x)^.
    + exact (IH p).
Qed.

Lemma sparse_scale_one (x n p : nat) : x * sparse vec_one n p = sparse (fun _ => x) n p.
Proof.
  induction n as [|n IH].
  - exact (nat_mul_zero_r x).
  - change (x * (sparse vec_one n p + digit_shift (nat_pow 2 (S n)) (digit_unit 1) p)
            = sparse (fun _ => x) n p + digit_shift (nat_pow 2 (S n)) (digit_unit x) p).
    rewrite nat_dist_l, IH, (digit_shift_unit_scale _ x). reflexivity.
Qed.

(** The constant vector [[x; …; x]] has the cipher [x·u]. *)
Theorem cipher_const (r x n : nat) : x * cipher r vec_one n = cipher r (fun _ => x) n.
Proof.
  unfold cipher. rewrite base_val_scale. apply base_val_ext. intros p _.
  exact (sparse_scale_one x n p).
Qed.

(** [[3; 3]] in base [16]: [3·16² + 3·16⁴]. *)
Example cipher_const_example : cipher 16 (fun _ => 3) 2 = 3 * 16 * 16 + 3 * 16 * 16 * 16 * 16
  := idpath.

(** * 2. Ciphers of vectors below [2^q] *)

Lemma nat_meet_le_r (a b : nat) : nat_meet a b <= b.
Proof.
  destruct (fst (nat_meet_iff a b (nat_meet a b)) idpath) as [x [y [_ [e _]]]].
  exact (transport (fun t => nat_meet a b <= t) e^ (leq_add_r _ _)).
Qed.

Lemma nat_pred_lt (x : nat) (hx : 0 < x) : x - 1 < x.
Proof.
  exact (transport (fun t => S (x - 1) <= t) (nat_add_comm 1 (x - 1) @ nat_add_sub_l_cancel hx)
           (leq_refl _)).
Qed.

Lemma nat_le_four_mul (q : nat) : q <= 4 * q.
Proof. exact (leq_add_r q _). Qed.

Lemma nat_pow_two_le_cipher (q : nat) : nat_pow 2 q <= nat_pow 2 (4 * q).
Proof. exact (nat_pow_l_monotone 1 (nat_le_four_mul q)). Qed.

(** A vector below [2^q] in base [2^(4q)]: [a] is its cipher exactly
    when [a] keeps all its bits under the mask [(2^q − 1)u]. *)
Theorem cipher_code_iff (q n a : nat)
  : a = nat_meet a ((nat_pow 2 q - 1) * cipher (nat_pow 2 (4 * q)) vec_one n)
    <-> {b : nat -> nat & (forall i, b i < nat_pow 2 q)
                         * (a = cipher (nat_pow 2 (4 * q)) b n)}%type.
Proof.
  set (k := 4 * q). set (r := nat_pow 2 k). set (N := S (nat_pow 2 n)).
  set (m := sparse (fun _ => nat_pow 2 q - 1) n).
  assert (hr : 0 < r) by exact (nat_pow_two_pos k).
  assert (hq1 : nat_pow 2 q - 1 < nat_pow 2 q) by exact (nat_pred_lt _ (nat_pow_two_pos q)).
  assert (hqr : nat_pow 2 q <= r) by exact (nat_pow_two_le_cipher q).
  assert (hmq : forall p, m p < nat_pow 2 q)
    by exact (sparse_lt _ n _ (nat_pow_two_pos q) (fun _ => hq1)).
  assert (hm : forall p, m p < r) by exact (fun p => lt_lt_leq_trans (hmq p) hqr).
  assert (hM : (nat_pow 2 q - 1) * cipher r vec_one n = base_val r m N)
    by exact (cipher_const r _ n).
  change (a = nat_meet a ((nat_pow 2 q - 1) * cipher r vec_one n)
          <-> {b : nat -> nat & (forall i, b i < nat_pow 2 q) * (a = cipher r b n)}%type).
  rewrite hM. split.
  - intro e.
    assert (ha : a < nat_pow r N).
    { refine (lt_leq_lt_trans _ (base_val_lt r N m hm)).
      exact (transport (fun t => t <= base_val r m N) e^ (nat_meet_le_r _ _)). }
    destruct (base_digits_exist r N a hr) as [d [hd [y ey]]].
    assert (ey' : a = base_val r d N).
    { destruct y as [|y].
      - rewrite nat_mul_zero_r, nat_add_zero_r in ey. exact ey.
      - apply Empty_rec. refine (lt_irrefl _ (lt_leq_lt_trans _ ha)).
        rewrite ey, nat_mul_succ_r. exact (leq_trans (leq_add_l _ _) (leq_add_l _ _)). }
    set (d' := fun p => nat_meet (d p) (m p)).
    assert (hd' : forall p, d' p < r) by exact (fun p => lt_leq_lt_trans (nat_meet_le_l _ _) (hd p)).
    assert (em : nat_meet a (base_val r m N) = base_val r d' N).
    { rewrite ey'. exact (base_val_meet k N d m hd hm). }
    pose proof (base_val_unique r N d d' hd hd' (ey'^ @ e @ em)) as eu.
    exists (fun i => d' (nat_pow 2 i)). split.
    + intro i. exact (lt_leq_lt_trans (nat_meet_le_r _ _) (hmq _)).
    + refine (ey' @ base_val_ext r N d d' eu @ _). unfold cipher. apply base_val_ext. intros p _.
      destruct (sparse_cases n p) as [z | [i [[hi hin] ep]]].
      * rewrite (z (fun i => d' (nat_pow 2 i))). unfold d'.
        exact (ap (nat_meet (d p)) (z _) @ nat_meet_zero_r _).
      * destruct ep^. exact (sparse_at (fun i => d' (nat_pow 2 i)) n i hi hin)^.
  - intros [b [hb ea]]. rewrite ea. unfold cipher.
    assert (hs : forall p, sparse b n p < r)
      by exact (sparse_lt b n r hr (fun i => lt_lt_leq_trans (hb i) hqr)).
    refine (_ @ (base_val_meet k _ _ _ hs hm)^). apply base_val_ext. intros p _.
    destruct (sparse_cases n p) as [z | [i [[hi hin] ep]]].
    + rewrite (z b). unfold m. rewrite (z (fun _ => _)). reflexivity.
    + destruct ep^. unfold m. rewrite !(sparse_at _ n i hi hin).
      exact (nat_meet_ones q (b i) (hb i))^.
Qed.

(** * 3. Addition *)

(** [+] on ciphers in base [2^(4q)] of vectors below [2^q]. *)
Theorem cipher_add_iff_pow (q n : nat) (hq : 0 < q) (a b c : nat -> nat)
  (ha : forall i, a i < nat_pow 2 q) (hb : forall i, b i < nat_pow 2 q)
  (hc : forall i, c i < nat_pow 2 q)
  : cipher (nat_pow 2 (4 * q)) a n = cipher (nat_pow 2 (4 * q)) b n + cipher (nat_pow 2 (4 * q)) c n
    <-> (forall i, 0 < i -> i <= n -> a i = b i + c i).
Proof.
  assert (h1 : 1 < nat_pow 2 q) by exact (nat_pow_two_lt (i := 0) hq).
  refine (cipher_add_iff _ n a b c (fun i => lt_lt_leq_trans (ha i) (nat_pow_two_le_cipher q)) _).
  intro i. pose proof (digit_cross_lt q (b i) 1 (c i) 1 hq (hb i) h1 (hc i) h1) as l.
  rewrite !nat_mul_one_r in l. exact l.
Qed.
