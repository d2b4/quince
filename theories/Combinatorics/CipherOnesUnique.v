(** The converse of [Combinatorics/CipherOnes]: in base [r = 2ᵏ], with
    [M = 2ⁿ⁺¹] and [2(M + 1) + 1 < r], the equations
    - [1 + (r − 1)w = r^(M+1)],
    - [u′ = u² & w],
    - [r² + u′ = u + r^M],
    - [r⁴ ∣ u′]
    have only [u] = the cipher of [[1; …; 1]] (length [n]) and [u′] =
    that of [[0; 1; …; 1]] (length [n + 1]) as solutions
    ([cipher_one_unique]; [cipher_one_unique_pow] for the source's [r =
    2^(4q)], [n + 1 < q]). The equation [u² = u′ + (u² & 2w)] of the
    source's system is not needed.

    The proof reads digits, not sums: [w] is the all-ones number
    ([all_ones_unique]); masking by it gives [u′] digits [0] or [1],
    and [r⁴ ∣ u′] clears the places [0, …, 3] ([cipher_sys_digits]); the
    shift equation puts a [1] at the place [M] of [u′] and makes [u] the
    number [u′] with the place [M] dropped and [1] added at the place
    [2] ([cipher_sys_shift]); masking [u²] by [w] keeps the diagonal of
    [u]'s digits ([Combinatorics/BaseSquare]), so the digit [εₚ] of [u′]
    is the digit [δ_{p/2}] of [u] at even places and [0] at odd ones.
    From [δ₂ = 1] these force [ε] to hold [1] at [4, 8, …, M] and
    nowhere else, by strong induction on the place
    ([cipher_digits_forced]).

    Original, following the statement of [seqs_of_ones_dio] in
    Larchey-Wendling and Forster's Coq library of undecidability
    (MPL-2.0, commit 11c41e06, [theories/H10/Matija/cipher.v]), read
    for its statement only, and their "Hilbert's tenth problem in Coq
    (extended version)", LMCS 18:1 (2022), arXiv 2003.04604v5, section
    5.2, p. 35:16. The library's converse ([const_1_cs]) works over a
    sums library with the exponents [kᵢ] of [u′ = Σ r^(kᵢ)]; the proof
    here is written fresh over digit families.

    Contents:
    1. The digits are forced
    2. The equations force the digits
    3. The system has only [u] and [u′] as solutions

    Layer: Combinatorics.
    Dependencies: Combinatorics NatPow, BaseSquare, CipherOnes,
    SparseCipher, DigitShift, CipherMask, BaseDigits, BinaryMeet, NatDouble,
    NatDivModLaws, NatNormalize; HoTT Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Combinatorics Require Import NatPow BaseSquare CipherOnes SparseCipher DigitShift
  CipherMask BaseDigits BinaryMeet NatDouble NatDivModLaws NatNormalize.

Local Open Scope nat_scope.

(** * 1. The digits are forced *)

Lemma nat_lt_two_cases (x : nat) (h : x < 2) : ((x = 0) + (x = 1))%type.
Proof.
  destruct x as [| [| x]]; [left; reflexivity | right; reflexivity |].
  destruct (not_lt_zero_r _ (leq_pred' (leq_pred' h))).
Qed.

Lemma nat_pow_two_ne_two (j : nat) : nat_pow 2 (S (S j)) <> 2.
Proof.
  intro e. pose proof (nat_pow_l_monotone 1 (leq_succ (leq_succ (leq_zero_l j)))) as h.
  rewrite e in h. exact (not_lt_zero_r _ (leq_pred' (leq_pred' h))).
Qed.

Local Definition zero_neq_one (e : 0 = 1) : Empty := neq_nat_zero_succ 0 e.

(** With [M = 2ⁿ⁺¹], [n ≥ 1]: if [ε] has digits [0] or [1], none below
    [4] or above [M], [δ] is [ε] with [1] added at the place [2] and
    cut at [M], and [ε] is the diagonal of [δ], then [ε] holds [1]
    exactly at [4, 8, …, M] and [δ] exactly at [2, 4, …, 2ⁿ]. *)
Theorem cipher_digits_forced (n : nat) (hn : 0 < n) (eps del : nat -> nat)
  (he2 : forall p, eps p < 2) (heL : forall p, S (nat_pow 2 (S n)) <= p -> eps p = 0)
  (he4 : forall p, p < 4 -> eps p = 0)
  (hd : forall p, p < nat_pow 2 (S n) -> del p = eps p + digit_shift 2 (digit_unit 1) p)
  (hdM : forall p, nat_pow 2 (S n) <= p -> del p = 0)
  (hed : forall p, p < S (nat_pow 2 (S n)) -> eps p = digit_diag (S (nat_pow 2 (S n))) del p)
  : (forall p, eps p = sparse vec_one' (S n) p) * (forall p, del p = sparse vec_one n p).
Proof.
  set (M := nat_pow 2 (S n)) in *.
  assert (h4M : 4 <= M) by exact (nat_pow_l_monotone 1 (leq_succ hn)).
  assert (hA : forall j, S (S j) <= S n -> eps (nat_pow 2 (S (S j))) = 1).
  { induction j as [| j IH]; intro hj.
    - change (nat_pow 2 2) with (2 + 2).
      rewrite (hed _ (leq_succ h4M)), (digit_diag_double _ del 2 (leq_trans _ (leq_succ_r h4M))).
      rewrite (hd 2 (leq_trans _ h4M)), (he4 2 _), digit_shift_unit_eq. reflexivity.
    - set (P := nat_pow 2 (S (S j))).
      assert (hP : P < M) by exact (nat_pow_two_lt hj).
      pose proof (nat_pow_l_monotone 1 hj) as hPP.
      rewrite nat_pow_two_succ, nat_double_plus in hPP |- *. fold P in hPP |- *.
      rewrite (hed _ (leq_succ hPP)), (digit_diag_double _ del P (leq_succ_r hP)).
      rewrite (hd P hP), (digit_shift_unit_ne 2 1 P (nat_pow_two_ne_two j)), nat_add_zero_r.
      exact (IH (leq_succ_l hj)). }
  assert (hB : forall p, eps p = 1 -> {i : nat & (0 < i) * (i <= S n) * (p = nat_pow 2 i)}%type).
  { refine (nat_ind_strong _ _). intros p IH e1.
    destruct (leq_dichotomy (S M) p) as [l | l];
      [rewrite (heL p l) in e1; destruct (zero_neq_one e1) |].
    rewrite (hed p l) in e1.
    destruct (digit_diag_cases (S M) del p) as [z | [j [hj ep]]];
      [rewrite z in e1; destruct (zero_neq_one e1) |].
    destruct ep^. rewrite (digit_diag_double _ _ j hj) in e1.
    destruct (leq_dichotomy M j) as [l' | l'];
      [rewrite (hdM j l') in e1; destruct (zero_neq_one e1) |].
    rewrite (hd j l') in e1.
    destruct (dec (j = 2)) as [e2 | ne2].
    - destruct e2^. exact (2; (leq_succ (leq_zero_l _), leq_succ hn, idpath)).
    - rewrite (digit_shift_unit_ne 2 1 j ne2), nat_add_zero_r in e1.
      destruct j as [| j']; [rewrite (he4 0 _) in e1; destruct (zero_neq_one e1) |].
      destruct (IH (S j') (leq_succ (leq_add_l _ _)) e1) as [i [[hi hin] ei]].
      refine (S i; (leq_succ (leq_zero_l _), _, _)).
      + destruct (leq_dichotomy (S n) i) as [l2 | l2]; [| exact l2].
        pose proof (nat_pow_l_monotone 1 l2) as h. rewrite <- ei in h.
        destruct (lt_irrefl _ (lt_leq_lt_trans h l')).
      + rewrite nat_pow_two_succ, nat_double_plus, <- ei. reflexivity. }
  refine (_, _).
  - intro p. destruct (sparse_cases (S n) p) as [z | [i [[hi hin] e]]].
    + rewrite z. destruct (nat_lt_two_cases _ (he2 p)) as [e0 | e1]; [exact e0 |].
      destruct (hB p e1) as [i [[hi hin] e]]. destruct e^.
      pose proof (z vec_one) as z1. rewrite (sparse_at _ _ i hi hin) in z1.
      destruct (zero_neq_one z1^).
    + destruct e^. rewrite (sparse_at _ _ i hi hin).
      destruct i as [| [| j]]; [destruct (not_lt_zero_r _ hi) | exact (he4 2 _) | exact (hA j hin)].
  - intro p. destruct (sparse_cases n p) as [z | [i [[hi hin] e]]].
    + rewrite z. destruct (leq_dichotomy M p) as [l | l]; [exact (hdM p l) |]. rewrite (hd p l).
      destruct (dec (p = 2)) as [e2 | ne2].
      * destruct e2^. pose proof (z vec_one) as z1.
        rewrite (sparse_at vec_one n 1 (leq_refl 1) hn) in z1. destruct (zero_neq_one z1^).
      * rewrite (digit_shift_unit_ne 2 1 p ne2), nat_add_zero_r.
        destruct (nat_lt_two_cases _ (he2 p)) as [e0 | e1]; [exact e0 |].
        destruct (hB p e1) as [i [[hi hin] e]]. destruct e^.
        destruct (leq_succ_dichotomy hin) as [ei | hin'].
        -- destruct ei^. destruct (lt_irrefl _ l).
        -- pose proof (z vec_one) as z1. rewrite (sparse_at _ _ i hi hin') in z1.
           destruct (zero_neq_one z1^).
    + destruct e^. rewrite (sparse_at _ _ i hi hin). change (vec_one i) with 1.
      rewrite (hd _ (nat_pow_two_lt (leq_succ hin))).
      destruct i as [| [| j]]; [destruct (not_lt_zero_r _ hi) | |].
      * change (nat_pow 2 1) with 2. rewrite (he4 2 _), digit_shift_unit_eq. reflexivity.
      * rewrite (hA j (leq_succ_r hin)), (digit_shift_unit_ne 2 1 _ (nat_pow_two_ne_two j)).
        reflexivity.
Qed.

(** * 2. The equations force the digits *)

(** [1 + (r − 1)w = rᴸ] makes [w] the all-ones number. *)
Lemma all_ones_unique (r L w : nat) (hr : 1 < r) (e : 1 + (r - 1) * w = nat_pow r L)
  : w = base_val r (fun _ => 1) L.
Proof.
  pose proof (all_ones_eq (r - 1) L) as e'.
  assert (er : S (r - 1) = r) by exact (nat_add_sub_r_cancel (leq_succ_l hr)).
  rewrite er in e'.
  assert (h0 : 0 < r - 1) by (rewrite <- er in hr; exact (leq_pred' hr)).
  exact (isinj_nat_mul_l (r - 1) h0 _ _ (isinj_nat_add_l 1 _ _ (e @ e'^))).
Qed.

(** Masking by [1 + r + ⋯ + r^(L−1)], [r = 2ᵏ], ignores the places from
    [L] on and keeps the lowest bit of each digit below. *)
Lemma base_val_meet_ones (k L Z : nat) (F : nat -> nat) (hF : forall i, F i < nat_pow 2 k)
  (hr : 1 < nat_pow 2 k)
  : nat_meet (base_val (nat_pow 2 k) F L + nat_pow (nat_pow 2 k) L * Z)
      (base_val (nat_pow 2 k) (fun _ => 1) L)
    = base_val (nat_pow 2 k) (fun p => nat_meet (F p) 1) L.
Proof.
  rewrite <- nat_pow_mul_r.
  pose proof (base_val_lt _ L F hF) as hx. pose proof (base_val_lt _ L (fun _ => 1) (fun _ => hr)) as hm.
  rewrite <- nat_pow_mul_r in hx, hm.
  pose proof (nat_meet_block (k * L) _ Z _ 0 hx hm) as e.
  rewrite nat_mul_zero_r, nat_add_zero_r, nat_meet_zero_r, nat_mul_zero_r, nat_add_zero_r in e.
  rewrite e. exact (base_val_meet k L F (fun _ => 1) hF (fun _ => hr)).
Qed.

(** From [1 + (r − 1)w = r^L], [u′ = u² & w] and [r⁴ ∣ u′], [r = 2ᵏ]:
    the digits of [u′] are [0] or [1], and [0] below [4] and from [L]
    on. *)
Lemma cipher_sys_digits (k L u u' w : nat) (hr : 1 < nat_pow 2 k)
  (ew : 1 + (nat_pow 2 k - 1) * w = nat_pow (nat_pow 2 k) L)
  (e1 : nat_meet (u * u) w = u')
  (e4 : {t : nat & u' = nat_pow (nat_pow 2 k) 4 * t})
  : {eps : nat -> nat & (forall p, eps p < 2) * (forall p, L <= p -> eps p = 0)
                        * (forall p, p < 4 -> eps p = 0)
                        * (u' = base_val (nat_pow 2 k) eps L)}%type.
Proof.
  rewrite (all_ones_unique _ L w hr ew) in e1.
  destruct (base_digits_exist (nat_pow 2 k) L (u * u) (leq_succ_l hr)) as [G [hG [y ey]]].
  rewrite ey, (base_val_meet_ones k L y G hG hr) in e1.
  rewrite <- (base_val_trunc _ L) in e1.
  set (eps := digit_trunc L (fun p => nat_meet (G p) 1)) in e1.
  assert (he2 : forall p, eps p < 2)
    by exact (digit_trunc_bound L 2 _ _ (fun i => nat_meet_one_lt (G i))).
  assert (heL : forall p, L <= p -> eps p = 0) by exact (digit_trunc_ge L _).
  refine (eps; (he2, heL, _, e1^)).
  destruct e4 as [t et]. rewrite <- e1 in et.
  assert (hlt : forall i, eps i < nat_pow 2 k) by exact (fun i => leq_trans (he2 i) hr).
  rewrite <- (base_val_extend _ L 4 eps heL), nat_add_comm, base_val_split in et.
  pose proof (base_val_lt _ 4 eps hlt) as h4.
  destruct (base_digit_unique h4 (leq_trans (leq_succ (leq_zero_l _)) h4)
              (et @ (nat_add_zero_l _)^)) as [e0 _].
  intros p hp.
  refine (base_val_unique _ 4 eps (fun _ => 0) hlt (fun _ => leq_succ_l hr) _ p hp).
  rewrite e0. exact (base_val_zero _ 4 _ (fun _ => idpath))^.
Qed.

(** The shift [r² + u′ = u + r^M], with [M > 2] and no digit of [u′] at
    [2], puts a [1] at the place [M] of [u′] and gives [u]'s digits. *)
Lemma cipher_sys_shift (r M u : nat) (eps : nat -> nat) (hr : 1 < r) (hM : 2 < M)
  (he2 : forall p, eps p < 2) (he4 : forall p, p < 4 -> eps p = 0)
  (e3 : r * r + base_val r eps (S M) = u + nat_pow r M)
  : (eps M = 1) * (u = base_val r (fun p => eps p + digit_shift 2 (digit_unit 1) p) M).
Proof.
  assert (eS : base_val r eps (S M) = base_val r eps M + nat_pow r M * eps M).
  { change (S M) with (1 + M). rewrite (nat_add_comm 1 M), base_val_split.
    cbn [base_val]. rewrite nat_mul_zero_r, !nat_add_zero_r. reflexivity. }
  assert (eB : r * r + base_val r eps M
               = base_val r (fun p => eps p + digit_shift 2 (digit_unit 1) p) M).
  { rewrite <- base_val_add, (base_val_shift_unit r 2 M 1 hM).
    change (nat_pow r 2) with (r * (r * 1)). nat_norm. }
  assert (hd : forall p, eps p + digit_shift 2 (digit_unit 1) p < r).
  { intro p. refine (leq_trans _ hr). destruct (dec (p = 2)) as [e | ne].
    - destruct e^. rewrite (he4 2 _), digit_shift_unit_eq. exact _.
    - rewrite (digit_shift_unit_ne 2 1 p ne), nat_add_zero_r. exact (he2 p). }
  pose proof (base_val_lt r M _ hd) as hlt.
  assert (e' : base_val r (fun p => eps p + digit_shift 2 (digit_unit 1) p) M
               + nat_pow r M * eps M = u + nat_pow r M).
  { rewrite <- eB, <- e3, eS. nat_norm. }
  destruct (nat_lt_two_cases _ (he2 M)) as [e0 | e1]; rewrite ?e0, ?e1 in e'.
  - rewrite nat_mul_zero_r, nat_add_zero_r in e'. rewrite e' in hlt.
    destruct (lt_irrefl _ (lt_leq_lt_trans (leq_add_l _ u) hlt)).
  - rewrite nat_mul_one_r in e'. exact (e1, (isinj_nat_add_r _ _ _ e')^).
Qed.

(** * 3. The system has only [u] and [u′] as solutions *)

(** For [r = 2ᵏ] with [2(2ⁿ⁺¹ + 1) + 1 < r] and [M = 2ⁿ⁺¹]: if [1 + (r −
    1)w = r^(M+1)], [u′ = u² & w], [r² + u′ = u + r^M] and [r⁴ ∣ u′],
    then [u] is the cipher of [[1; …; 1]] (length [n]) and [u′] that of
    [[0; 1; …; 1]] (length [n + 1]). The equation [u² = u′ + (u² & 2w)]
    is not needed. *)
Theorem cipher_one_unique (k n u u' w : nat)
  (hr : S (2 * S (nat_pow 2 (S n))) < nat_pow 2 k)
  (ew : 1 + (nat_pow 2 k - 1) * w = nat_pow (nat_pow 2 k) (S (nat_pow 2 (S n))))
  (e1 : nat_meet (u * u) w = u')
  (e3 : nat_pow 2 k * nat_pow 2 k + u' = u + nat_pow (nat_pow 2 k) (nat_pow 2 (S n)))
  (e4 : {t : nat & u' = nat_pow (nat_pow 2 k) 4 * t})
  : (u = cipher (nat_pow 2 k) vec_one n) * (u' = cipher (nat_pow 2 k) vec_one' (S n)).
Proof.
  assert (hr1 : 1 < nat_pow 2 k) by exact (leq_trans (leq_succ (leq_succ (leq_zero_l _))) hr).
  destruct (cipher_sys_digits k _ u u' w hr1 ew e1 e4) as [eps [[[he2 heL] he4] eu']].
  rewrite eu' in e3. rewrite eu'.
  set (r := nat_pow 2 k) in *. set (M := nat_pow 2 (S n)) in *.
  destruct n as [| n].
  - assert (hz : forall p, eps p = 0).
    { intro p. destruct (leq_dichotomy 4 p) as [l | l]; [| exact (he4 p l)].
      exact (heL p (leq_succ_l l)). }
    rewrite (base_val_zero r _ eps hz) in e3 |- *.
    change M with 2 in e3. change (nat_pow r 2) with (r * (r * 1)) in e3.
    rewrite nat_mul_one_r, nat_add_comm in e3.
    refine (isinj_nat_add_r _ u 0 e3^ @ _, _).
    + unfold cipher. exact (base_val_zero r _ _ (fun i => idpath))^.
    + rewrite cipher_succ. unfold cipher.
      rewrite (base_val_zero r _ (sparse _ 0) (fun i => idpath)).
      change (vec_one' 1) with 0. nat_norm.
  - assert (hM : 4 <= M) by exact (nat_pow_l_monotone 1 (leq_succ (leq_succ (leq_zero_l n)))).
    destruct (cipher_sys_shift r M u eps hr1 (leq_trans _ hM) he2 he4 e3) as [eM eu].
    rewrite <- (base_val_trunc r M) in eu.
    set (del := digit_trunc M _) in eu.
    assert (hdel2 : forall p, del p < 2).
    { refine (digit_trunc_bound M 2 _ _ _). intro p. destruct (dec (p = 2)) as [e | ne].
      - destruct e^. rewrite (he4 2 _), digit_shift_unit_eq. exact _.
      - rewrite (digit_shift_unit_ne 2 1 p ne), nat_add_zero_r. exact (he2 p). }
    assert (hdM : forall p, M <= p -> del p = 0) by exact (digit_trunc_ge M _).
    assert (hdL : forall p, S M <= p -> del p = 0) by exact (fun p hp => hdM p (leq_succ_l hp)).
    assert (euL : u = base_val r del (S M)).
    { rewrite eu, <- (base_val_extend r M 1 del hdM), nat_add_comm. reflexivity. }
    destruct (base_val_sq r (S M) del hdel2 hdL) as [E [eE hE]].
    assert (hF : forall p, digit_diag (S M) del p + 2 * E p < r).
    { intro p. refine (lt_leq_lt_trans _ hr).
      exact (nat_add_monotone (leq_pred' (digit_diag_lt _ _ hdel2 p))
               (nat_mul_l_monotone 2 (hE p))). }
    rewrite (all_ones_unique r _ w hr1 ew), euL, eE, base_val_split in e1.
    rewrite (base_val_meet_ones k _ _ _ hF hr1) in e1.
    assert (hed : forall p, p < S M -> eps p = digit_diag (S M) del p).
    { refine (base_val_unique r _ eps _ (fun i => leq_trans (he2 i) hr1)
                (fun i => leq_trans (digit_diag_lt _ _ hdel2 i) hr1) _).
      rewrite <- eu', <- e1. apply base_val_ext. intros p _.
      exact (nat_meet_digit_one _ _ (digit_diag_lt _ _ hdel2 p)). }
    destruct (cipher_digits_forced (S n) (leq_succ (leq_zero_l n)) eps del he2 heL he4
                (fun p hp => digit_trunc_lt M _ p hp) hdM hed) as [hes hds].
    refine (_, _).
    + rewrite euL, (base_val_ext r _ del _ (fun p _ => hds p)).
      exact (cipher_extend r vec_one (S n) M (leq_succ_l (nat_pow_two_lt (leq_refl _)))).
    + exact (base_val_ext r _ eps _ (fun p _ => hes p)).
Qed.

Lemma cipher_pow_bound (q n : nat) (hq : S n < q)
  : S (2 * S (nat_pow 2 (S n))) < nat_pow 2 (4 * q).
Proof.
  set (M := nat_pow 2 (S n)). set (X := nat_pow 2 q).
  assert (h1 : M + M <= X).
  { pose proof (nat_pow_l_monotone 1 hq) as h. rewrite nat_pow_two_succ, nat_double_plus in h.
    exact h. }
  assert (hX : 1 <= X) by exact (nat_pow_two_pos q).
  assert (hq1 : 1 <= q) by exact (leq_trans (leq_succ (leq_zero_l n)) (leq_succ_l hq)).
  assert (e4 : nat_pow 2 (4 * q) = X * nat_pow 2 (3 * q)).
  { refine (ap (nat_pow 2) (_ : 4 * q = q + 3 * q) @ nat_pow_add_r _ _ _). nat_norm. }
  assert (h8 : 8 <= nat_pow 2 (3 * q))
    by exact (nat_pow_l_monotone 1 (nat_mul_l_monotone 3 hq1)).
  rewrite e4. refine (leq_trans _ (nat_mul_l_monotone X h8)).
  assert (e : X * 8 = (X + 4 * X) + 3 * X) by nat_norm. rewrite e.
  refine (leq_trans _ (leq_add_r _ _)).
  assert (e' : S (S (2 * S M)) = (M + M) + 4 * 1) by nat_norm. rewrite e'.
  exact (nat_add_monotone h1 (nat_mul_l_monotone 4 hX)).
Qed.

(** The source's base [r = 2^(4q)], with [n + 1 < q]. *)
Theorem cipher_one_unique_pow (q n u u' w : nat) (hq : S n < q)
  (ew : 1 + (nat_pow 2 (4 * q) - 1) * w
        = nat_pow (nat_pow 2 (4 * q)) (S (nat_pow 2 (S n))))
  (e1 : nat_meet (u * u) w = u')
  (e3 : nat_pow 2 (4 * q) * nat_pow 2 (4 * q) + u'
        = u + nat_pow (nat_pow 2 (4 * q)) (nat_pow 2 (S n)))
  (e4 : {t : nat & u' = nat_pow (nat_pow 2 (4 * q)) 4 * t})
  : (u = cipher (nat_pow 2 (4 * q)) vec_one n)
    * (u' = cipher (nat_pow 2 (4 * q)) vec_one' (S n)).
Proof. exact (cipher_one_unique (4 * q) n u u' w (cipher_pow_bound q n hq) ew e1 e3 e4). Qed.
