(** The ciphers [u] of [[1; …; 1]] (length [n]) and [u′] of [[0; 1; …;
    1]] (length [n + 1]) in base [r], and the equations that describe
    them through [u²]: with [w] the number whose [2ⁿ⁺¹ + 1] digits are
    all [1],
    - [1 + (r − 1)w = r^(2ⁿ⁺¹ + 1)] ([all_ones_eq]);
    - [u² & w = u′] and [u² = u′ + (u² & 2w)] ([cipher_one_sq_meet]);
    - [r² + u′ = u + r^(2ⁿ⁺¹)] ([cipher_one_shift]);
    - [r⁴] divides [u′] ([cipher_one'_div]).
    The digits of [u²] are [1] at the places [2ⁱ⁺¹] (the diagonal
    terms) and [2] or [0] elsewhere (the cross terms [2r^(2ⁱ+2ʲ)]), so
    [& w] keeps the first and [& 2w] the second ([cipher_one_sq]).

    Original, following Larchey-Wendling and Forster, "Hilbert's tenth
    problem in Coq (extended version)", LMCS 18:1 (2022), arXiv
    2003.04604v5, section 5.2, p. 35:16: [u] and [u′] are "obtained by
    masking [u²] with [w] and [2w]". The system of equations is the one
    in the authors' Coq library of undecidability (MPL-2.0, commit
    11c41e06, [theories/H10/Matija/cipher.v], [seqs_of_ones_dio]), read
    for its statement only; the proofs here are written fresh, with the
    digit families of [Combinatorics/SparseCipher] in place of sums.
    That the system has no other solutions is not proved here.

    Contents:
    1. Shifts of sums and of shifts
    2. The all-ones number
    3. The digits of [u²]
    4. The equations for [u] and [u′]

    Layer: Combinatorics.
    Dependencies: Combinatorics NatPow, SparseCipher, DigitShift,
    CipherMask, BaseDigits, BinaryMeet, NatDouble, NatNormalize; HoTT
    Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Combinatorics Require Import NatPow SparseCipher DigitShift CipherMask BaseDigits
  BinaryMeet NatDouble NatNormalize.

Local Open Scope nat_scope.

(** * 1. Shifts of sums and of shifts *)

Lemma digit_shift_plus (K : nat) (f g : nat -> nat) (p : nat)
  : digit_shift K (fun m => f m + g m) p = digit_shift K f p + digit_shift K g p.
Proof.
  revert p; induction K as [| K IH]; intro p; [reflexivity |].
  destruct p as [| p]; [reflexivity | exact (IH p)].
Qed.

Lemma digit_shift_scale (K c : nat) (f : nat -> nat) (p : nat)
  : digit_shift K (fun m => c * f m) p = c * digit_shift K f p.
Proof.
  revert p; induction K as [| K IH]; intro p; [reflexivity |].
  destruct p as [| p]; [cbn; nat_norm | exact (IH p)].
Qed.

Lemma digit_shift_shift (K J : nat) (e : nat -> nat) (p : nat)
  : digit_shift K (digit_shift J e) p = digit_shift (K + J) e p.
Proof.
  revert p; induction K as [| K IH]; intro p; [reflexivity |].
  destruct p as [| p]; [reflexivity | exact (IH p)].
Qed.

Lemma digit_shift_unit_zero (K p : nat) : digit_shift K (digit_unit 0) p = 0.
Proof.
  destruct (dec (p = K)) as [e | ne].
  - destruct e^. exact (digit_shift_unit_eq K 0).
  - exact (digit_shift_unit_ne K 0 p ne).
Qed.

(** * 2. The all-ones number *)

(** [w = 1 + r + ⋯ + r^(L−1)] satisfies [1 + (r − 1)w = rᴸ]; here [r =
    r′ + 1]. *)
Lemma all_ones_eq (r' L : nat)
  : 1 + r' * base_val (S r') (fun _ => 1) L = nat_pow (S r') L.
Proof.
  induction L as [| L IH]; [cbn; nat_norm |].
  cbn [base_val]. change (nat_pow (S r') (S L)) with (S r' * nat_pow (S r') L).
  rewrite <- IH. nat_norm.
Qed.

Example all_ones_example : base_val 10 (fun _ => 1) 4 = 1111 := idpath.

(** * 3. The digits of [u²] *)

(** [u² = Σ_p (u′_p + 2Eₚ) rᵖ] with every [Eₚ ≤ 1]: [u′] gives the
    diagonal digits and [E] marks the cross terms. *)
Theorem cipher_one_sq (r n : nat)
  : {E : nat -> nat & (cipher r vec_one n * cipher r vec_one n
                       = base_val r (fun p => sparse vec_one' (S n) p + 2 * E p)
                           (S (nat_pow 2 (S n))))%nat
      * (forall p, E p < 2)
      * (forall p, nat_pow 2 (S n) < p -> E p = 0)}%type.
Proof.
  induction n as [| n [E [[eE hE] hEz]]].
  - exists (fun _ => 0). refine (_, fun _ => leq_succ (leq_zero_l _), fun _ _ => idpath).
    unfold cipher. rewrite !(base_val_zero r _ (fun _ => 0) (fun i => idpath)).
    symmetry. apply base_val_zero. intro p. cbn [sparse].
    rewrite (digit_shift_unit_zero 2 p). reflexivity.
  - set (K := nat_pow 2 (S n)) in *.
    assert (hK : nat_pow 2 n < K) by exact (nat_pow_two_lt (leq_refl _)).
    assert (eKK : nat_pow 2 (S (S n)) = K + K)
      by exact (nat_pow_two_succ (S n) @ nat_double_plus K).
    pose (Z p := sparse vec_one n p + sparse vec_one (S n) p).
    assert (eZ : cipher r vec_one n + cipher r vec_one (S n) = base_val r Z (S K)).
    { rewrite <- (cipher_extend r vec_one n K (leq_succ_l hK)).
      exact (base_val_add _ _ _ _). }
    assert (eU : cipher r vec_one (S n) * cipher r vec_one (S n)
                 = cipher r vec_one n * cipher r vec_one n
                   + nat_pow r K * (cipher r vec_one n + cipher r vec_one (S n))).
    { rewrite !cipher_succ. change (nat_pow 2 (S n)) with K. unfold vec_one. nat_norm. }
    rewrite eU, eZ, eE, base_val_shift.
    assert (hDz : forall p, S K <= p -> sparse vec_one' (S n) p + 2 * E p = 0).
    { intros p hp. rewrite (sparse_above _ (S n) p hp), (hEz p hp). reflexivity. }
    rewrite <- (base_val_extend r (S K) K _ hDz).
    exists (fun p => E p + digit_shift K (sparse vec_one n) p).
    assert (hlo : forall p, p <= K -> digit_shift K (sparse vec_one n) p = 0).
    { intros p hp. destruct (leq_dichotomy K p) as [l | l].
      - rewrite (digit_shift_ge _ _ p l), (leq_antisym hp l), nat_sub_cancel.
        exact (sparse_zero _ _).
      - exact (digit_shift_lt _ _ p l). }
    refine (_, _, _).
    + rewrite eKK. change (S K + K) with (S (K + K)).
      rewrite <- (nat_add_succ_r K K), (base_val_add r _ _ (digit_shift K Z)).
      apply base_val_ext. intros p _.
      unfold Z. cbn [sparse]. change (vec_one' (S (S n))) with 1. change (vec_one (S n)) with 1.
      rewrite digit_shift_plus, (digit_shift_plus K (sparse vec_one n)), digit_shift_shift.
      rewrite eKK. change (nat_pow 2 (S n)) with K. nat_norm.
    + intro p. destruct (leq_dichotomy p K) as [l | l].
      * rewrite (hlo p l), nat_add_zero_r. exact (hE p).
      * rewrite (hEz p l), (digit_shift_ge K _ p (leq_succ_l l)).
        exact (sparse_lt vec_one n 2 (leq_succ (leq_zero_l _)) (fun i => leq_refl _) _).
    + intros p hp. rewrite eKK in hp.
      assert (l : K < p) by exact (lt_leq_lt_trans (leq_add_r K K) hp).
      rewrite (hEz p l), (digit_shift_ge K _ p (leq_succ_l l)).
      exact (sparse_above _ n _ (lt_trans hK (lt_moveL_nV K hp))).
Qed.

(** * 4. The equations for [u] and [u′] *)

Lemma nat_meet_small_digit (s e : nat) (hs : s < 2) (he : e < 2)
  : (nat_meet (s + 2 * e) 1 = s) * (nat_meet (s + 2 * e) 2 = 2 * e).
Proof.
  destruct s as [| [| s]]; [| | destruct (not_lt_zero_r _ (leq_pred' (leq_pred' hs)))];
    (destruct e as [| [| e]]; [| | destruct (not_lt_zero_r _ (leq_pred' (leq_pred' he)))]);
    exact (idpath, idpath).
Qed.

(** Masking [u²] by [w] gives [u′], and by [2w] the rest, for [r = 2ᵏ],
    [k ≥ 2]. *)
Theorem cipher_one_sq_meet (k n : nat) (hk : 2 <= k)
  : let r := nat_pow 2 k in
    let u := cipher r vec_one n in
    let w := base_val r (fun _ => 1) (S (nat_pow 2 (S n))) in
    (nat_meet (u * u) w = cipher r vec_one' (S n))
    * (u * u = cipher r vec_one' (S n) + nat_meet (u * u) (2 * w)).
Proof.
  cbv zeta.
  assert (h4 : 4 <= nat_pow 2 k) by exact (nat_pow_l_monotone 1 hk).
  assert (h1 : forall i, (fun _ : nat => 1) i < nat_pow 2 k)
    by exact (fun _ => leq_trans (leq_succ (leq_succ (leq_zero_l 2))) h4).
  assert (h2 : forall i, (fun _ : nat => 2 * 1) i < nat_pow 2 k)
    by exact (fun _ => leq_trans (leq_succ_r (leq_refl 3)) h4).
  destruct (cipher_one_sq (nat_pow 2 k) n) as [E [[eE hE] _]].
  assert (hs : forall p, sparse vec_one' (S n) p < 2).
  { refine (sparse_lt _ _ _ (leq_succ (leq_zero_l _)) _ ). intros [| [| i]]; exact _. }
  assert (hd : forall p, sparse vec_one' (S n) p + 2 * E p < nat_pow 2 k).
  { intro p. refine (leq_trans _ h4).
    destruct (nat_meet_small_digit _ _ (hs p) (hE p)) as [_ _].
    pose proof (hs p) as a; pose proof (hE p) as b.
    destruct (sparse vec_one' (S n) p) as [| [| s]], (E p) as [| [| e]];
      first [ exact _ | destruct (not_lt_zero_r _ (leq_pred' (leq_pred' a)))
            | destruct (not_lt_zero_r _ (leq_pred' (leq_pred' b))) ]. }
  rewrite eE, base_val_scale.
  rewrite (base_val_meet k _ _ _ hd h1), (base_val_meet k _ _ _ hd h2).
  refine (_, _).
  - apply base_val_ext. intros p _. exact (fst (nat_meet_small_digit _ _ (hs p) (hE p))).
  - unfold cipher. rewrite base_val_add. apply base_val_ext. intros p _.
    rewrite (snd (nat_meet_small_digit _ _ (hs p) (hE p))). reflexivity.
Qed.

(** [u′ + r² = u + r^(2ⁿ⁺¹)]: [u′] drops the place [2] and adds the place
    [2ⁿ⁺¹]. *)
Theorem cipher_one_shift (r n : nat)
  : r * r + cipher r vec_one' (S n) = cipher r vec_one n + nat_pow r (nat_pow 2 (S n)).
Proof.
  induction n as [| n IH].
  - rewrite !cipher_succ. unfold cipher.
    rewrite !(base_val_zero r _ (sparse _ 0) (fun i => idpath)).
    change (vec_one' 1) with 0. change (vec_one 1) with 1.
    change (nat_pow 2 1) with 2. change (nat_pow r 2) with (r * (r * 1)). nat_norm.
  - rewrite (cipher_succ r vec_one' (S n)), (cipher_succ r vec_one n).
    change (vec_one' (S (S n))) with 1. change (vec_one (S n)) with 1.
    refine (_ @ ap (fun t => t + nat_pow r (nat_pow 2 (S (S n)))) IH @ _); nat_norm.
Qed.

(** [r⁴] divides [u′]: its lowest place is [4]. *)
Theorem cipher_one'_div (r n : nat)
  : {t : nat & cipher r vec_one' (S n) = nat_pow r 4 * t}.
Proof.
  induction n as [| n [t et]].
  - exists 0. rewrite cipher_succ. unfold cipher.
    rewrite (base_val_zero r _ (sparse _ 0) (fun i => idpath)).
    change (vec_one' 1) with 0. nat_norm.
  - pose proof (nat_add_sub_r_cancel (nat_pow_two_pos n)) as ej.
    set (j := nat_pow 2 n - 1) in ej.
    exists (t + nat_pow r (4 * j)).
    rewrite cipher_succ, et. change (vec_one' (S (S n))) with 1.
    assert (e : nat_pow 2 (S (S n)) = 4 + 4 * j).
    { rewrite !nat_pow_two_succ, !nat_double_plus, <- ej. nat_norm. }
    rewrite e, nat_pow_add_r. nat_norm.
Qed.

(** In base [2], [n = 2]: [u = 2² + 2⁴], [u′ = 2⁴ + 2⁸]. In base [4], [n =
    1]: [u = 16], and [u² & w = 256 & 341 = 256 = u′]. *)
Example cipher_one_example
  : (cipher 2 vec_one 2, cipher 2 vec_one' 3,
     nat_meet (cipher 4 vec_one 1 * cipher 4 vec_one 1) (base_val 4 (fun _ => 1) 5),
     cipher 4 vec_one' 2)
    = (20, 272, 256, 256)
  := idpath.
