(** Reading any number in base [r], and the square of a number whose
    base-[r] digits are [0] or [1]:
    - every [x] is [base_val r d K + rᴷy] with digits [d i < r]
      ([base_digits_exist]), and a number splits at any place
      ([base_val_split]);
    - [digit_trunc N d] keeps the first [N] digits of [d] and clears the
      rest ([base_val_trunc]);
    - if [d] has digits [0] or [1] and [x = base_val r d N], then [x² =
      Σ_p (Dₚ + 2Eₚ) rᵖ] with [D = digit_diag N d], which holds [dᵢ] at
      the place [2i] and [0] at the odd places, and every [Eₚ ≤ N]
      ([base_val_sq]). With [2N + 1 < r] these are the base-[r] digits
      of [x²], and in base [2ᵏ] masking by [1 + r + ⋯] keeps [D]
      ([nat_meet_digit_one]).
    The cross terms [2dᵢdⱼ] of [x²] are never counted: [E] is built
    by induction on [N] from [(d₀ + rX)² = d₀ + r(2d₀X + rX²)], and only
    its bound is kept.

    Original. The digits of a square are the convolution [Σ_{i+j=p}
    dᵢdⱼ], which the converse of [seqs_of_ones_dio] in Larchey-Wendling
    and Forster's Coq library of undecidability handles with a sums
    library; for 0-1 digits only its parity and a bound are needed, so
    none is built here.

    Contents:
    1. Truncated digit families and splitting
    2. Digits exist
    3. The diagonal
    4. The square of a 0-1 number

    Layer: Combinatorics.
    Dependencies: Combinatorics SparseCipher, DigitShift, BaseDigits,
    BinaryMeet, NatDouble, NatDivMod, NatNormalize; HoTT Basics, Types,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Combinatorics Require Import SparseCipher DigitShift BaseDigits BinaryMeet
  NatDouble NatDivMod NatNormalize.

Local Open Scope nat_scope.

(** * 1. Truncated digit families and splitting *)

(** [digit_trunc N d]: the digits [d 0, …, d (N − 1)], then [0]. *)
Fixpoint digit_trunc (N : nat) (d : nat -> nat) : nat -> nat
  := match N with
     | O => fun _ => O
     | S N => fun p => match p with O => d O | S p => digit_trunc N (fun i => d (S i)) p end
     end.

Example digit_trunc_example
  : (digit_trunc 2 S 0, digit_trunc 2 S 1, digit_trunc 2 S 2) = (1, 2, 0) := idpath.

Lemma digit_trunc_lt (N : nat) (d : nat -> nat) (p : nat) (h : p < N)
  : digit_trunc N d p = d p.
Proof.
  revert d p h; induction N as [| N IH]; intros d p h; [destruct (not_lt_zero_r _ h) |].
  destruct p as [| p]; [reflexivity |]. exact (IH _ p (leq_pred' h)).
Qed.

Lemma digit_trunc_ge (N : nat) (d : nat -> nat) (p : nat) (h : N <= p)
  : digit_trunc N d p = 0.
Proof.
  revert d p h; induction N as [| N IH]; intros d p h; [reflexivity |].
  destruct p as [| p]; [destruct (not_lt_zero_r _ h) |]. exact (IH _ p (leq_pred' h)).
Qed.

Lemma digit_trunc_bound (N B : nat) (d : nat -> nat) (hB : 0 < B) (hd : forall i, d i < B)
  (p : nat)
  : digit_trunc N d p < B.
Proof.
  destruct (leq_dichotomy N p) as [l | l].
  - rewrite (digit_trunc_ge N d p l). exact hB.
  - rewrite (digit_trunc_lt N d p l). exact (hd p).
Qed.

Lemma base_val_trunc (r N : nat) (d : nat -> nat)
  : base_val r (digit_trunc N d) N = base_val r d N.
Proof. exact (base_val_ext r N _ d (digit_trunc_lt N d)). Qed.

(** Splitting at the place [N]. *)
Lemma base_val_split (r N K : nat) (d : nat -> nat)
  : base_val r d (N + K) = base_val r d N + nat_pow r N * base_val r (fun i => d (N + i)) K.
Proof.
  revert d; induction N as [| N IH]; intro d; [exact (nat_mul_one_l _)^ |].
  rewrite nat_add_succ_l. cbn [base_val]. rewrite IH.
  change (nat_pow r (S N)) with (r * nat_pow r N).
  change (fun i => d (S N + i)) with (fun i => d (S (N + i))). nat_norm.
Qed.

(** * 2. Digits exist *)

Theorem base_digits_exist (r K x : nat) (hr : 0 < r)
  : {d : nat -> nat & (forall i, d i < r)
                      * {y : nat & (x = base_val r d K + nat_pow r K * y)%nat}}%type.
Proof.
  revert x; induction K as [| K IH]; intro x.
  - exists (fun _ => 0). refine (fun _ => hr, (x; _)). cbn; nat_norm.
  - destruct (IH (x / r)) as [d [hd [y ey]]].
    exists (fun i => match i with O => x mod r | S i => d i end).
    refine (_, (y; _)); [intros [| i]; [exact (nat_mod_lt_r x r hr) | exact (hd i)] |].
    cbn [base_val]. change (nat_pow r (S K)) with (r * nat_pow r K).
    refine (nat_div_mod_spec x r @ _). rewrite ey. change (fun i => d i) with d. nat_norm.
Qed.

(** * 3. The diagonal *)

(** [digit_diag N d]: the digit [dᵢ] at the place [2i] for [i < N], [0]
    elsewhere. *)
Fixpoint digit_diag (N : nat) (d : nat -> nat) : nat -> nat
  := match N with
     | O => fun _ => O
     | S N => fun p => match p with
                       | O => d O
                       | S O => O
                       | S (S p) => digit_diag N (fun i => d (S i)) p
                       end
     end.

Example digit_diag_example
  : (digit_diag 2 S 0, digit_diag 2 S 1, digit_diag 2 S 2, digit_diag 2 S 4) = (1, 0, 2, 0)
  := idpath.

Lemma digit_diag_double (N : nat) (d : nat -> nat) (i : nat) (h : i < N)
  : digit_diag N d (i + i) = d i.
Proof.
  revert d i h; induction N as [| N IH]; intros d i h; [destruct (not_lt_zero_r _ h) |].
  destruct i as [| i]; [reflexivity |].
  rewrite nat_add_succ_l, nat_add_succ_r. exact (IH _ i (leq_pred' h)).
Qed.

(** Every place is [2i] for some [i < N], or holds [0]. *)
Lemma digit_diag_cases (N : nat) (d : nat -> nat) (p : nat)
  : ((digit_diag N d p = 0) + {i : nat & (i < N) * (p = i + i)%nat})%type.
Proof.
  revert d p; induction N as [| N IH]; intros d p; [left; reflexivity |].
  destruct p as [| [| p]].
  - right. exact (0; (leq_succ (leq_zero_l N), idpath)).
  - left. reflexivity.
  - destruct (IH (fun i => d (S i)) p) as [z | [i [hi e]]]; [left; exact z |].
    right. refine (S i; (leq_succ hi, _)).
    rewrite nat_add_succ_l, nat_add_succ_r, e. reflexivity.
Qed.

Lemma digit_diag_lt (N : nat) (d : nat -> nat) (hd : forall i, d i < 2) (p : nat)
  : digit_diag N d p < 2.
Proof.
  revert d hd p; induction N as [| N IH]; intros d hd p; [exact _ |].
  destruct p as [| [| p]]; [exact (hd 0) | exact _ | exact (IH _ (fun i => hd (S i)) p)].
Qed.

(** * 4. The square of a 0-1 number *)

Lemma nat_mul_small (a b : nat) (ha : a < 2) (hb : b < 2) : a * b <= 1.
Proof.
  destruct a as [| [| a]]; [exact _ | | destruct (not_lt_zero_r _ (leq_pred' (leq_pred' ha)))].
  rewrite nat_mul_one_l. exact (leq_pred' hb).
Qed.

(** The digits of [x²] for 0-1 digits: the diagonal plus twice a family
    bounded by [N]. *)
Theorem base_val_sq (r N : nat) (d : nat -> nat) (hd : forall i, d i < 2)
  (hz : forall i, N <= i -> d i = 0)
  : {E : nat -> nat & (base_val r d N * base_val r d N
                       = base_val r (fun p => digit_diag N d p + 2 * E p) (N + N))%nat
      * (forall p, E p <= N)}%type.
Proof.
  revert d hd hz; induction N as [| N IH]; intros d hd hz.
  - exists (fun _ => 0). exact (idpath, fun _ => leq_refl 0).
  - destruct (IH (fun i => d (S i)) (fun i => hd (S i)) (fun i hi => hz (S i) (leq_succ hi)))
      as [E [eE hE]].
    exists (fun p => match p with
                     | O => O
                     | S O => d 0 * d 1
                     | S (S p) => d 0 * d (S (S p)) + E p
                     end).
    refine (_, _).
    + set (Y := base_val r (fun i => d (S (S i))) (N + N)).
      assert (eX : base_val r (fun i => d (S i)) N = d 1 + r * Y).
      { rewrite <- (base_val_extend r N (S N) (fun i => d (S i))
                      (fun i hi => hz (S i) (leq_succ hi))).
        rewrite nat_add_succ_r. reflexivity. }
      rewrite nat_add_succ_l, nat_add_succ_r. cbn [base_val digit_diag].
      assert (eF : base_val r (fun i => digit_diag N (fun i => d (S i)) i
                                        + 2 * (d 0 * d (S (S i)) + E i)) (N + N)
                   = base_val r (fun i => (digit_diag N (fun i => d (S i)) i + 2 * E i)
                                          + (2 * d 0) * d (S (S i))) (N + N)).
      { apply base_val_ext. intros i _. nat_norm. }
      rewrite eF, <- base_val_add, <- eE, <- base_val_scale. fold Y. rewrite eX.
      pose proof (hd 0) as h0. destruct (d 0) as [| [| d0]];
        [nat_norm | nat_norm | destruct (not_lt_zero_r _ (leq_pred' (leq_pred' h0)))].
    + intros [| [| p]].
      * exact (leq_zero_l _).
      * exact (leq_trans (nat_mul_small _ _ (hd 0) (hd 1)) (leq_succ (leq_zero_l N))).
      * exact (nat_add_monotone (nat_mul_small _ _ (hd 0) (hd _)) (hE p)).
Qed.

(** In base [2ᵏ], masking a digit [s + 2e], [s < 2], by [1] keeps [s]. *)
Lemma nat_meet_digit_one (s e : nat) (hs : s < 2) : nat_meet (s + 2 * e) 1 = s.
Proof.
  refine (nat_meet_block 1 s e 1 0 hs (leq_refl 2) @ _).
  rewrite nat_meet_zero_r, nat_mul_zero_r, nat_add_zero_r.
  destruct s as [| [| s]]; [reflexivity | reflexivity |].
  destruct (not_lt_zero_r _ (leq_pred' (leq_pred' hs))).
Qed.

Lemma nat_meet_one_lt (x : nat) : nat_meet x 1 < 2.
Proof.
  destruct (nat_parity x) as [[a e] | [a e]]; destruct e^; change 1 with (S (nat_double 0)).
  - rewrite nat_meet_even_odd, nat_meet_zero_r. exact _.
  - rewrite nat_meet_odd_odd, nat_meet_zero_r. exact _.
Qed.

(** [x = 1 + r²] in base [4] has digits [1, 0, 1]; [x² = 1 + 2·4² + 4⁴]
    has the diagonal [1, 0, 1, 0, 1] and [E = 0, 0, 1, 0, 0]. *)
Example base_val_sq_example
  : (base_val 4 (digit_trunc 3 (fun i => match i with 1 => 0 | _ => 1 end)) 3,
     base_val 4 (fun p => digit_diag 3 (fun i => match i with 1 => 0 | _ => 1 end) p
                          + 2 * (match p with 2 => 1 | _ => 0 end)) 6)
    = (17, 289)
  := idpath.
