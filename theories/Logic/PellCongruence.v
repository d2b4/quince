(** Congruences of the Pell sequences. For [a ≥ 1], [x_i + x_{i+2k} =
    2·x_k·x_{i+k}] ([pell_x_add_sub]), so [x_n] divides [x_i + x_j]
    whenever [i + j = 2n] ([pell_x_reflect]) and also [x_{2n+j} + x_j]
    ([pell_x_anti]). Hence [x] is periodic modulo [x_n] with period
    [4n] ([pell_x_period], [pell_x_period_mul]) and symmetric about [2n]
    ([pell_x_reflect4]). A congruence [a ≡ b (mod c)] carries over to
    [x_n] and [y_n] ([pell_cong_of_cong]), and for [y + c = a] and
    [2ay = t + y² + 1], [x_n ≡ y_n·c + yⁿ (mod t)]
    ([pell_x_sub_y_cong]): Mathlib's [x_sub_y_dvd_pow] with [a − y]
    named [c] and the modulus [2ay − y² − 1] named [t].

    Original, following the statements of Mathlib's
    [xn_modEq_x2n_add], [xn_modEq_x2n_sub], [xn_modEq_x4n_add],
    [xn_modEq_x4n_sub], [xy_modEq_of_modEq] and [x_sub_y_dvd_pow] in
    [Mathlib/NumberTheory/PellMatiyasevic.lean] (Apache-2.0, at commit
    56a005855ea1). Mathlib subtracts indices and values in ℤ; here
    each subtraction is moved to the other side ([i + j = 2n] for
    [x_{2n−j}]), and the reflection rests on the identity
    [pell_x_add_sub], which Mathlib does not state.

    Contents:
    1. Sums of [x] at reflected indices
    2. Periodicity modulo [x_n]
    3. Changing [a] modulo [c]
    4. [x_n] modulo [2ay − y² − 1]

    Layer: Logic.
    Dependencies: Logic Pell; Combinatorics NatCongruence, NatDivides,
    NatNormalize; HoTT Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Combinatorics Require Import NatDivides NatNormalize NatCongruence.
From Quince.Logic Require Import Pell.

Local Open Scope nat_scope.

(** * 1. Sums of [x] at reflected indices *)

(** [x_{n−k} + x_{n+k} = 2·x_n·x_k], written with [n = i + k]. *)
Theorem pell_x_add_sub (a i k : nat) (ha : 0 < a)
  : pell_x a i + pell_x a (i + k + k) = 2 * pell_x a (i + k) * pell_x a k.
Proof.
  rewrite (fst (pell_add a (i + k) k)), (snd (pell_add a i k)), (fst (pell_add a i k)).
  refine ((_ : _ = pell_x a i * (pell_d a * pell_y a k * pell_y a k + 1)
    + pell_x a i * pell_x a k * pell_x a k
    + 2 * pell_d a * pell_y a i * pell_y a k * pell_x a k) @ _); [nat_norm |].
  rewrite <- (pell_eq a k ha). nat_norm.
Qed.

(** [x_1 + x_5 = 2·x_3·x_2] at [a = 2]: [2 + 362 = 2·26·7]. *)
Example pell_x_add_sub_two : pell_x 2 1 + pell_x 2 5 = 2 * pell_x 2 3 * pell_x 2 2
  := idpath.

Lemma pell_x_reflect_le (a n i j : nat) (ha : 0 < a) (hi : i <= n) (h : i + j = n + n)
  : (pell_x a n | pell_x a i + pell_x a j).
Proof.
  destruct (equiv_leq_add i n hi) as [k ek]. destruct ek.
  assert (E : j = i + k + k).
  { apply (isinj_nat_add_l i). refine (h @ _). nat_norm. }
  rewrite E, pell_x_add_sub by exact ha.
  exists (2 * pell_x a k). rewrite (nat_add_comm i k). nat_norm.
Qed.

(** Mathlib's [xn_modEq_x2n_sub]: [x_{2n−j} + x_j ≡ 0 (mod x_n)]. *)
Theorem pell_x_reflect (a n i j : nat) (ha : 0 < a) (h : i + j = n + n)
  : (pell_x a n | pell_x a i + pell_x a j).
Proof.
  destruct (leq_dichotomy i n) as [hi | hi]; [exact (pell_x_reflect_le a n i j ha hi h) |].
  rewrite nat_add_comm. apply (pell_x_reflect_le a n j i ha); [| rewrite nat_add_comm; exact h].
  destruct (equiv_leq_add _ _ hi) as [k ek]. destruct ek.
  apply (equiv_leq_add j n)^-1. exists (S k). apply (isinj_nat_add_r n).
  refine (_ @ h). nat_norm.
Qed.

(** Mathlib's [xn_modEq_x2n_add]: [x_{2n+j} + x_j ≡ 0 (mod x_n)]. *)
Theorem pell_x_anti (a n j : nat) (ha : 0 < a)
  : (pell_x a n | pell_x a (n + n + j) + pell_x a j).
Proof.
  rewrite <- nat_add_assoc, (fst (pell_add a n (n + j))), (snd (pell_add a n j)).
  exists (pell_x a (n + j) + pell_d a * pell_y a n * pell_y a j + pell_x a n * pell_x a j).
  refine (_ @ (_ : pell_x a n * pell_x a (n + j)
    + pell_d a * pell_y a n * (pell_x a n * pell_y a j)
    + (pell_d a * pell_y a n * pell_y a n + 1) * pell_x a j = _)); [| nat_norm].
  rewrite <- (pell_eq a n ha). nat_norm.
Qed.

(** * 2. Periodicity modulo [x_n] *)

(** Mathlib's [xn_modEq_x4n_add]. *)
Theorem pell_x_period (a n j : nat) (ha : 0 < a)
  : nat_cong (pell_x a n) (pell_x a (4 * n + j)) (pell_x a j).
Proof.
  assert (E : 4 * n + j = n + n + (n + n + j)) by nat_norm. rewrite E; clear E.
  apply (nat_cong_add_cancel (w := pell_x a (n + n + j))).
  rewrite (nat_add_comm (pell_x a j)).
  exact (nat_cong_trans (snd (nat_cong_zero_iff _ _) (pell_x_anti a n _ ha))
    (nat_cong_sym (snd (nat_cong_zero_iff _ _) (pell_x_anti a n j ha)))).
Qed.

Theorem pell_x_period_mul (a n j q : nat) (ha : 0 < a)
  : nat_cong (pell_x a n) (pell_x a (j + 4 * n * q)) (pell_x a j).
Proof.
  induction q as [|q IH]; [rewrite nat_mul_zero_r, nat_add_zero_r; exact (nat_cong_refl _ _) |].
  assert (E : j + 4 * n * S q = 4 * n + (j + 4 * n * q)) by nat_norm. rewrite E; clear E.
  exact (nat_cong_trans (pell_x_period a n _ ha) IH).
Qed.

Lemma pell_x_reflect4_le (a n i j : nat) (ha : 0 < a) (hj : j <= n + n) (h : i + j = 4 * n)
  : nat_cong (pell_x a n) (pell_x a i) (pell_x a j).
Proof.
  destruct (equiv_leq_add j (n + n) hj) as [m em].
  assert (E : i = n + n + m).
  { apply (isinj_nat_add_r j). refine (h @ (_ : 4 * n = n + n + (m + j)) @ _);
      [rewrite em; nat_norm | nat_norm]. }
  rewrite E. apply (nat_cong_add_cancel (w := pell_x a m)).
  rewrite (nat_add_comm (pell_x a j)).
  exact (nat_cong_trans (snd (nat_cong_zero_iff _ _) (pell_x_anti a n m ha))
    (nat_cong_sym (snd (nat_cong_zero_iff _ _) (pell_x_reflect a n m j ha em)))).
Qed.

(** Mathlib's [xn_modEq_x4n_sub]: [x_{4n−j} ≡ x_j (mod x_n)]. *)
Theorem pell_x_reflect4 (a n i j : nat) (ha : 0 < a) (h : i + j = 4 * n)
  : nat_cong (pell_x a n) (pell_x a i) (pell_x a j).
Proof.
  destruct (leq_dichotomy j (n + n)) as [hj | hj];
    [exact (pell_x_reflect4_le a n i j ha hj h) |].
  apply nat_cong_sym, (pell_x_reflect4_le a n j i ha); [| rewrite nat_add_comm; exact h].
  destruct (equiv_leq_add _ _ hj) as [k ek].
  apply (equiv_leq_add i (n + n))^-1. exists (S k). apply (isinj_nat_add_r j).
  refine ((_ : _ = S k + (i + j)) @ _); [nat_norm |]. rewrite h, <- ek. nat_norm.
Qed.

(** * 3. Changing [a] modulo [c] *)

Lemma nat_cong_pell_d {c a b : nat} (ha : 0 < a) (hb : 0 < b)
  : nat_cong c a b -> nat_cong c (pell_d a) (pell_d b).
Proof.
  destruct a as [|a]; [destruct (not_lt_zero_r _ ha) |].
  destruct b as [|b]; [destruct (not_lt_zero_r _ hb) |].
  intro h. rewrite !pell_d_succ.
  assert (h' : nat_cong c a b).
  { apply (nat_cong_add_cancel (w := 1)). rewrite !(nat_add_comm _ 1). exact h. }
  exact (nat_cong_add h' (nat_cong_mul h' h)).
Qed.

(** Mathlib's [xy_modEq_of_modEq], for [a, b ≥ 1]. *)
Theorem pell_cong_of_cong (a b c n : nat) (ha : 0 < a) (hb : 0 < b) (h : nat_cong c a b)
  : prod (nat_cong c (pell_x a n) (pell_x b n)) (nat_cong c (pell_y a n) (pell_y b n)).
Proof.
  induction n as [|n [IHx IHy]]; [exact (nat_cong_refl _ _, nat_cong_refl _ _) |].
  rewrite !pell_x_succ, !pell_y_succ. split.
  - exact (nat_cong_add (nat_cong_mul IHx h) (nat_cong_mul (nat_cong_pell_d ha hb h) IHy)).
  - exact (nat_cong_add IHx (nat_cong_mul IHy h)).
Qed.

(** * 4. [x_n] modulo [2ay − y² − 1] *)

(** Mathlib's [x_sub_y_dvd_pow]: [x_n ≡ y_n·(a − y) + yⁿ] modulo
    [t = 2ay − y² − 1], with [a − y] as [c]. The two sides satisfy the
    same recurrence modulo [t], since [y² + 1 ≡ 2ay]. *)
Theorem pell_x_sub_y_cong (a y c t n : nat) (ha : 0 < a) (hac : y + c = a)
    (ht : 2 * a * y = t + (y * y + 1))
  : nat_cong t (pell_x a n) (pell_y a n * c + nat_pow y n).
Proof.
  enough (H : prod (nat_cong t (pell_x a n) (pell_y a n * c + nat_pow y n))
      (nat_cong t (pell_x a (S n)) (pell_y a (S n) * c + nat_pow y (S n)))) by exact (fst H).
  induction n as [|n [IH0 IH1]].
  - split.
    + change (nat_cong t 1 (0 * c + 1)). exact (nat_cong_refl _ _).
    + assert (E : pell_x a 1 = pell_y a 1 * c + nat_pow y 1).
      { change (1 * a + pell_d a * 0 = (1 + 0 * a) * c + y * 1). rewrite <- hac. nat_norm. }
      rewrite E. exact (nat_cong_refl _ _).
  - refine (IH1, _).
    apply (nat_cong_add_cancel (w := pell_x a n)).
    rewrite (pell_x_rec a n ha).
    refine (nat_cong_trans (nat_cong_mul (nat_cong_refl _ (2 * a)) IH1) _).
    assert (E : 2 * a * (pell_y a (S n) * c + nat_pow y (S n))
      = (pell_y a (S (S n)) * c + nat_pow y (S (S n)) + (pell_y a n * c + nat_pow y n))
        + t * nat_pow y n).
    { change (nat_pow y (S (S n))) with (y * (y * nat_pow y n)).
      change (nat_pow y (S n)) with (y * nat_pow y n).
      refine ((_ : _ = (2 * a * pell_y a (S n)) * c + (2 * a * y) * nat_pow y n) @ _);
        [nat_norm |].
      rewrite <- (pell_y_rec a n ha), ht. nat_norm. }
    rewrite E; clear E.
    refine (nat_cong_trans (nat_cong_add_mul _ _ _) _).
    exact (nat_cong_add (nat_cong_refl _ _) (nat_cong_sym IH0)).
Qed.
