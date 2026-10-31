(** The Pell sequences over ℕ. For [a ≥ 1] and [d = a² − 1]
    ([pell_d]), the pairs [(x_n, y_n)] ([pell_x], [pell_y]) start at
    [(1, 0)] and step by [(x, y) ↦ (x·a + d·y, x + y·a)], which is
    multiplication by [a + √d] in [ℤ[√d]]. Each pair solves the Pell
    equation [x² = d·y² + 1] ([pell_eq]); the sequences add as
    [x_{m+n} = x_m x_n + d y_m y_n] and [y_{m+n} = x_m y_n + y_m x_n]
    ([pell_add]), satisfy the second-order recurrences
    [x_{n+2} + x_n = 2a·x_{n+1}] ([pell_x_rec], [pell_y_rec]), and
    grow: [aⁿ ≤ x_n] ([pell_pow_le]), [y] strictly increasing with
    [n ≤ y_n], and for [a > 1] also [x] strictly increasing with
    [n < x_n]. [PellSolutions] shows that these are all the solutions.

    Original, following the statements of Mathlib's
    [Mathlib/NumberTheory/PellMatiyasevic.lean] (Apache-2.0, at
    commit 56a005855ea1): [xn], [yn], [pell_eq], [xn_add], [yn_add],
    [xn_succ_succ], [yn_succ_succ], [xn_ge_a_pow], [strictMono_x],
    [strictMono_y], [yn_ge_n], [n_lt_xn]. Mathlib proves them in
    [ℤ√d]; these proofs stay in ℕ, write [a] as [S b] so that
    [d = b + b(b + 1)] is a polynomial, and expand with [nat_norm].
    Larchey-Wendling and Forster, "Hilbert's tenth problem in Coq
    (extended version)", LMCS 18:1 (2022), section 5.1, p. 35:15, use
    the equivalent equation [x² − bxy + y² = 1] instead.

    Contents:
    1. The sequences
    2. The Pell equation
    3. Addition laws and recurrences
    4. Growth

    Layer: Logic.
    Dependencies: Combinatorics NatNormalize; HoTT Basics, Types,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Combinatorics Require Import NatNormalize.

Local Open Scope nat_scope.

(** * 1. The sequences *)

(** [d = a² − 1], so [a² = d + 1] for [a ≥ 1]. *)
Definition pell_d (a : nat) : nat := a * a - 1.

Fixpoint pell (a n : nat) : nat * nat :=
  match n with
  | 0 => (1, 0)
  | S n => let p := pell a n in
      (fst p * a + pell_d a * snd p, fst p + snd p * a)
  end.

Example pell_d_three : pell_d 3 = 8 := idpath.

Example pell_four : pell 2 4 = (97, 56) := idpath.

Definition pell_x (a n : nat) : nat := fst (pell a n).

Example pell_x_two_three : pell_x 2 3 = 26 := idpath.

Definition pell_y (a n : nat) : nat := snd (pell a n).

Example pell_y_two_three : pell_y 2 3 = 15 := idpath.

(** With [a = 1], [d = 0] and [y_n = n]. *)
Example pell_y_one_five : (pell_x 1 5, pell_y 1 5) = (1, 5) := idpath.

Lemma pell_x_succ (a n : nat)
  : pell_x a (S n) = pell_x a n * a + pell_d a * pell_y a n.
Proof. reflexivity. Qed.

Lemma pell_d_succ (b : nat) : pell_d (S b) = b + b * S b.
Proof.
  unfold pell_d.
  refine (ap (fun t => t - 1) (_ : S b * S b = S (b + b * S b)) @ _);
    [nat_norm | apply nat_sub_zero_r].
Qed.

Lemma pell_y_succ (a n : nat)
  : pell_y a (S n) = pell_x a n + pell_y a n * a.
Proof. reflexivity. Qed.

(** * 2. The Pell equation *)

(** One step keeps [x² − d·y²], written without subtraction. *)
Lemma pell_step_norm (b x y : nat)
  : let a := S b in let d := pell_d a in
    (x * a + d * y) * (x * a + d * y) + d * y * y
    = d * (x + y * a) * (x + y * a) + x * x.
Proof. cbn zeta. rewrite pell_d_succ. nat_norm. Qed.

(** Every pair solves [x² = d·y² + 1]. *)
Theorem pell_eq (a n : nat) (ha : 0 < a)
  : pell_x a n * pell_x a n = pell_d a * pell_y a n * pell_y a n + 1.
Proof.
  destruct a as [|b]; [destruct (not_lt_zero_r _ ha) |].
  induction n as [|n IH]; [change (1 * 1 = pell_d (S b) * 0 * 0 + 1); nat_norm |].
  rewrite pell_x_succ, pell_y_succ.
  apply (isinj_nat_add_r (pell_d (S b) * pell_y (S b) n * pell_y (S b) n)).
  refine (pell_step_norm b _ _ @ _).
  rewrite IH. nat_norm.
Qed.

(** * 3. Addition laws and recurrences *)

(** [(x + y√d)ⁿ] multiplies: [x_{m+n} + y_{m+n}√d = (x_m + y_m√d)(x_n + y_n√d)]. *)
Theorem pell_add (a m n : nat)
  : prod (pell_x a (m + n) = pell_x a m * pell_x a n + pell_d a * pell_y a m * pell_y a n)
      (pell_y a (m + n) = pell_x a m * pell_y a n + pell_y a m * pell_x a n).
Proof.
  induction n as [|n [IHx IHy]].
  - rewrite nat_add_zero_r. change (pell_x a 0) with 1; change (pell_y a 0) with 0.
    split; nat_norm.
  - rewrite nat_add_succ_r, !pell_x_succ, !pell_y_succ, IHx, IHy. split; nat_norm.
Qed.

Theorem pell_x_rec (a n : nat) (ha : 0 < a)
  : pell_x a (S (S n)) + pell_x a n = 2 * a * pell_x a (S n).
Proof.
  destruct a as [|b]; [destruct (not_lt_zero_r _ ha) |].
  rewrite !pell_x_succ, pell_y_succ, pell_d_succ. nat_norm.
Qed.

Theorem pell_y_rec (a n : nat) (ha : 0 < a)
  : pell_y a (S (S n)) + pell_y a n = 2 * a * pell_y a (S n).
Proof.
  destruct a as [|b]; [destruct (not_lt_zero_r _ ha) |].
  rewrite !pell_y_succ, pell_x_succ, pell_d_succ. nat_norm.
Qed.

(** * 4. Growth *)

Lemma nat_le_mul_pos (x a : nat) (ha : 0 < a) : x <= x * a.
Proof.
  refine (leq_trans (_ : x <= x * 1) (nat_mul_l_monotone x ha)).
Qed.

(** A map that grows at each successor is strictly increasing. *)
Lemma nat_lt_succ_strict (f : nat -> nat) (hf : forall n, f n < f (S n))
  (m n : nat) : m < n -> f m < f n.
Proof.
  intro l. induction l as [|n l IH].
  - exact (hf m).
  - exact (lt_trans IH (hf n)).
Qed.

Theorem pell_x_pos (a n : nat) (ha : 0 < a) : 0 < pell_x a n.
Proof.
  induction n as [|n IH]; [exact (leq_refl 1) |].
  rewrite pell_x_succ.
  exact (leq_trans IH (leq_trans (nat_le_mul_pos _ a ha) (leq_add_r _ _))).
Qed.

Theorem pell_pow_le (a n : nat) : nat_pow a n <= pell_x a n.
Proof.
  induction n as [|n IH]; [exact (leq_refl 1) |].
  rewrite pell_x_succ.
  refine (leq_trans _ (leq_add_r _ _)).
  rewrite nat_mul_comm. exact (nat_mul_l_monotone a IH).
Qed.

Theorem pell_y_lt_succ (a n : nat) (ha : 0 < a) : pell_y a n < pell_y a (S n).
Proof.
  rewrite pell_y_succ.
  refine (lt_leq_lt_trans (nat_le_mul_pos _ a ha) _).
  exact (nat_add_r_strictly_monotone _ (pell_x_pos a n ha)).
Qed.

Theorem pell_x_lt_succ (a n : nat) (ha : 1 < a) : pell_x a n < pell_x a (S n).
Proof.
  rewrite pell_x_succ.
  refine (lt_lt_leq_trans _ (leq_add_r _ _)).
  refine (lt_leq_lt_trans (_ : pell_x a n <= pell_x a n * 1) _).
  exact (nat_mul_l_strictly_monotone _ (pell_x_pos a n (leq_succ_l ha)) ha).
Qed.

Theorem pell_y_strict (a m n : nat) (ha : 0 < a) : m < n -> pell_y a m < pell_y a n.
Proof. exact (nat_lt_succ_strict (pell_y a) (fun k => pell_y_lt_succ a k ha) m n). Qed.

Theorem pell_x_strict (a m n : nat) (ha : 1 < a) : m < n -> pell_x a m < pell_x a n.
Proof. exact (nat_lt_succ_strict (pell_x a) (fun k => pell_x_lt_succ a k ha) m n). Qed.

Theorem pell_y_ge (a n : nat) (ha : 0 < a) : n <= pell_y a n.
Proof.
  induction n as [|n IH]; [exact (leq_zero_l _) |].
  exact (leq_trans (leq_succ IH) (pell_y_lt_succ a n ha)).
Qed.

Theorem pell_x_gt (a n : nat) (ha : 1 < a) : n < pell_x a n.
Proof.
  induction n as [|n IH]; [exact (pell_x_pos a 0 (leq_succ_l ha)) |].
  exact (lt_leq_lt_trans IH (pell_x_lt_succ a n ha)).
Qed.
