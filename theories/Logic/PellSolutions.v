(** Every solution of the Pell equation over ℕ is a Pell pair. For
    [a ≥ 1] and [d = a² − 1], [x² = d·y² + 1] holds exactly when
    [(x, y) = (x_n, y_n)] for some [n] ([pell_solution_iff]). The
    proof ([pell_solution]) descends on [y]: a solution with [y > 0]
    has [x ≤ a·y] and [d·y ≤ x·a] (compared through their squares,
    [nat_sq_le]), so [x' = x·a − d·y] and [y' = a·y − x] are in ℕ; they
    solve the equation, [y' < y], and one Pell step takes [(x', y')]
    back to [(x, y)].

    Original, following the statement of Mathlib's [eq_pell] in
    [Mathlib/NumberTheory/PellMatiyasevic.lean] (Apache-2.0, at commit
    56a005855ea1), which asks [a > 1] and proves it in [ℤ√d] through
    the order on [ℤ√d]. Here the descent is written in ℕ, each
    subtraction a [equiv_leq_add] witness, and it holds for [a = 1]
    as well, where the solutions are [(1, n)].

    Contents:
    1. Squares
    2. Descent

    Layer: Logic.
    Dependencies: Logic Pell; Combinatorics NatNormalize; HoTT Basics,
    Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Combinatorics Require Import NatNormalize.
From Quince.Logic Require Import Pell.

Local Open Scope nat_scope.

(** * 1. Squares *)

Lemma nat_sq_le (u v : nat) : u * u <= v * v -> u <= v.
Proof.
  intro h. destruct (leq_dichotomy u v) as [l | l]; [exact l |].
  destruct (lt_irrefl _ (lt_leq_lt_trans h (lt_leq_lt_trans
    (nat_mul_l_monotone v (leq_succ_l l))
    (nat_mul_r_strictly_monotone u (lt_leq_lt_trans (leq_zero_l v) l) l)))).
Qed.

Lemma nat_sq_lt (u v : nat) : u * u < v * v -> u < v.
Proof.
  intro h. destruct (leq_dichotomy v u) as [l | l]; [| exact l].
  destruct (lt_irrefl _ (lt_lt_leq_trans h (nat_mul_monotone l l))).
Qed.

Lemma nat_sq_one (x : nat) : x * x = 1 -> x = 1.
Proof.
  destruct x as [|[|x]]; intro h.
  - destruct (neq_nat_zero_succ _ h).
  - reflexivity.
  - assert (e : S (S x) * S (S x) = S (S (x * x + 4 * x + 2))) by nat_norm.
    destruct (neq_nat_zero_succ _ (ap nat_pred (e^ @ h))^).
Qed.

(** * 2. Descent *)

Theorem pell_solution (a x y : nat) (ha : 0 < a)
  (h : x * x = pell_d a * y * y + 1)
  : {n : nat & prod (x = pell_x a n) (y = pell_y a n)}.
Proof.
  destruct a as [|b]; [destruct (not_lt_zero_r _ ha) |]. clear ha.
  revert x h. induction y as [y IH] using nat_ind_strong. intros x h.
  destruct y as [|y0].
  - exists 0. split; [| reflexivity]. apply nat_sq_one.
    refine (h @ _). nat_norm.
  - set (a := S b) in *. set (d := pell_d a) in *. set (Y := S y0) in *.
    (* the previous solution [(x', y')] has [x a = x' + d Y] and [a Y = y' + x] *)
    assert (hy : x <= a * Y).
    { apply nat_sq_le. rewrite h.
      assert (E : (a * Y) * (a * Y) = d * Y * Y + Y * Y) by (unfold d, a; rewrite pell_d_succ; nat_norm); rewrite E; clear E.
      apply nat_add_l_monotone. unfold Y.
      assert (E : S y0 * S y0 = S (y0 * y0 + 2 * y0)) by nat_norm; rewrite E; clear E.
      exact (leq_succ (leq_zero_l _)). }
    destruct (equiv_leq_add _ _ hy) as [y' hy'].
    assert (hx : d * Y <= x * a).
    { apply nat_sq_le.
      assert (E : (x * a) * (x * a) = (x * x) * (a * a)) by nat_norm; rewrite E; clear E.
      rewrite h.
      assert (E : a * a = d + 1) by (unfold d, a; rewrite pell_d_succ; nat_norm); rewrite E; clear E.
      assert (E : (d * Y * Y + 1) * (d + 1) = (d * Y) * (d * Y) + (d * Y * Y + d + 1)) by nat_norm; rewrite E; clear E.
      apply leq_add_r. }
    destruct (equiv_leq_add _ _ hx) as [x' hx'].
    assert (ex : x = x' * a + d * y').
    { apply (isinj_nat_add_r (d * Y * a + d * x)).
      refine (_ @ (_ : (x' + d * Y) * a + d * (y' + x) = _)); [| nat_norm].
      rewrite hx', hy'. unfold d, a; rewrite pell_d_succ; nat_norm. }
    assert (ey : Y = x' + y' * a).
    { apply (isinj_nat_add_r (d * Y + x * a)).
      refine (_ @ (_ : (x' + d * Y) + (y' + x) * a = _)); [| nat_norm].
      rewrite hx', hy'. unfold d, a; rewrite pell_d_succ; nat_norm. }
    assert (lt : y' < Y).
    { assert (hb : b * Y < x).
      { apply nat_sq_lt. rewrite h, (nat_add_comm _ 1). apply leq_succ.
        assert (E : d * Y * Y = (b * Y) * (b * Y) + 2 * b * Y * Y) by (unfold d, a; rewrite pell_d_succ; nat_norm); rewrite E; clear E.
        apply leq_add_r. }
      apply (lt_reflects_add_r x).
      rewrite hy'.
      assert (E : a * Y = Y + b * Y) by (unfold a; nat_norm); rewrite E; clear E.
      exact (nat_add_l_strictly_monotone Y hb). }
    assert (h' : x' * x' = d * y' * y' + 1).
    { pose proof (pell_step_norm b x' y') as N. cbn zeta in N. fold a d in N.
      rewrite <- ex, <- ey in N.
      apply (isinj_nat_add_r (d * Y * Y)).
      refine (nat_add_comm _ _ @ N^ @ _). rewrite h. nat_norm. }
    destruct (IH y' lt x' h') as [n [e1 e2]].
    exists (S n). rewrite pell_x_succ, pell_y_succ, <- e1, <- e2. exact (ex, ey).
Qed.

Theorem pell_solution_iff (a x y : nat) (ha : 0 < a)
  : x * x = pell_d a * y * y + 1 <-> {n : nat & prod (x = pell_x a n) (y = pell_y a n)}.
Proof.
  split; [exact (pell_solution a x y ha) |].
  intros [n [e1 e2]]. rewrite e1, e2. exact (pell_eq a n ha).
Qed.

(** [17² = 8·6² + 1], so [(17, 6)] is a Pell pair for [a = 3]. *)
Example pell_solution_three
  : {n : nat & prod (17 = pell_x 3 n) (6 = pell_y 3 n)}
  := pell_solution 3 17 6 (leq_succ (leq_zero_l 2)) idpath.
