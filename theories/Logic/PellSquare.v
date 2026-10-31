(** The Pell sequences at multiples of an index, modulo powers of
    [y_n]. Writing [X = x_n] and [Y = y_n], [x_{n(k+1)} ≡ X^{k+1}]
    modulo [Y²] and [y_{n(k+1)} ≡ (k + 1)·Xᵏ·Y] modulo [Y³]
    ([pell_mul_cong]): the binomial expansion of [(X + Y√d)^{k+1}] cut
    after its linear term. So [Y² ∣ y_{nY}] ([pell_ysq_dvd]), and for
    [a ≥ 1], [Y² ∣ y_t] forces [Y ∣ t] ([pell_dvd_of_ysq_dvd]), the
    step of Matiyasevic's proof that bounds [k] by [y_k].

    Original, following the statements of Mathlib's [xy_modEq_yn],
    [ysq_dvd_yy] and [dvd_of_ysq_dvd] in
    [Mathlib/NumberTheory/PellMatiyasevic.lean] (Apache-2.0, at commit
    56a005855ea1). Mathlib states the congruences at [k] with [Xᵏ⁻¹];
    here they are at [k + 1], to avoid the predecessor. The last step
    cancels [Xᵏ] modulo [Y] as a unit ([nat_cong_unit_divides]) where
    Mathlib uses coprimality.

    Contents:
    1. Congruences at multiples
    2. Squares of [y]

    Layer: Logic.
    Dependencies: Logic Pell, PellDivides; Combinatorics NatCongruence,
    NatDivides, NatDivModLaws, NatNormalize; HoTT Basics, Types,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Combinatorics Require Import NatDivides NatDivModLaws NatNormalize
  NatCongruence.
From Quince.Logic Require Import Pell PellDivides.

Local Open Scope nat_scope.

(** * 1. Congruences at multiples *)

Theorem pell_mul_cong (a n k : nat)
  : prod (nat_cong (pell_y a n * pell_y a n) (pell_x a (n * S k)) (nat_pow (pell_x a n) (S k)))
      (nat_cong (pell_y a n * pell_y a n * pell_y a n) (pell_y a (n * S k))
        (S k * nat_pow (pell_x a n) k * pell_y a n)).
Proof.
  set (X := pell_x a n). set (Y := pell_y a n).
  induction k as [|k [IHx IHy]].
  - rewrite nat_mul_one_r. split.
    + change (nat_pow X 1) with (X * 1). rewrite nat_mul_one_r. exact (nat_cong_refl _ _).
    + change (nat_pow X 0) with 1.
      assert (E : 1 * 1 * Y = Y) by nat_norm. rewrite E. exact (nat_cong_refl _ _).
  - change (nat_pow X (S (S k))) with (X * nat_pow X (S k)).
    change (nat_pow X (S k)) with (X * nat_pow X k) in *.
    rewrite nat_mul_succ_r, (fst (pell_add a (n * S k) n)), (snd (pell_add a (n * S k) n)).
    fold X Y. split.
    + destruct (pell_y_mul_dvd a n (S k)) as [c ec]. fold Y in ec. rewrite <- ec.
      assert (E : X * (X * nat_pow X k) = (X * nat_pow X k) * X + 0) by nat_norm.
      rewrite E; clear E.
      refine (nat_cong_add (nat_cong_mul_r X IHx) _).
      apply (snd (nat_cong_zero_iff _ _)). exists (pell_d a * c).
      unfold X, Y. nat_norm.
    + assert (E : S (S k) * (X * nat_pow X k) * Y
        = X * nat_pow X k * Y + S k * nat_pow X k * Y * X) by nat_norm.
      rewrite E; clear E.
      exact (nat_cong_add (nat_cong_scale Y IHx) (nat_cong_mul_r X IHy)).
Qed.

(** * 2. Squares of [y] *)

Local Definition nat_case (t : nat) : (t = 0) + {k : nat & t = S k}
  := match t with 0 => inl idpath | S k => inr (k; idpath) end.

Example nat_case_three : nat_case 3 = inr (2; idpath) := idpath.

Theorem pell_ysq_dvd (a n : nat) : (pell_y a n * pell_y a n | pell_y a (n * pell_y a n)).
Proof.
  destruct (nat_case (pell_y a n)) as [e | [k e]].
  - rewrite e, !nat_mul_zero_r. exact (nat_divides_zero_r _).
  - assert (H := snd (pell_mul_cong a n k)). rewrite <- e in H.
    refine (nat_cong_divides (nat_cong_sym
      (nat_cong_divisor (nat_divides_mul_l _ (nat_divides_refl _)) H)) _).
Qed.

Example pell_ysq_dvd_two_two : (pell_y 2 2 * pell_y 2 2 | pell_y 2 (2 * pell_y 2 2))
  := pell_ysq_dvd 2 2.

Theorem pell_dvd_of_ysq_dvd (a n t : nat) (ha : 0 < a)
  : (pell_y a n * pell_y a n | pell_y a t) -> (pell_y a n | t).
Proof.
  intro h.
  destruct (fst (pell_y_dvd_iff a n t ha) (nat_divides_trans (nat_divides_mul_l' _ _) h))
    as [c ec].
  destruct ec. destruct c as [|k]; [exact (nat_divides_zero_r _) |].
  destruct (nat_case (pell_y a n)) as [e | [j e]].
  - rewrite (pell_y_zero_iff a n ha e), nat_mul_zero_r. exact (nat_divides_zero_r _).
  - apply nat_divides_mul_l.
    set (X := pell_x a n) in *. set (Y := pell_y a n) in *.
    assert (hy : (Y | S k * nat_pow X k)).
    { rewrite (nat_mul_comm (S k) n) in h.
      destruct (nat_cong_divides (nat_cong_divisor (nat_divides_mul_l _ (nat_divides_refl _))
        (snd (pell_mul_cong a n k))) h) as [c ec].
      exists c. apply (isinj_nat_mul_r Y (transport (fun s => 0 < s) e^ (leq_succ (leq_zero_l j)))).
      fold X Y in ec. refine (_ @ ec). nat_norm. }
    rewrite nat_mul_comm in hy.
    refine (nat_cong_unit_divides _ hy).
    rewrite <- nat_pow_mul_l, <- (nat_pow_one_l k).
    exact (nat_cong_pow k (pell_x_sq_cong a n Y ha (nat_divides_refl _))).
Qed.
