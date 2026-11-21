(** [2] is a square modulo an odd prime [p] exactly when [p ≡ ±1]
    modulo [8]. [LegendreTwo] gives the criterion that [h − h/2] is even,
    [h = p/2]; writing [h = 4s + u] with [u < 4], [h − h/2] is
    [2s + 0], [2s + 1], [2s + 1] or [2s + 2], and [p = 2h + 1] is [1],
    [3], [5] or [7] modulo [8].

    Original. The statement is Mathlib's [ZMod.exists_sq_eq_two_iff]
    (NumberTheory.LegendreSymbol.QuadraticReciprocity, read at
    [56a00585]), with a square root of [2] in [zmod p] for
    [IsSquare (2 : ZMod p)]; Mathlib proves it through
    [FiniteField.isSquare_two_iff], which is not followed; nothing is
    copied.

    Contents:
    1. The parity of [h − h/2] modulo [8]
    2. The criterion

    Layer: NumberTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core Spaces.Int.
From Quince.Combinatorics Require Import NatDivision.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Numbers Require Import Nat Int.
From Quince.NumberTheory Require Import IntMod FloorSum GaussFold LegendreTwo.

Local Open Scope hierarchy_scope.

(** * 1. The parity of [h − h/2] modulo [8] *)

(** The case [h = 4s + u]: [h/2 = 2s + c] with remainder [r],
    [h − h/2 = 2s + d], [2s + d = 2q + m] and [2h + 1 = 8s + t]. *)
Local Ltac half_case s u c r d q m t :=
  rewrite (nat_div_unique (4 * s + u) 2 (2 * s + c) r _ ltac:(nat_cring));
  let e := fresh in
  assert (e : (4 * s + u = (2 * s + c) + (2 * s + d))%nat) by nat_cring; rewrite e;
  rewrite nat_add_sub_cancel_l;
  rewrite (nat_mod_unique (S (2 * ((2 * s + c) + (2 * s + d)))) 8 s t _ ltac:(nat_cring));
  refine (iff_compose (iff_inverse (nat_mod_iff_divides _ 2)) _);
  rewrite (nat_mod_unique (2 * s + d) 2 q m _ ltac:(nat_cring));
  let x := fresh in
  split; intro x;
  first [ exact (inl idpath) | exact (inr idpath) | reflexivity | discriminate x
        | destruct x as [x | x]; discriminate x ].

(** [h − h/2] is even exactly when [2h + 1] is [1] or [7] modulo [8]. *)
Lemma half_parity_mod_8 (h : nat)
  : (2 | h - h / 2)%nat <-> ((S (2 * h) mod 8 = 1)%nat + (S (2 * h) mod 8 = 7)%nat).
Proof.
  pose proof (nat_div_mod_spec h 4) as e. pose proof (nat_mod_lt_r h 4 _) as l.
  revert e l. generalize (h / 4)%nat (h mod 4)%nat. intros s u e l. rewrite e. clear e h.
  destruct u as [| [| [| [| u]]]].
  - half_case s 0%nat 0%nat 0%nat 0%nat s 0%nat 1%nat.
  - half_case s 1%nat 0%nat 1%nat 1%nat s 1%nat 3%nat.
  - half_case s 2%nat 1%nat 0%nat 1%nat s 1%nat 5%nat.
  - half_case s 3%nat 1%nat 1%nat 2%nat (s + 1)%nat 0%nat 7%nat.
  - elim (not_lt_zero_r _ (leq_pred' (leq_pred' (leq_pred' (leq_pred' l))))).
Qed.

(** * 2. The criterion *)

(** [2] is a square modulo an odd prime [p] exactly when [p] is [1] or
    [7] modulo [8]. *)
Theorem two_square_iff_mod_8 `{Funext} (p : Prime) (hp : nat_of_prime p <> 2%nat)
  : merely {y : zmod (int_of_nat (nat_of_prime p)) & y * y = zmod_class _ 2%int}
    <-> ((nat_of_prime p mod 8 = 1)%nat + (nat_of_prime p mod 8 = 7)%nat).
Proof.
  refine (iff_compose (two_square_iff p hp) _).
  pose proof (half_parity_mod_8 (nat_of_prime p / 2)) as k.
  rewrite <- (prime_succ_two_half p hp) in k. exact k.
Qed.

(** [7], [11] and [17] are [7], [3] and [1] modulo [8]; [2] is a square
    modulo [7] and [17], not modulo [11] ([LegendreTwo]). *)
Example primes_mod_8 : ((7 mod 8)%nat, (11 mod 8)%nat, (17 mod 8)%nat) = (7%nat, 3%nat, 1%nat)
  := idpath.
