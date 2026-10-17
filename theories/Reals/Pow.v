(** Natural-number powers of a real: [pow] is Hierarchy/Power's [npow]
    at [R], under the names of Rocq Stdlib's [pow] in Rfunctions.v
    where one exists, each a projection of the Power lemma at the
    ordered field of reals. No notation: HoTT reserves the symbol ^
    for path inversion.

    Original. A facade over Hierarchy/Power since 2026-10-17; before
    that a recursion of its own.

    Layer: Reals.
    Dependencies: Axioms, Hierarchy Operations, Notations, Monoid, Ring,
    OrderedRing, Power, HoTT Basics, Types, Spaces.Nat.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring OrderedRing Power.
From Quince.Reals Require Import Axioms.
Local Open Scope hierarchy_scope.

Definition pow : R -> nat -> R := npow.

Example pow_two (x : R) : pow x 2 = x * (x * 1) := idpath.

Lemma pow_0 (x : R) : pow x 0 = 1.
Proof. reflexivity. Defined.

Lemma pow_S (x : R) (n : nat) : pow x (S n) = x * pow x n.
Proof. reflexivity. Defined.

Lemma pow_1 (x : R) : pow x 1 = x.
Proof. exact (npow_one_r x). Defined.

Lemma pow_1_l (n : nat) : pow 1 n = 1.
Proof. exact (npow_one_l n). Defined.

Lemma pow_plus (x : R) (n m : nat) : pow x (n + m)%nat = pow x n * pow x m.
Proof. exact (npow_add x n m). Defined.

Lemma pow_mult (x : R) (n m : nat) : pow x (n * m)%nat = pow (pow x m) n.
Proof. exact (npow_mul x n m). Defined.

Lemma pow_lt (x : R) (n : nat) : 0 < x -> 0 < pow x n.
Proof. exact (npow_pos x n). Defined.

Lemma pow_le (x : R) (n : nat) : 0 ≤ x -> 0 ≤ pow x n.
Proof. exact (npow_nonneg x n). Defined.
