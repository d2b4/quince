(** Natural-number powers of a real, by recursion on the exponent.

    Original. [pow x n] is x multiplied n times, as Rocq Stdlib's
    [pow] in Rfunctions.v; the names of the lemmas follow Stdlib's
    where one exists. No notation: HoTT reserves the symbol ^ for
    path inversion.

    Layer: Reals.
    Dependencies: Axioms, Ring, Inequalities, Hierarchy Operations and
    Notations, HoTT Basics, Types, Spaces.Nat.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring Inequalities.
From Stdlib Require Import Setoid Morphisms Ring Field.
Local Open Scope hierarchy_scope.

Fixpoint pow (x : R) (n : nat) : R :=
  match n with
  | O => 1
  | S n' => x * pow x n'
  end.

Example pow_two (x : R) : pow x 2 = x * (x * 1) := idpath.

Lemma pow_0 (x : R) : pow x 0 = 1.
Proof. reflexivity. Defined.

Lemma pow_S (x : R) (n : nat) : pow x (S n) = x * pow x n.
Proof. reflexivity. Defined.

Lemma pow_1 (x : R) : pow x 1 = x.
Proof. exact (Rmult_1_r x). Defined.

Lemma pow_1_l (n : nat) : pow 1 n = 1.
Proof.
  induction n as [| n IH].
  - reflexivity.
  - exact (Rmult_1_l _ @ IH).
Defined.

Lemma pow_plus (x : R) (n m : nat) : pow x (n + m)%nat = pow x n * pow x m.
Proof.
  induction n as [| n IH].
  - exact (Rmult_1_l _)^.
  - cbn. rewrite IH. ring_paths.
Defined.

Lemma pow_lt (x : R) (n : nat) : 0 < x -> 0 < pow x n.
Proof.
  intro Hx. induction n as [| n IH].
  - exact Rlt_0_1.
  - exact (Rmult_lt_0_compat x _ Hx IH).
Defined.

Lemma pow_le (x : R) (n : nat) : 0 ≤ x -> 0 ≤ pow x n.
Proof.
  intros [Hx | Hx].
  - left. exact (pow_lt x n Hx).
  - destruct n as [| n].
    + left. exact Rlt_0_1.
    + right. destruct Hx. cbn. ring_paths.
Defined.
