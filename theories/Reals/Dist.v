(** The distance between two reals, [Rdist x y := Rabs (x - y)]:
    non-negative, symmetric, zero exactly on the diagonal, the triangle
    inequality, and its behaviour under addition and scaling.

    Original. The statements follow Rocq Stdlib's Rfunctions.v in
    name; nothing is copied, the proofs are one application each of
    Abs.v and AbsTriangle.v.

    Layer: Reals.
    Dependencies: Abs, AbsTriangle, Axioms, Ring, Order, Inequalities,
    Hierarchy Operations and Notations, HoTT Basics, Types.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs AbsTriangle.
From Stdlib Require Import Setoid Morphisms Ring Field.
Local Open Scope hierarchy_scope.

Definition Rdist (x y : R) : R := Rabs (x - y).

Lemma Rdist_pos (x y : R) : 0 ≤ Rdist x y.
Proof. exact (Rabs_pos (x - y)). Qed.

Lemma Rdist_sym (x y : R) : Rdist x y = Rdist y x.
Proof. exact (Rabs_minus_sym x y). Qed.

Lemma Rdist_eq (x : R) : Rdist x x = 0.
Proof. unfold Rdist. refine (ap Rabs _ @ Rabs_R0). ring_paths. Qed.

Lemma Rdist_refl (x y : R) : Rdist x y = 0 <-> x = y.
Proof.
  split.
  - intro e. refine (_ @ ap (fun w => w + y) (Rabs_eq_0 (x - y) e) @ _); ring_paths.
  - intro e. destruct e. exact (Rdist_eq x).
Qed.

Lemma Rdist_tri (x y z : R) : Rdist x y ≤ Rdist x z + Rdist z y.
Proof.
  unfold Rdist. refine (Rle_rewrite_l (ap Rabs _) (Rabs_triang (x - z) (z - y))). ring_paths.
Qed.

Lemma Rdist_plus (a b c d : R) : Rdist (a + c) (b + d) ≤ Rdist a b + Rdist c d.
Proof.
  unfold Rdist. refine (Rle_rewrite_l (ap Rabs _) (Rabs_triang (a - b) (c - d))). ring_paths.
Qed.

Lemma Rdist_mult_l (a b c : R) : Rdist (a * b) (a * c) = Rabs a * Rdist b c.
Proof. unfold Rdist. refine (ap Rabs _ @ Rabs_mult a (b - c)). ring_paths. Qed.

Example Rdist_example : Rdist 1 0 = 1.
Proof. unfold Rdist. refine (ap Rabs _ @ Rabs_R1). ring_paths. Qed.
