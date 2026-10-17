(** Real powers, defined as Rpower x y = exp (y * ln x), with the
    exponent laws and agreement with the natural-number power on the
    positive reals.

    Original. The definition and the lemma names follow Rocq Stdlib's
    Rpower.v; nothing is copied.

    Layer: Analysis.
    Dependencies: Exp, Ln, Reals Axioms, Ring, Inequalities, Pow,
    Hierarchy Operations and Notations, HoTT Basics, Types.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring Inequalities Pow.
From Quince.Analysis Require Import Exp Ln.
From Stdlib Require Import Setoid Morphisms Ring Field.
Local Open Scope hierarchy_scope.

Definition Rpower (x y : R) : R := exp (y * ln x).

Example Rpower_unfold (x y : R) : Rpower x y = exp (y * ln x) := idpath.

Lemma Rpower_pos (x y : R) : 0 < Rpower x y.
Proof. exact (exp_pos _). Defined.

Lemma Rpower_plus (x y z : R) : Rpower z (x + y) = Rpower z x * Rpower z y.
Proof.
  unfold Rpower. refine (ap exp _ @ exp_plus _ _). ring_paths.
Defined.

Lemma Rpower_mult (x y z : R) : Rpower (Rpower x y) z = Rpower x (y * z).
Proof.
  unfold Rpower. refine (ap exp _). rewrite ln_exp. ring_paths.
Defined.

Lemma Rpower_O (x : R) : Rpower x 0 = 1.
Proof.
  unfold Rpower. refine (ap exp _ @ exp_0). ring_paths.
Defined.

Lemma Rpower_1 (x : R) : 0 < x -> Rpower x 1 = x.
Proof.
  intro Hx. unfold Rpower. refine (ap exp _ @ exp_ln x Hx). ring_paths.
Defined.

Lemma Rpower_pow (n : nat) (x : R) : 0 < x -> Rpower x (INR n) = pow x n.
Proof.
  intro Hx. unfold Rpower.
  refine (ap exp _ @ exp_ln _ (pow_lt x n Hx)).
  exact (ln_pow x n Hx)^.
Defined.
