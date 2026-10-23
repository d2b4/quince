(** The binary integers as a commutative ring: the operation classes
    over [binint_add], [binint_mul], [Z0], [1] and [binint_negation],
    and [IsCommutativeRing BinInt] from the laws of Numbers/BinIntLaws
    and Numbers/BinIntAssoc.

    Original: Coq-HoTT's Spaces.BinInt proves the laws but gives no ring
    structure.

    Contents:
    1. The operation classes
    2. The commutative ring

    Layer: Numbers.
    Dependencies: Pos, PosNumerals, BinInt, BinIntOps, BinIntLaws,
    BinIntAssoc; Hierarchy Operations, Notations, Monoid, Ring; HoTT
    Basics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Numbers Require Import Pos PosNumerals BinInt BinIntOps
  BinIntLaws BinIntAssoc.

(** * 1. The operation classes *)

Global Instance plus_binint : Plus BinInt := binint_add.
Global Instance mult_binint : Mult BinInt := binint_mul.
Global Instance zero_binint : Zero BinInt := Z0.
Global Instance one_binint : One BinInt := Zpos xH.
Global Instance neg_binint : Neg BinInt := binint_negation.

Local Open Scope hierarchy_scope.

Example plus_binint_three_neg_five
  : (Zpos 3%pos + Zneg 5%pos : BinInt) = Zneg 2%pos := idpath.
Example mult_binint_neg_three_five
  : (Zneg 3%pos * Zpos 5%pos : BinInt) = Zneg 15%pos := idpath.
Example zero_binint_add_one : (0 + 1 : BinInt) = Zpos 1%pos := idpath.
Example neg_binint_three : (- Zpos 3%pos : BinInt) = Zneg 3%pos := idpath.

(** * 2. The commutative ring *)

Global Instance iscommutativering_binint : IsCommutativeRing BinInt.
Proof.
  (* [repeat split] closes [0 + x = x], which holds by computation. *)
  repeat split.
  - exact _.
  - exact binint_add_assoc.
  - exact binint_add_0_r.
  - exact binint_add_negation_l.
  - exact binint_add_negation_r.
  - exact binint_add_comm.
  - exact _.
  - exact binint_mul_assoc.
  - exact binint_mul_1_l.
  - exact binint_mul_1_r.
  - exact binint_mul_add_distr_l.
  - exact binint_mul_add_distr_r.
  - exact binint_mul_comm.
Qed.
