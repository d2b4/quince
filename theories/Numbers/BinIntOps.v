(** The operations on binary integers: doublings, the difference of two
    positive numbers as an integer, negation, addition, successor,
    predecessor, subtraction, multiplication, powers, squares and the
    sign.

    Re-proved from Coq-HoTT Spaces.BinInt.Core (lines 106–228) onto the
    Quince tower, with upstream's names and proofs. Differences:
    upstream's [ibnint_negation_negation] is [binint_negation_negation],
    and the constructors are Numbers/BinInt's [Zneg], [Z0], [Zpos].

    Contents:
    1. Doublings and the difference of positive numbers
    2. Negation, addition and multiplication

    Layer: Numbers.

    Provenance: Coq-HoTT; module HoTT.Spaces.BinInt.Core (lines 106–228);
    commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 94 upstream lines;
    mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Numbers Require Import Pos PosOps PosNumerals BinInt.

Local Set Universe Minimization ToSet.

Local Close Scope trunc_scope.
Local Close Scope nat_scope.
Local Open Scope positive_scope.
Local Open Scope binint_scope.

(** * 1. Doublings and the difference of positive numbers *)

(** ** Doubling and variants *)

Definition binint_double x :=
  match x with
    | 0 => 0
    | Zpos p => Zpos p~0
    | Zneg p => Zneg p~0
  end.

Example binint_double_neg_three : binint_double (-3) = -6 := idpath.

Definition binint_succ_double x :=
  match x with
    | 0 => 1
    | Zpos p => Zpos p~1
    | Zneg p => Zneg (pos_pred_double p)
  end.

Example binint_succ_double_neg_three : binint_succ_double (-3) = -5
  := idpath.

Definition binint_pred_double x :=
  match x with
    | 0 => Zneg 1%pos
    | Zneg p => Zneg p~1
    | Zpos p => Zpos (pos_pred_double p)
  end.

Example binint_pred_double_three : binint_pred_double 3 = 5 := idpath.

(** ** Subtraction of positive into [BinInt] *)

Fixpoint binint_pos_sub (x y : Pos) {struct y} : BinInt :=
  match x, y with
    | p~1, q~1 => binint_double (binint_pos_sub p q)
    | p~1, q~0 => binint_succ_double (binint_pos_sub p q)
    | p~1, 1 => Zpos p~0
    | p~0, q~1 => binint_pred_double (binint_pos_sub p q)
    | p~0, q~0 => binint_double (binint_pos_sub p q)
    | p~0, 1 => Zpos (pos_pred_double p)
    | 1, q~1 => Zneg q~0
    | 1, q~0 => Zneg (pos_pred_double q)
    | 1, 1 => Z0
  end%pos.

Example binint_pos_sub_three_five : binint_pos_sub 3%pos 5%pos = -2 := idpath.

(** * 2. Negation, addition and multiplication *)

(** ** Negation *)

Definition binint_negation x :=
  match x with
    | Z0 => Z0
    | Zpos x => Zneg x
    | Zneg x => Zpos x
  end.

Example binint_negation_three : binint_negation 3 = -3 := idpath.

Notation "- x" := (binint_negation x) : binint_scope.

Lemma binint_negation_negation n : --n = n.
Proof.
  by destruct n.
Qed.

(** ** Addition *)

Definition binint_add x y :=
  match x, y with
    | 0, y => y
    | x, 0 => x
    | Zpos x', Zpos y' => Zpos (x' + y')
    | Zpos x', Zneg y' => binint_pos_sub x' y'
    | Zneg x', Zpos y' => binint_pos_sub y' x'
    | Zneg x', Zneg y' => Zneg (x' + y')
  end.

Example binint_add_three_neg_five : binint_add 3 (-5) = -2 := idpath.

Infix "+" := binint_add : binint_scope.

(** ** Successor *)

Definition binint_succ x := x + 1.

Example binint_succ_neg_one : binint_succ (-1) = 0 := idpath.

(** ** Predecessor *)

Definition binint_pred x := x + Zneg 1%pos.

Example binint_pred_zero : binint_pred 0 = -1 := idpath.

(** ** Subtraction *)

Definition binint_sub m n := m + -n.

Infix "-" := binint_sub : binint_scope.

(** ** Multiplication *)

Definition binint_mul x y :=
  match x, y with
    | 0, _ => 0
    | _, 0 => 0
    | Zpos x', Zpos y' => Zpos (x' * y')
    | Zpos x', Zneg y' => Zneg (x' * y')
    | Zneg x', Zpos y' => Zneg (x' * y')
    | Zneg x', Zneg y' => Zpos (x' * y')
  end.

Example binint_mul_neg_three_five : binint_mul (-3) 5 = -15 := idpath.

Example binint_sub_three_five : binint_sub 3 5 = -2 := idpath.

Infix "*" := binint_mul : binint_scope.

(** ** Power function *)

Definition binint_pow x y :=
  match y with
    | Zpos p => pos_iter (binint_mul x) p 1
    | 0 => 1
    | Zneg _ => 0
  end.

Example binint_pow_neg_two_three : binint_pow (-2) 3 = -8 := idpath.

(** ** Square *)

Definition binint_square x :=
  match x with
    | 0 => 0
    | Zpos p => Zpos (pos_square p)
    | Zneg p => Zpos (pos_square p)
  end.

Example binint_square_neg_three : binint_square (-3) = 9 := idpath.

(** ** Sign function *)

Definition binint_sgn z :=
  match z with
    | 0 => 0
    | Zpos p => 1
    | Zneg p => Zneg 1%pos
  end.

Example binint_sgn_neg_three : binint_sgn (-3) = -1 := idpath.
