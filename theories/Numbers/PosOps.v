(** The arithmetic of positive binary numbers: addition with carry,
    predecessors and doublings, subtraction through a mask, which says
    whether the difference is zero, positive or negative, then
    multiplication, iteration, powers and squares.

    Re-proved from Coq-HoTT Spaces.Pos.Core (lines 126–298; upstream
    adapts the Coq standard library's positive binary numbers) onto the
    Quince tower, with upstream's names and definitions, but for
    [pos_pow], whose arguments to [pos_iter] upstream swaps, so that its
    [pos_pow x y] is [x * y]. Halving, the number of digits, the maps
    to and from [nat] and the numerals are Numbers/PosNumerals; the laws
    are Numbers/PosLaws and Numbers/PosMult.

    Contents:
    1. Addition
    2. Predecessors, doublings and subtraction
    3. Multiplication, iteration, powers and squares

    Layer: Numbers.

    Provenance: Coq-HoTT; module HoTT.Spaces.Pos.Core (lines 126–298); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 137 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.Overture Spaces.Nat.Core.
From Quince.Numbers Require Import Pos.

Local Set Universe Minimization ToSet.
Local Open Scope positive_scope.

(** * 1. Addition *)

Fixpoint pos_add x y :=
  match x, y with
    | p~1, q~1 => (pos_add_carry p q)~0
    | p~1, q~0 => (pos_add p q)~1
    | p~1, 1 => (pos_succ p)~0
    | p~0, q~1 => (pos_add p q)~1
    | p~0, q~0 => (pos_add p q)~0
    | p~0, 1 => p~1
    | 1, q~1 => (pos_succ q)~0
    | 1, q~0 => q~1
    | 1, 1 => 1~0
  end

with pos_add_carry x y :=
  match x, y with
    | p~1, q~1 => (pos_add_carry p q)~1
    | p~1, q~0 => (pos_add_carry p q)~0
    | p~1, 1 => (pos_succ p)~1
    | p~0, q~1 => (pos_add_carry p q)~0
    | p~0, q~0 => (pos_add p q)~1
    | p~0, 1 => (pos_succ p)~0
    | 1, q~1 => (pos_succ q)~1
    | 1, q~0 => (pos_succ q)~0
    | 1, 1 => 1~1
  end.

Infix "+" := pos_add : positive_scope.

Example pos_add_three_five : 1~1 + 1~0~1 = 1~0~0~0 := idpath.
Example pos_add_carry_three_five : pos_add_carry (1~1) (1~0~1) = 1~0~0~1
  := idpath.

(** * 2. Predecessors, doublings and subtraction *)

(** The map [x ↦ 2x - 1]. *)
Fixpoint pos_pred_double x :=
  match x with
    | p~1 => p~0~1
    | p~0 => (pos_pred_double p)~1
    | 1 => 1
  end.

Example pos_pred_double_two : pos_pred_double (1~0) = 1~1 := idpath.

Definition pos_pred x :=
  match x with
    | p~1 => p~0
    | p~0 => pos_pred_double p
    | 1 => 1
  end.

Example pos_pred_four : pos_pred (1~0~0) = 1~1 := idpath.

(** The result of a subtraction: zero, a positive number, or negative. *)
Inductive Pos_mask : Set :=
  | IsNul : Pos_mask
  | IsPos : Pos -> Pos_mask
  | IsNeg : Pos_mask.

(** The map [x ↦ 2x + 1] on masks. *)
Definition pos_mask_succ_double (x : Pos_mask) : Pos_mask :=
  match x with
    | IsNul => IsPos 1
    | IsNeg => IsNeg
    | IsPos p => IsPos p~1
  end.

Example pos_mask_succ_double_nul : pos_mask_succ_double IsNul = IsPos 1
  := idpath.

(** The map [x ↦ 2x] on masks. *)
Definition pos_mask_double (x : Pos_mask) : Pos_mask :=
  match x with
    | IsNul => IsNul
    | IsNeg => IsNeg
    | IsPos p => IsPos p~0
  end.

Example pos_mask_double_one : pos_mask_double (IsPos 1) = IsPos (1~0)
  := idpath.

(** The map [x ↦ 2x - 2], into masks. *)
Definition pos_mask_double_pred x : Pos_mask :=
  match x with
    | p~1 => IsPos p~0~0
    | p~0 => IsPos (pos_pred_double p)~0
    | 1 => IsNul
  end.

Example pos_mask_double_pred_two : pos_mask_double_pred (1~0) = IsPos (1~0)
  := idpath.

Definition pos_mask_pred (p : Pos_mask) : Pos_mask :=
  match p with
    | IsPos 1 => IsNul
    | IsPos q => IsPos (pos_pred q)
    | IsNul => IsNeg
    | IsNeg => IsNeg
  end.

Example pos_mask_pred_one : pos_mask_pred (IsPos 1) = IsNul := idpath.

Fixpoint pos_mask_sub (x y : Pos) {struct y} : Pos_mask :=
  match x, y with
    | p~1, q~1 => pos_mask_double (pos_mask_sub p q)
    | p~1, q~0 => pos_mask_succ_double (pos_mask_sub p q)
    | p~1, 1 => IsPos p~0
    | p~0, q~1 => pos_mask_succ_double (pos_mask_sub_carry p q)
    | p~0, q~0 => pos_mask_double (pos_mask_sub p q)
    | p~0, 1 => IsPos (pos_pred_double p)
    | 1, 1 => IsNul
    | 1, _ => IsNeg
  end

with pos_mask_sub_carry (x y : Pos) {struct y} : Pos_mask :=
  match x, y with
    | p~1, q~1 => pos_mask_succ_double (pos_mask_sub_carry p q)
    | p~1, q~0 => pos_mask_double (pos_mask_sub p q)
    | p~1, 1 => IsPos (pos_pred_double p)
    | p~0, q~1 => pos_mask_double (pos_mask_sub_carry p q)
    | p~0, q~0 => pos_mask_succ_double (pos_mask_sub_carry p q)
    | p~0, 1 => pos_mask_double_pred p
    | 1, _ => IsNeg
  end.

Example pos_mask_sub_five_three : pos_mask_sub (1~0~1) (1~1) = IsPos (1~0)
  := idpath.
Example pos_mask_sub_carry_five_three
  : pos_mask_sub_carry (1~0~1) (1~1) = IsPos 1 := idpath.

(** Subtraction, returning [1] when [x ≤ y]. *)
Definition pos_sub x y :=
  match pos_mask_sub x y with
    | IsPos z => z
    | _ => 1
  end.

Infix "-" := pos_sub : positive_scope.

Example pos_sub_five_three : 1~0~1 - 1~1 = 1~0 := idpath.

(** * 3. Multiplication, iteration, powers and squares *)

Fixpoint pos_mul x y :=
  match x with
    | p~1 => y + (pos_mul p y)~0
    | p~0 => (pos_mul p y)~0
    | 1 => y
  end.

Infix "*" := pos_mul : positive_scope.

Example pos_mul_three_five : 1~1 * 1~0~1 = 1~1~1~1 := idpath.

Definition pos_iter {A : Type} (f : A -> A)
  : Pos -> A -> A.
Proof.
  apply (pos_peano_rec (A -> A) f).
  intros n g.
  exact (f o g).
Defined. (* data: the iterate *)

Example pos_iter_succ_three : pos_iter S (1~1) 0%nat = 3%nat := idpath.

(** Iteration of a binary operation, nested along the digits. *)
Definition pos_iter_op {A} (op : A -> A -> A)
  := fix p_iter (p : Pos) (a : A) : A
    := match p with
        | 1 => a
        | p~0 => p_iter p (op a a)
        | p~1 => op a (p_iter p (op a a))
       end.

Example pos_iter_op_add_three : pos_iter_op nat_add (1~1) 2%nat = 6%nat
  := idpath.

(** Upstream's [pos_pow x] is [pos_iter (pos_mul x) 1], which passes
    [1] as the number of iterations and so is [pos_mul x]; here [1] is
    the starting value, as in the Coq standard library's [Pos.pow]. *)
Definition pos_pow (x y : Pos) := pos_iter (pos_mul x) y 1.

Example pos_pow_two_three : pos_pow (1~0) (1~1) = 1~0~0~0 := idpath.

Fixpoint pos_square p :=
  match p with
    | p~1 => (pos_square p + p)~0~1
    | p~0 => (pos_square p)~0~0
    | 1 => 1
  end.

Example pos_square_three : pos_square (1~1) = 1~0~0~1 := idpath.
