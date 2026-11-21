(** Representations of positive binary numbers: halving, the number of
    digits, the maps to and from [nat], and decimal numerals, so that
    [12%pos] is [1~1~0~0].

    Re-proved from Coq-HoTT Spaces.Pos.Core (lines 299–427) onto the
    Quince tower, with upstream's names and definitions.

    Contents:
    1. Halving and the number of digits
    2. The maps to and from [nat]
    3. Decimal numerals

    Layer: Numbers.

    Provenance: Coq-HoTT; module HoTT.Spaces.Pos.Core (lines 299–427); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 103 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.Overture Spaces.Nat.Core.
From Quince.Numbers Require Import Pos PosOps.

Local Set Universe Minimization ToSet.
Local Open Scope positive_scope.

(** * 1. Halving and the number of digits *)

(** Division by two rounded down, but for [1]. *)
Definition pos_div2 p :=
  match p with
    | 1 => 1
    | p~0 => p
    | p~1 => p
  end.

Example pos_div2_five : pos_div2 (1~0~1) = 1~0 := idpath.

(** Division by two rounded up. *)
Definition pos_div2_up p :=
 match p with
   | 1 => 1
   | p~0 => p
   | p~1 => pos_succ p
 end.

Example pos_div2_up_five : pos_div2_up (1~0~1) = 1~1 := idpath.

Fixpoint nat_pos_size p : nat :=
  match p with
    | 1 => S O
    | p~1 => S (nat_pos_size p)
    | p~0 => S (nat_pos_size p)
  end.

Example nat_pos_size_five : nat_pos_size (1~0~1) = 3%nat := idpath.

Fixpoint pos_size p :=
  match p with
    | 1 => 1
    | p~1 => pos_succ (pos_size p)
    | p~0 => pos_succ (pos_size p)
  end.

Example pos_size_five : pos_size (1~0~1) = 1~1 := idpath.

(** * 2. The maps to and from [nat] *)

(** Sends [n] to [n], missing [0]. *)
Definition nat_of_pos (p : Pos) : nat
  := pos_iter S p 0%nat.

Example nat_of_pos_five : nat_of_pos (1~0~1) = 5%nat := idpath.

(** Preserves positive numbers and sends [0] to [1]. *)
Fixpoint pos_of_nat (n : nat) : Pos :=
 match n with
   | O => 1
   | S O => 1
   | S x => pos_succ (pos_of_nat x)
 end.

Example pos_of_nat_five : pos_of_nat 5%nat = 1~0~1 := idpath.

(** Sends [n] to [n + 1]. *)
Fixpoint pos_of_succ_nat (n : nat) : Pos :=
  match n with
    | O => 1
    | S x => pos_succ (pos_of_succ_nat x)
  end.

Example pos_of_succ_nat_four : pos_of_succ_nat 4%nat = 1~0~1 := idpath.

Definition pos_to_nat : Pos -> nat.
Proof.
  intro p. induction p.
  + exact (S O).
  + exact (nat_add IHp IHp).
  + exact (S (nat_add IHp IHp)).
Defined. (* data: the map to [nat] *)

Example pos_to_nat_five : pos_to_nat (1~0~1) = 5%nat := idpath.

(** * 3. Decimal numerals *)

Local Notation ten := 1~0~1~0.

Fixpoint pos_of_uint_acc (d : Decimal.uint) (acc : Pos) :=
  match d with
  | Decimal.Nil => acc
  | Decimal.D0 l => pos_of_uint_acc l (pos_mul ten acc)
  | Decimal.D1 l => pos_of_uint_acc l (pos_add 1 (pos_mul ten acc))
  | Decimal.D2 l => pos_of_uint_acc l (pos_add 1~0 (pos_mul ten acc))
  | Decimal.D3 l => pos_of_uint_acc l (pos_add 1~1 (pos_mul ten acc))
  | Decimal.D4 l => pos_of_uint_acc l (pos_add 1~0~0 (pos_mul ten acc))
  | Decimal.D5 l => pos_of_uint_acc l (pos_add 1~0~1 (pos_mul ten acc))
  | Decimal.D6 l => pos_of_uint_acc l (pos_add 1~1~0 (pos_mul ten acc))
  | Decimal.D7 l => pos_of_uint_acc l (pos_add 1~1~1 (pos_mul ten acc))
  | Decimal.D8 l => pos_of_uint_acc l (pos_add 1~0~0~0 (pos_mul ten acc))
  | Decimal.D9 l => pos_of_uint_acc l (pos_add 1~0~0~1 (pos_mul ten acc))
  end.

Example pos_of_uint_acc_one_two
  : pos_of_uint_acc (Decimal.D2 Decimal.Nil) 1 = 1~1~0~0 := idpath.

Fixpoint pos_of_uint (d : Decimal.uint) : option Pos :=
  match d with
    | Decimal.Nil => None
    | Decimal.D0 l => pos_of_uint l
    | Decimal.D1 l => Some (pos_of_uint_acc l 1)
    | Decimal.D2 l => Some (pos_of_uint_acc l 1~0)
    | Decimal.D3 l => Some (pos_of_uint_acc l 1~1)
    | Decimal.D4 l => Some (pos_of_uint_acc l 1~0~0)
    | Decimal.D5 l => Some (pos_of_uint_acc l 1~0~1)
    | Decimal.D6 l => Some (pos_of_uint_acc l 1~1~0)
    | Decimal.D7 l => Some (pos_of_uint_acc l 1~1~1)
    | Decimal.D8 l => Some (pos_of_uint_acc l 1~0~0~0)
    | Decimal.D9 l => Some (pos_of_uint_acc l 1~0~0~1)
  end.

Example pos_of_uint_zero : pos_of_uint (Decimal.D0 Decimal.Nil) = None
  := idpath.

Definition pos_of_decimal_int (d : Decimal.int) : option Pos :=
  match d with
  | Decimal.Pos d => pos_of_uint d
  | Decimal.Neg _ => None
  end.

Example pos_of_decimal_int_neg
  : pos_of_decimal_int (Decimal.Neg (Decimal.D1 Decimal.Nil)) = None
  := idpath.

Definition pos_of_number_uint (d : Numeral.int) : option Pos :=
  match d with
  | Numeral.IntDec d => pos_of_decimal_int d
  | Numeral.IntHex _ => None
  end.

Example pos_of_number_uint_five
  : pos_of_number_uint
      (Numeral.IntDec (Decimal.Pos (Decimal.D5 Decimal.Nil)))
    = Some (1~0~1) := idpath.

Fixpoint pos_to_little_uint p :=
  match p with
  | 1 => Decimal.D1 Decimal.Nil
  | p~1 => Decimal.Little.succ_double (pos_to_little_uint p)
  | p~0 => Decimal.Little.double (pos_to_little_uint p)
  end.

Example pos_to_little_uint_twelve
  : pos_to_little_uint (1~1~0~0) = Decimal.D2 (Decimal.D1 Decimal.Nil)
  := idpath.

Definition pos_to_uint p := Decimal.rev (pos_to_little_uint p).

Example pos_to_uint_twelve
  : pos_to_uint (1~1~0~0) = Decimal.D1 (Decimal.D2 Decimal.Nil) := idpath.

Definition pos_to_decimal_int n := Decimal.Pos (pos_to_uint n).

Example pos_to_decimal_int_five
  : pos_to_decimal_int (1~0~1) = Decimal.Pos (Decimal.D5 Decimal.Nil)
  := idpath.

Definition pos_to_number_uint p := Numeral.UIntDec (pos_to_uint p).

Example pos_to_number_uint_five
  : pos_to_number_uint (1~0~1) = Numeral.UIntDec (Decimal.D5 Decimal.Nil)
  := idpath.

Number Notation Pos pos_of_number_uint pos_to_number_uint : positive_scope.

Example pos_numeral_twelve : 12 = 1~1~0~0 := idpath.
