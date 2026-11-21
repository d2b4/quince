(** Binary integers: [BinInt], a positive binary number labelled
    negative, zero, or a positive binary number labelled positive; the
    constructors injective and disjoint; decimal numerals, so that
    [-12] is [Zneg 12%pos]; and decidable paths, so that [BinInt] is a
    set.

    Re-proved from Coq-HoTT Spaces.BinInt.Core (lines 1–105, 229–250)
    onto the Quince tower, with upstream's names and proofs. Differences:
    upstream's constructors [neg], [zero] and [pos] are the Coq standard
    library's [Zneg], [Z0] and [Zpos], since [neg] and [zero] would
    hide the operation classes' fields in Hierarchy/Operations. The
    operations are Numbers/BinIntOps, their laws Numbers/BinIntLaws,
    Numbers/BinIntPosSub and Numbers/BinIntAssoc, the commutative ring
    Numbers/BinIntRing.

    Contents:
    1. The type and its constructors
    2. Decimal numerals
    3. Decidable paths

    Layer: Numbers.

    Provenance: Coq-HoTT; module HoTT.Spaces.BinInt.Core (lines 1–105,
    229–250); commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 98 upstream
    lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Numbers Require Import Pos PosNumerals.

Local Set Universe Minimization ToSet.

Local Close Scope trunc_scope.
Local Close Scope nat_scope.
Local Open Scope positive_scope.

(** * 1. The type and its constructors *)

(** We define an integer as being a positive number labelled negative, zero or a positive number labelled positive. *)
Inductive BinInt : Type0 :=
  | Zneg : Pos -> BinInt
  | Z0 : BinInt
  | Zpos : Pos -> BinInt.

Arguments Zpos p%_pos.

Declare Scope binint_scope.
Local Open Scope binint_scope.
Delimit Scope binint_scope with binint.

(** The integers are a pointed type *)
Global Instance ispointed_BinInt : IsPointed BinInt := Z0.

(** Properties of constructors *)

Definition neg_inj {z w : Pos} (p : Zneg z = Zneg w) : z = w
  := transport (fun s => z =
    (match s with Zneg a => a | Z0 => w | Zpos a => w end)) p (idpath z).

Definition pos_inj {z w : Pos} (p : Zpos z = Zpos w) : z = w
  := transport (fun s => z =
    (match s with Zneg a => w | Z0 => w | Zpos a => a end)) p (idpath z).

Definition neg_neq_zero {z : Pos} : ~ (Zneg z = Z0)
  := fun p => transport (fun s =>
    match s with Zneg a => z = a| Z0 => Empty | Zpos _ => Empty end) p (idpath z).

Definition pos_neq_zero {z : Pos} : ~ (Zpos z = Z0)
  := fun p => transport (fun s =>
    match s with Zpos a => z = a | Z0 => Empty | Zneg _ => Empty end) p (idpath z).

Definition neg_neq_pos {z w : Pos} : ~ (Zneg z = Zpos w)
  := fun p => transport (fun s =>
    match s with Zneg a => z = a | Z0 => Empty | Zpos _ => Empty end) p (idpath z).

Definition zero_neq_neg {z : Pos} := @neg_neq_zero z o symmetry _ _.

Definition zero_neq_pos {z : Pos} := @pos_neq_zero z o symmetry _ _.

Definition pos_neq_neg {z w : Pos} := @neg_neq_pos z w o symmetry _ _.

(** * 2. Decimal numerals *)

Definition binint_to_decimal_binint (n : BinInt) : Decimal.int :=
  match n with
    | Zneg m => Decimal.Neg (pos_to_uint m)
    | Z0  => Decimal.Pos Decimal.Nil
    | Zpos m => Decimal.Pos (pos_to_uint m)
  end.

Definition binint_to_number_binint (n : BinInt) : Numeral.int :=
  Numeral.IntDec (binint_to_decimal_binint n).

Fixpoint binint_of_decimal_uint (d : Decimal.uint) : BinInt :=
  match d with
    | Decimal.Nil => Z0
    | Decimal.D0 l => binint_of_decimal_uint l
    | Decimal.D1 l => Zpos (pos_of_uint_acc l 1)
    | Decimal.D2 l => Zpos (pos_of_uint_acc l 1~0)
    | Decimal.D3 l => Zpos (pos_of_uint_acc l 1~1)
    | Decimal.D4 l => Zpos (pos_of_uint_acc l 1~0~0)
    | Decimal.D5 l => Zpos (pos_of_uint_acc l 1~0~1)
    | Decimal.D6 l => Zpos (pos_of_uint_acc l 1~1~0)
    | Decimal.D7 l => Zpos (pos_of_uint_acc l 1~1~1)
    | Decimal.D8 l => Zpos (pos_of_uint_acc l 1~0~0~0)
    | Decimal.D9 l => Zpos (pos_of_uint_acc l 1~0~0~1)
  end.

Definition binint_of_decimal_binint (d : Decimal.int) : BinInt :=
  match d with
    | Decimal.Pos u => binint_of_decimal_uint u
    | Decimal.Neg u => let t := binint_of_decimal_uint u in
        match t with
          | Zpos v => Zneg v
          | _ => Z0
        end
  end.

Definition binint_of_number_binint (d:Numeral.int) :=
  match d with
  | Numeral.IntDec d => Some (binint_of_decimal_binint d)
  | Numeral.IntHex _ => None
  end.

Number Notation BinInt binint_of_number_binint binint_to_number_binint : binint_scope.

(* For some reason 0 can be parsed as an integer, but is printed as [zero]. This notation fixes that. *)
Notation "0" := Z0 : binint_scope.

Example binint_numeral_neg_five : -5 = Zneg (1~0~1)%pos := idpath.
Example binint_to_decimal_binint_neg_five
  : binint_to_decimal_binint (-5) = Decimal.Neg (Decimal.D5 Decimal.Nil)
  := idpath.
Example binint_to_number_binint_zero
  : binint_to_number_binint 0 = Numeral.IntDec (Decimal.Pos Decimal.Nil)
  := idpath.
Example binint_of_decimal_uint_twelve
  : binint_of_decimal_uint (Decimal.D1 (Decimal.D2 Decimal.Nil)) = 12
  := idpath.
Example binint_of_decimal_binint_neg_twelve
  : binint_of_decimal_binint (Decimal.Neg (Decimal.D1 (Decimal.D2 Decimal.Nil)))
    = -12 := idpath.
Example binint_of_number_binint_hex
  : binint_of_number_binint (Numeral.IntHex (Hexadecimal.Pos Hexadecimal.Nil))
    = None := idpath.

(** * 3. Decidable paths *)

Global Instance decpaths_binint : DecidablePaths BinInt.
Proof.
  intros [n | | n] [m | | m].
  + destruct (dec (n = m)) as [p | q].
    - apply inl, ap, p.
    - by apply inr; intro; apply q, neg_inj.
  + exact (inr neg_neq_zero).
  + exact (inr neg_neq_pos).
  + exact (inr zero_neq_neg).
  + exact (inl idpath).
  + exact (inr zero_neq_pos).
  + exact (inr pos_neq_neg).
  + exact (inr pos_neq_zero).
  + destruct (dec (n = m)) as [p | q].
    - apply inl, ap, p.
    - by apply inr; intro; apply q, pos_inj.
Defined. (* computes: the decision by constructors and digits *)

(** Since integers have decidable paths they are a hset *)
Global Instance hset_binint : IsHSet BinInt | 0 := _.

Example decpaths_binint_three : dec (-3 = Zneg 3%pos) = inl idpath
  := idpath.
