(** Notations for the operation classes, in [hierarchy_scope].

    Re-proved from Coq-HoTT Classes.interfaces.canonical_names (the
    math-classes interface of Spitters and van der Weegen). The scope is
    never opened here: a file that wants the symbols writes
    [Local Open Scope hierarchy_scope], per docs/standards/naming.md.
    The symbol levels are the ones HoTT.Basics reserves, so a file may
    open this scope beside [nat_scope] or [path_scope]. Subtraction and
    division are notations for addition of a negation and
    multiplication by a reciprocal, not operations of their own.

    Two additions are Quince's own. Every numeral, and every negative
    numeral, reads in this scope through a [Number Notation]: [0] is
    [zero], [1] is [one], [n+1] is [1 + n], and [-n] is [- n], so [2]
    to [4] are the terms they were when they were single notations.
    And the operations' arguments are read in this scope, so a numeral
    inside a [path_scope] notation such as [p @ q] still reads as a
    number: [s - 1] there is [plus s (neg one)], not a path.

    Layer: Hierarchy.

    Provenance: Coq-HoTT; module HoTT.Classes.interfaces.canonical_names
    (`mc_scope` notations); commit fd312335d7949eb2b29aa33ad8552d5f49018a32;
    513 upstream lines; adapted.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations.

Declare Scope hierarchy_scope.
Delimit Scope hierarchy_scope with hierarchy.

(** * Argument scopes

    Set before the notations, which record them: an operand of [+],
    [-], [*], [/], [⊓], [⊔] or a relation is read in this scope even
    where another scope is on top, as it is inside [p @ q]. *)

Arguments le {A}%_type_scope {Le} _%_hierarchy _%_hierarchy.
Arguments lt {A}%_type_scope {Lt} _%_hierarchy _%_hierarchy.
Arguments apart {A}%_type_scope {Apart} _%_hierarchy _%_hierarchy.
Arguments meet {A}%_type_scope {Meet} _%_hierarchy _%_hierarchy.
Arguments join {A}%_type_scope {Join} _%_hierarchy _%_hierarchy.
Arguments plus {A}%_type_scope {Plus} _%_hierarchy _%_hierarchy.
Arguments mult {A}%_type_scope {Mult} _%_hierarchy _%_hierarchy.
Arguments neg {A}%_type_scope {Neg} _%_hierarchy.
Arguments inv {A}%_type_scope {Inv} _%_hierarchy.
Arguments recip {A}%_type_scope {_ _ Recip} _%_hierarchy _.

(** * Relations *)

Infix "≤" := le : hierarchy_scope.
Infix "<=" := le (only parsing) : hierarchy_scope.
Infix "<" := lt : hierarchy_scope.
Infix "≶" := apart : hierarchy_scope.

Notation "(≤)" := le (only parsing) : hierarchy_scope.
Notation "(<)" := lt (only parsing) : hierarchy_scope.
Notation "(≶)" := apart (only parsing) : hierarchy_scope.

(** * Order operations and constants *)

Infix "⊓" := meet : hierarchy_scope.
Infix "⊔" := join : hierarchy_scope.
Notation "⊤" := top : hierarchy_scope.
Notation "⊥" := bot : hierarchy_scope.

Notation "(⊓)" := meet (only parsing) : hierarchy_scope.
Notation "(⊔)" := join (only parsing) : hierarchy_scope.

(** * Algebraic operations and constants *)

Infix "+" := plus : hierarchy_scope.
Infix "*" := mult : hierarchy_scope.
Notation "- x" := (neg x) : hierarchy_scope.
Notation "x - y" := (plus x (neg y)) : hierarchy_scope.
Notation "/ x" := (inv x) : hierarchy_scope.
Notation "x / y" := (mult x (inv y)) : hierarchy_scope.

Notation "(+)" := plus (only parsing) : hierarchy_scope.
Notation "(.*.)" := mult (only parsing) : hierarchy_scope.
Notation "(-)" := neg (only parsing) : hierarchy_scope.
Notation "(/)" := inv (only parsing) : hierarchy_scope.

(** * Numerals

    A numeral is read into [numeral_term], whose constructors stand for
    [zero], [one], [plus] and [neg], and the mapping turns them into
    those projections at whatever carrier the context gives. Printing
    reads back [0], [1], [1 + (1 + ... 1)] and the negation of a
    positive numeral, and leaves any other term alone. *)

Inductive numeral_term : Type0 :=
  | numeral_zero
  | numeral_one
  | numeral_plus (x y : numeral_term)
  | numeral_neg (x : numeral_term).

Fixpoint numeral_of_nat (n : nat) : numeral_term :=
  match n with
  | O => numeral_zero
  | S O => numeral_one
  | S m => numeral_plus numeral_one (numeral_of_nat m)
  end.

Definition numeral_of_int (i : Numeral.int) : numeral_term :=
  match i with
  | Numeral.IntDec (Decimal.Pos u) => numeral_of_nat (Nat.of_uint u)
  | Numeral.IntDec (Decimal.Neg u) => numeral_neg (numeral_of_nat (Nat.of_uint u))
  | Numeral.IntHex (Hexadecimal.Pos u) => numeral_of_nat (Nat.of_hex_uint u)
  | Numeral.IntHex (Hexadecimal.Neg u) =>
      numeral_neg (numeral_of_nat (Nat.of_hex_uint u))
  end.

Fixpoint numeral_to_nat (x : numeral_term) : option nat :=
  match x with
  | numeral_zero => Some O
  | numeral_one => Some (S O)
  | numeral_plus numeral_one y =>
      match y with
      | numeral_zero => None
      | _ => match numeral_to_nat y with Some n => Some (S n) | None => None end
      end
  | _ => None
  end.

Definition numeral_to_int (x : numeral_term) : option Numeral.int :=
  match x with
  | numeral_neg y =>
      match numeral_to_nat y with
      | Some (S n) => Some (Numeral.IntDec (Decimal.Neg (Nat.to_uint (S n))))
      | _ => None
      end
  | _ =>
      match numeral_to_nat x with
      | Some n => Some (Numeral.IntDec (Decimal.Pos (Nat.to_uint n)))
      | None => None
      end
  end.

(** The type the notation is declared at; the mapping, not this name,
    decides the carrier. *)
Definition numeral_carrier (A : Type) : Type := A.

#[warnings="-via-type-remapping,-via-type-mismatch"]
Number Notation numeral_carrier numeral_of_int numeral_to_int
  (via numeral_term mapping [[zero] => numeral_zero, [one] => numeral_one,
                             [plus] => numeral_plus, [neg] => numeral_neg])
  : hierarchy_scope.

(** * Examples *)

(** The symbols parse to the class projections, checked on the Boolean
    lattice of Operations.v and the Boolean semiring, whose instances
    are local to the section. *)

Section Examples.

  Local Open Scope hierarchy_scope.

  #[local] Instance le_bool : Le Bool := fun a b => implb a b = true.
  #[local] Instance plus_bool : Plus Bool := orb.
  #[local] Instance mult_bool : Mult Bool := andb.
  #[local] Instance zero_bool : Zero Bool := false.
  #[local] Instance one_bool : One Bool := true.
  #[local] Instance neg_bool : Neg Bool := negb.
  #[local] Instance inv_bool : Inv Bool := idmap.

  Example le_notation : ⊥ ≤ ⊤ := idpath.
  Example lattice_notation : (true ⊓ false) ⊔ true = true := idpath.
  Example ring_notation : 1 * (0 + 1) - 0 = (1 : Bool) := idpath.
  Example field_notation : 1 / 1 = (1 : Bool) := idpath.
  Example numeral_notation : (2 : Bool) = 1 := idpath.
  Example precedence_notation : 1 + 0 * 0 = (1 : Bool) := idpath.
  Example large_numeral : (7 : Bool) = 1 := idpath.
  Example negative_numeral : (- 1 : Bool) = false := idpath.
  Example numeral_terms : (3 : Bool) = plus one (plus one one) := idpath.
  Example numeral_in_concat (p : (2 : Bool) = 1)
    : p @ (idpath : (one : Bool) = 1 - 0) = p := concat_p1 p.

End Examples.
