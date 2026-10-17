(** Notations for the operation classes, in [hierarchy_scope].

    Re-proved from Coq-HoTT Classes.interfaces.canonical_names (the
    math-classes interface of Spitters and van der Weegen). The scope is
    never opened here: a file that wants the symbols writes
    [Local Open Scope hierarchy_scope], per docs/standards/naming.md.
    The symbol levels are the ones HoTT.Basics reserves, so a file may
    open this scope beside [nat_scope] or [path_scope]. Subtraction and
    division are notations for addition of a negation and
    multiplication by a reciprocal, not operations of their own.

    Layer: Hierarchy.
    Dependencies: Operations, HoTT Basics, Types.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations.

Declare Scope hierarchy_scope.
Delimit Scope hierarchy_scope with hierarchy.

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

Notation "0" := zero : hierarchy_scope.
Notation "1" := one : hierarchy_scope.
Notation "2" := (plus one one) : hierarchy_scope.
Notation "3" := (plus one (plus one one)) : hierarchy_scope.
Notation "4" := (plus one (plus one (plus one one))) : hierarchy_scope.

(** * Examples *)

(** The symbols parse to the class projections, checked on the Boolean
    semiring and lattice with instances local to the section. *)

Section Examples.

  Local Open Scope hierarchy_scope.

  #[local] Instance le_bool : Le Bool := fun a b => implb a b = true.
  #[local] Instance meet_bool : Meet Bool := andb.
  #[local] Instance join_bool : Join Bool := orb.
  #[local] Instance top_bool : Top Bool := true.
  #[local] Instance bot_bool : Bot Bool := false.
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

End Examples.
