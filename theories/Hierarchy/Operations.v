(** Operation classes: one relation, operation or constant over an
    explicit carrier, and nothing more.

    Re-proved from Coq-HoTT Classes.interfaces.canonical_names (the
    math-classes interface of Spitters and van der Weegen) onto the
    Quince tower per docs/standards/hierarchy.md. Only the classes the
    map names are kept: the semigroup, monoid, cast,
    absolute value, comparison and law classes upstream are not ported.
    [Bot], [Neg] and [Inv] take Mathlib's names (upstream [Bottom],
    [Negate], [DecRecip]); [Inv] is the total reciprocal, and its value
    at zero is a law of the decidable field, not of the class. [Recip]
    (since 2026-10-21) is upstream's reciprocal of an element apart from
    zero, the inverse of a constructive field, curried over the
    apartness proof where upstream takes the subtype [ApartZero].

    Layer: Hierarchy.

    Provenance: Coq-HoTT; module HoTT.Classes.interfaces.canonical_names
    (operation classes); commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 513
    upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.

(** * Relations *)

Class Le (A : Type) := le : Relation A.
Class Lt (A : Type) := lt : Relation A.
Class Apart (A : Type) := apart : Relation A.

(** * Order operations and constants *)

Class Meet (A : Type) := meet : A -> A -> A.
Class Join (A : Type) := join : A -> A -> A.
Class Top (A : Type) := top : A.
Class Bot (A : Type) := bot : A.

(** The supremum of an indexed family; the complete lattices of
    CompleteLattice.v read it. *)
Class Sup (A : Type) := sup : forall {I : Type}, (I -> A) -> A.

(** * Algebraic operations and constants *)

Class Plus (A : Type) := plus : A -> A -> A.
Class Mult (A : Type) := mult : A -> A -> A.
Class Zero (A : Type) := zero : A.
Class One (A : Type) := one : A.
Class Neg (A : Type) := neg : A -> A.
Class Inv (A : Type) := inv : A -> A.
Class Recip (A : Type) `{Zero A, Apart A} := recip : forall x : A, apart x zero -> A.

(** Each class is a definition, not a record, so that an instance
    unfolds to the operation during inference and in [cbn]. *)
#[global] Typeclasses Transparent
  Le Lt Apart Meet Join Top Bot Sup Plus Mult Zero One Neg Inv Recip.

(** * Bool as a lattice *)

(** The two-element type with conjunction and disjunction is the
    running example of the lattice classes, so its four lattice
    operations are exported instances. *)

Global Instance meet_bool : Meet Bool := andb.
Global Instance join_bool : Join Bool := orb.
Global Instance top_bool : Top Bool := true.
Global Instance bot_bool : Bot Bool := false.

(** * Examples *)

(** Bool also carries the remaining classes, as the Boolean semiring
    with the implication order; these instances are local to the
    section. *)

Section Examples.

  #[local] Instance le_bool : Le Bool := fun a b => implb a b = true.
  #[local] Instance lt_bool : Lt Bool := fun a b => (a = false) * (b = true).
  #[local] Instance apart_bool : Apart Bool := fun a b => a <> b.
  #[local] Instance plus_bool : Plus Bool := orb.
  #[local] Instance mult_bool : Mult Bool := andb.
  #[local] Instance zero_bool : Zero Bool := false.
  #[local] Instance one_bool : One Bool := true.
  #[local] Instance neg_bool : Neg Bool := negb.
  #[local] Instance inv_bool : Inv Bool := idmap.

  Example le_example : le false true := idpath.
  Example lt_example : lt false true := (idpath, idpath).
  Example apart_example : apart true false := true_ne_false.
  Example meet_example : meet true false = false := idpath.
  Example join_example : join true false = true := idpath.
  Example top_example : top = true := idpath.
  Example bot_example : bot = false := idpath.
  Example plus_example : plus false true = true := idpath.
  Example mult_example : mult true false = false := idpath.
  Example zero_example : zero = false := idpath.
  Example one_example : one = true := idpath.
  Example neg_example : neg true = false := idpath.
  Example inv_example : inv true = true := idpath.

End Examples.
