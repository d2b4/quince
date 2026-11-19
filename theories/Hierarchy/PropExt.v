(** Propositional extensionality, as a hypothesis class: two
    propositions in [Set] that imply each other are equal. A theorem
    that needs it takes [PropExt] as an instance argument; nothing here
    is an axiom, and there is no instance without hypotheses.

    Coq-HoTT proves the statement, as [path_iff_hprop]
    (Universes/TruncType), from [Univalence], and [propext_univalence]
    is that proof read as an instance, so a theorem taking [PropExt]
    applies wherever [Univalence] is assumed. The class asks for less
    than univalence: only propositions, not all types, are identified
    with what they are equivalent to.

    The class is monomorphic, at the propositions of [Set]: a
    polymorphic class bound in a section [Context] gets universes of
    the section's own, which an instance at [Set] does not meet.

    Original. The statement is Coq-HoTT's [path_iff_hprop], cited for
    the statement only.

    Contents:
    1. The class [PropExt]
    2. Its instance from [Univalence]

    Layer: Hierarchy.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Universes.TruncType Universes.HProp.

(** * 1. The class [PropExt] *)

Monomorphic Class PropExt := {
  path_iff_propext : forall A B : HProp@{Set}, (A -> B) -> (B -> A) -> A = B }.

Arguments path_iff_propext {_} {A B} _ _.

(** * 2. Its instance from [Univalence] *)

#[global] Instance propext_univalence `{Univalence} : PropExt
  := {| path_iff_propext := fun A B f g => path_iff_hprop f g |}.

(** Under [PropExt], [Unit] and [Unit * Unit] are the same proposition. *)
Example path_unit_unit_prod `{PropExt}
  : Build_HProp Unit = Build_HProp (Unit * Unit)
  := path_iff_propext (fun _ => (tt, tt)) (fun _ => tt).
