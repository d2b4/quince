(** The Dedekind cuts form an ordered archimedean field in the HoTT
    Book's sense: [IsBookOrderedField] (Numbers/BookOrderedField, the
    list of Definition 11.2.7) at [Cut], with a rational strictly
    between any two cuts one below the other, under [PropExt] and [Funext]
    alone.

    Original. HoTT Book, first edition (current online build),
    Theorem 11.2.8, p. 381, rendered 2026-11-12, statement only: the
    Book omits the proof. Archimedean is the Book's definition after
    Definition 11.2.7 (p. 381), [IsCofArchimedean] of
    Numbers/ConstructiveReals, through the embedding [cof_of_Q] of the
    rationals that every such field has; Numbers/CutsConstructiveReals
    proves it ([iscofarchimedean_cut], Theorem 11.2.6). The field is
    Numbers/CutsConstructiveField's [isconstructiveorderedfield_cut].

    Contents:
    1. Theorem 11.2.8
    2. Examples

    Layer: Numbers.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import PropExt.
From Quince.Hierarchy Require Import Notations.
From Quince.Numbers Require Import ConstructiveReals Cuts CutsRing CutsApart CutsMinMax
  CutsConstructiveField CutsConstructiveReals BookOrderedField.
Local Open Scope hierarchy_scope.

(** * 1. Theorem 11.2.8 *)

(** The HoTT Book's Theorem 11.2.8. *)
Theorem cut_book_ordered_archimedean `{PropExt} `{Funext}
  : IsBookOrderedField Cut * IsCofArchimedean Cut.
Proof.
  exact (_, iscofarchimedean_cut).
Qed.

(** * 2. Examples *)

(** A positive sum of cuts has a positive summand, clause (vi). *)
Example cut_pos_plus `{PropExt} `{Funext} (x y : Cut) (p : 0 < x + y)
  : merely ((0 < x) + (0 < y))
  := bof_pos_plus x y p.
