(** The Dedekind cuts toward a [RealsModel] of Hierarchy/CompleteField.v,
    under [ExcludedMiddle] and [Univalence]. The cuts are an Archimedean
    field over their own order [cut_le] (CutsField), and
    [isarchimedeanfield_lt_or_eq] moves the structure to "[<] or [=]",
    the order the record asks for, as [Rle] is defined; completeness
    (CutsComplete) is restated in the record's terms. The record itself
    is not yet built for the cuts: the field and the least upper bound
    live on two instances of the universe-polymorphic [Cut] that do not
    unify: where the bound's instance has [Set], the field's has the
    universe that [Numbers/RationalsTactic]'s registration of [Q]
    fixes, which [linarith] reaches. Reals/Model.v gives the axioms as
    an inhabitant.

    Original. The statement is the HoTT Book's (section 11.2), cited for
    its statement only.

    Contents:
    1. The cuts' field over "[<] or [=]"; completeness restated

    Layer: Numbers.
    Dependencies: Cuts, CutsRing, CutsField, CutsComplete; Hierarchy
    Operations, Notations, OrderedRing, CompleteField; HoTT Basics,
    Types, Truncations, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations OrderedRing CompleteField.
From Quince.Numbers Require Import Cuts CutsRing CutsField CutsComplete.
Local Open Scope hierarchy_scope.

(** * 1. The field and completeness *)

Section Model.

  Context `{ExcludedMiddle} `{Univalence}.

  #[local] Existing Instance inv_cut.

  (** The cuts are an Archimedean field under "[<] or [=]", the order
      of the record, as [Rle] is defined. *)
  Definition isarchimedeanfield_cut_lt_or_eq
    : @IsArchimedeanField Cut _ _ _ _ _ _ lt_or_eq _
    := isarchimedeanfield_lt_or_eq.

  Example cut_lt_or_eq_refl : lt_or_eq (0 : Cut) 0 := inr idpath.

  (** Completeness in the terms of Hierarchy/CompleteField.v, at the
      instance of [Cut] that [cut_completeness] fixes. Open:
      [Build_RealsModel] for the cuts needs this and the field above on
      one instance of [Cut], and they do not meet (the header; backlog,
      2026-10-21). *)
  Definition cut_complete_pred (E : Cut -> HProp)
    : merely {m : Cut & is_upper_bound_pred E m} -> merely {x : Cut & E x}
      -> {m : Cut & is_lub_pred E m}
    := cut_completeness E.

End Model.
