(** The Dedekind cuts as a [RealsModel] of Hierarchy/CompleteField.v,
    under [ExcludedMiddle], [PropExt] and [Funext]. The cuts are an Archimedean
    field over their own order [cut_le] (CutsField) with least upper
    bounds (CutsComplete), so a complete field; [iscompletefield_lt_or_eq]
    moves the structure to "[<] or [=]", the order the record asks for,
    as [Rle] is defined. The field and the bound meet on one instance of
    [Cut] because [Int] and [Q] fix no universe but [Set] (their files
    minimize to [Set]). Reals/Model.v gives the axioms as the other
    inhabitant.

    Original. The HoTT Book (first edition, section 11.2) does not state
    this: its Theorem 11.2.8 (p. 381, proof omitted) has the cuts an
    ordered archimedean field in the constructive sense of Definition
    11.2.7, and its remark (iii) on p. 377 says that under excluded
    middle the construction is the classical one. The least upper bound
    of CutsComplete is not among its statements; its completeness
    results are Theorem 11.2.12 (Cauchy) and Corollary 11.2.16 (cuts of
    reals). Cited for those statements only.

    Contents:
    1. The cuts' field over "[<] or [=]"; completeness restated
    2. The record [cuts_model]

    Layer: Numbers.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import PropExt.
From Quince.Hierarchy Require Import Operations Notations OrderedRing CompleteField.
From Quince.Numbers Require Import Cuts CutsRing CutsField CutsComplete.
Local Open Scope hierarchy_scope.

(** * 1. The field and completeness *)

Section Model.

  Context `{ExcludedMiddle} `{PropExt} `{Funext}.

  #[local] Existing Instance inv_cut.

  (** The cuts are an Archimedean field under "[<] or [=]", the order
      of the record, as [Rle] is defined. *)
  Definition isarchimedeanfield_cut_lt_or_eq
    : @IsArchimedeanField Cut _ _ _ _ _ _ lt_or_eq _
    := isarchimedeanfield_lt_or_eq.

  Example cut_lt_or_eq_refl : lt_or_eq (0 : Cut) 0 := inr idpath.

  (** Completeness in the terms of Hierarchy/CompleteField.v. *)
  Definition cut_complete_pred (E : Cut -> HProp)
    : merely {m : Cut & is_upper_bound_pred E m} -> merely {x : Cut & E x}
      -> {m : Cut & is_lub_pred E m}
    := cut_completeness E.

  (** * 2. The record *)

  (** The cuts are a complete field over their own order. *)
  Definition iscompletefield_cut : IsCompleteField Cut
    := {| complete_field_archimedean := _ ;
          complete_field_lub := cut_completeness |}.

  (** The cuts as a model of the axioms of R, over "[<] or [=]". *)
  Definition cuts_model : RealsModel
    := Build_RealsModel Cut _ _ _ _ _ _ _
         (@iscompletefield_lt_or_eq Cut _ _ _ _ _ _ _ _ iscompletefield_cut).

  Example cuts_model_carrier : reals_carrier cuts_model = Cut := idpath.

  Example cuts_model_zero : (0 : cuts_model) = (0 : Cut) := idpath.

End Model.
