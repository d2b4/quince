(** [R] and the names of Reals/Axioms.v and Reals/Completeness.v as one
    [RealsModel] of Hierarchy/CompleteField.v: each field of the record
    is the declaration of the same name, and [Rle] is the record's
    [lt_or_eq] by its definition. [R] is the cuts of Reals/Dedekind, so
    this is Numbers/CutsModel.v's [cuts_model] at the instance of [Cut]
    that [R] fixes, with [R]'s own operations. Each declaration takes
    [ExcludedMiddle] and [Univalence].

    Original.

    Contents:
    1. The reals as a model

    Layer: Reals.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CompleteField.
From Quince.Reals Require Import Axioms Completeness.
Local Open Scope hierarchy_scope.

(** * 1. The reals as a model *)

Definition iscompletefield_R `{lem : ExcludedMiddle} `{ua : Univalence} : IsCompleteField R
  := Build_IsCompleteField R _ _ _ _ _ _ _ _ R_archimedean_field completeness.

Definition R_model `{lem : ExcludedMiddle} `{ua : Univalence} : RealsModel
  := Build_RealsModel R R0 R1 Rplus Rmult Ropp Rinv Rlt iscompletefield_R.

Example R_model_carrier `{lem : ExcludedMiddle} `{ua : Univalence} : reals_carrier R_model = R := idpath.

Example R_model_one `{lem : ExcludedMiddle} `{ua : Univalence} : (1 : R_model) = R1 := idpath.
