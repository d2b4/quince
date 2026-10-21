(** The axioms of Reals/Axioms.v and Reals/Completeness.v as one
    [RealsModel] of Hierarchy/CompleteField.v: each field of the record
    is the axiom of the same name, and [Rle] is the record's
    [lt_or_eq] by its definition, so the record is inhabited by the
    axioms themselves, with nothing proved. Numbers/CutsModel.v gives
    the Dedekind cuts as another inhabitant.

    Original.

    Contents:
    1. The axiomatic reals as a model

    Layer: Reals.
    Dependencies: Axioms, Completeness; Hierarchy Operations,
    Notations, OrderedRing, CompleteField; HoTT Basics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Operations Notations OrderedRing CompleteField.
From Quince.Reals Require Import Axioms Completeness.
Local Open Scope hierarchy_scope.

(** * 1. The axiomatic reals as a model *)

Definition iscompletefield_R : IsCompleteField R
  := Build_IsCompleteField R _ _ _ _ _ _ _ _ R_archimedean_field completeness.

Definition R_model : RealsModel
  := Build_RealsModel R R0 R1 Rplus Rmult Ropp Rinv Rlt iscompletefield_R.

Example R_model_carrier : reals_carrier R_model = R := idpath.

Example R_model_one : (1 : R_model) = R1 := idpath.
