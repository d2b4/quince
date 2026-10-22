(** A fixture file of the standards tests.
    Layer: Numbers. Dependencies: none.
    License: MIT (this repository's LICENSE). *)
Record Pair (A : Type) := mkPair { pair_l : A ; pair_r : A }.
#[global] Class IsTwo (B : Type) := {
  two_r : B ;
  two_l : B }.
Record Unlike (A : Type) := { unlike_l : A ; unlike_r : A -> A }.
(* Record Hidden (C : Type) := { hidden_l : C ; hidden_r : C }. *)
Class Single (A : Type) := single : A -> A.
Class Other (A : Type) := other : A -> A.
Record Pt := { pt_x : nat ; pt_y : nat }.
Record Qt := mkQt { qt_u : nat ; qt_v : nat }.
