(** A fixture file of the standards tests.
    Layer: Numbers.
    License: MIT (this repository's LICENSE). *)

From Quince.Hierarchy Require Import Twice.
From Quince.Hierarchy Require Import Twice (* a comment *) Twice.
From Quince.Hierarchy Require Import
  Twice.
From Quince.Hierarchy Require Import
  Twice
  Twice.
Import Twice.
Import Twice Twice.

Global Instance bad1 : nat := 0.
#[global] Instance bad2 : nat := 0.
Global Existing Instance bad1.
(* global: inference is the interface. *)
Global Instance fine1 : nat := 0.
#[global] Instance fine2 : nat := 0. (* inference is the interface *)
#[export] Instance fine3 : nat := 0.
Instance fine4 : nat := 0.
