(** Paths between natural numbers. [code_nat m n] is the decidable
    proposition that [m] and [n] agree digit by digit of their unary
    form, [True] at [0, 0], [code_nat m' n'] at successors and [False]
    otherwise; [path_nat] sends it to a path, and is an equivalence
    ([equiv_path_nat]), the encode-decode characterisation of the
    paths of [nat].

    Re-proved from Coq-HoTT (commit fd312335), module Spaces.Nat.Paths;
    the Coq-HoTT contributors. The module is outside the closed core of
    Coq-HoTT (docs/standards/kernel.md); its decidable propositions are
    Hierarchy/DProp's, the re-proof of the kernel's Universes.DProp.

    Contents:
    1. The code and its paths

    Layer: Numbers.

    Provenance: Coq-HoTT; module HoTT.Spaces.Nat.Paths (code_nat, idcode_nat,
    path_nat, isequiv_path_nat, equiv_path_nat); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 39 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import DProp.

Local Set Universe Minimization ToSet.

Local Close Scope trunc_scope.
Local Open Scope nat_scope.

(** * 1. The code and its paths *)

Fixpoint code_nat (m n : nat) {struct m} : DHProp@{Set} :=
  match m, n with
  | 0, 0 => True
  | m'.+1, n'.+1 => code_nat m' n'
  | _, _ => False
  end.

Infix "=n" := code_nat : nat_scope.

Fixpoint idcode_nat {n} : (n =n n) :=
  match n as n return (n =n n) with
  | 0 => tt
  | S n' => @idcode_nat n'
  end.

Fixpoint path_nat {n m} : (n =n m) -> (n = m) :=
  match m as m, n as n return (n =n m) -> (n = m) with
  | 0, 0 => fun _ => idpath
  | m'.+1, n'.+1 => fun H : (n' =n m') => ap S (path_nat H)
  | _, _ => fun H => match H with end
  end.

Instance isequiv_path_nat {n m} : IsEquiv (@path_nat n m).
Proof.
  refine (isequiv_adjointify
            (@path_nat n m)
            (fun H => transport (fun m' => (n =n m')) H idcode_nat)
            _ _).
  { intros []; simpl.
    induction n; simpl; trivial.
    by destruct (IHn^)%path. }
  { intro. apply path_ishprop. }
Defined. (* data: the inverse, transporting [idcode_nat] *)

Definition equiv_path_nat {n m} : (n =n m) <~> (n = m)
  := Build_Equiv _ _ (@path_nat n m) _.

Example code_nat_succ (m n : nat) : (m.+1 =n n.+1) = (m =n n)
  := idpath.

Example path_nat_two : @path_nat 2 2 tt = idpath
  := idpath.
