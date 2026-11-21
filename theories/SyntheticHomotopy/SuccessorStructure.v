(** Successor structures. A successor structure is a type with an
    endomap, its successor ([SuccStr], [x .+1]): the naturals and the
    integers with their successors ([NatSucc], [BinIntSucc]), and, for
    a successor structure [N] and [n : nat], the product [N * Fin n]
    whose successor steps the second factor and, when it wraps around,
    the first ([Stratified]); [N3] and [Z3] index long exact sequences
    in threes. Adding [k] steps is [ss_add]. A family over a successor
    structure with a successor on its fibres is an [ssFam]; its
    sections commuting with the successors are [ssForall], their
    homotopies [ssHomotopy]. The wild category these form is
    SyntheticHomotopy/SuccessorWild.

    Re-proved from Coq-HoTT (commit fd312335), module
    Homotopy.SuccessorStructure, lines 1–110; the Coq-HoTT
    contributors. The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md).

    Contents:
    1. Successor structures
    2. Stratified successor structures and addition
    3. Families and sections over a successor structure

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.SuccessorStructure (lines
    1–110: SuccStr, NatSucc, BinIntSucc, StratifiedType, stratified_succ,
    Stratified, ss_add, ss_add_succ, ss_add_sum, ssFam, ssForall, ssfam_const,
    ssfam_sshomotopy, ssHomotopy); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 79 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Int.
From Quince.Hierarchy Require Import FinSets.

Local Set Universe Minimization ToSet.

(** * 1. Successor structures *)

Record SuccStr : Type := {
  ss_carrier :> Type ;
  ss_succ : ss_carrier -> ss_carrier ;
}.

Declare Scope succ_scope.
Delimit Scope succ_scope with succ.

Local Open Scope nat_scope.
Local Open Scope type_scope.
Local Open Scope succ_scope.

Arguments ss_succ {_} _.

Notation "x .+1" := (ss_succ x) : succ_scope.

(** The naturals and the integers with their successors. *)
Definition NatSucc : SuccStr := Build_SuccStr nat nat_succ.

Definition BinIntSucc : SuccStr := Build_SuccStr Int int_succ.

Notation "'+N'" := NatSucc : succ_scope.
Notation "'+Z'" := BinIntSucc : succ_scope.

(** * 2. Stratified successor structures and addition *)

(** The successor on [N * Fin n] steps the second factor, and the first
    when the second wraps around from its last element. *)
Definition StratifiedType (N : SuccStr) (n : nat) := N * Fin n.

Definition stratified_succ (N : SuccStr) (n : nat) (x : StratifiedType N n)
  : StratifiedType N n.
Proof.
  constructor.
  + destruct n.
    - exact (Empty_rec (snd x)).
    - destruct (dec (snd x = inr tt)).
      * exact (ss_succ (fst x)).
      * exact (fst x).
  + exact (fsucc_mod (snd x)).
Defined. (* computes: stratified_succ_last, stratified_succ_inner *)

Definition Stratified (N : SuccStr) (n : nat) : SuccStr
  := Build_SuccStr (StratifiedType N n) (stratified_succ N n).

(** Adding [k] steps of the successor. *)
Definition ss_add {N : SuccStr} (n : N) (k : nat) : N := nat_iter k ss_succ n.

Infix "+" := ss_add : succ_scope.

Definition ss_add_succ {N : SuccStr} (n : N) (k : nat)
  : n + k.+1 = n.+1 + k
  := nat_iter_succ_r k ss_succ n.

Definition ss_add_sum {N : SuccStr} (n : N) (k l : nat)
  : n + (k + l) = (n + l) + k
  := nat_iter_add k l ss_succ n.

(** The naturals and the integers stratified in threes. *)
Notation "'N3'" := (Stratified (+N) 3) : succ_scope.
Notation "'Z3'" := (Stratified (+Z) 3) : succ_scope.

(** * 3. Families and sections over a successor structure *)

Record ssFam (A : SuccStr) := {
  ss_fam :> A -> Type;
  dss_succ {x} : ss_fam x -> ss_fam (x.+1);
}.

Arguments ss_fam {_ _} _.
Arguments dss_succ {_ _ _}.

Record ssForall {A : SuccStr} (B : ssFam A) := {
  ss_fun :> forall x, B x;
  ss_fun_succ : forall x, ss_fun x.+1 = dss_succ (ss_fun x);
}.

Arguments ss_fun {_ _} _ _.
Arguments ss_fun_succ {_ _} _ _.

(** The constant family at a successor structure; its sections are the
    maps of successor structures. *)
Definition ssfam_const {A : SuccStr} (B : SuccStr) : ssFam A
  := Build_ssFam A (fun _ => B) (fun _ => ss_succ).

(** The family of pointwise paths between two sections. *)
Definition ssfam_sshomotopy {A : SuccStr} {P : ssFam A} (f g : ssForall P)
  : ssFam A.
Proof.
  snapply Build_ssFam.
  1: exact (fun x => f x = g x).
  cbn; intros x p.
  exact (ss_fun_succ f x @ ap dss_succ p @ (ss_fun_succ g x)^).
Defined. (* computes: ssfam_sshomotopy_succ *)

Definition ssHomotopy {A : SuccStr} {P : ssFam A} (f g : ssForall P)
  := ssForall (ssfam_sshomotopy f g).

(** * 4. Examples *)

Example ss_add_nat (n k : nat) : @ss_add (+N) n k = (k + n)%nat.
Proof.
  induction k as [|k IH]; [reflexivity |].
  exact (ap nat_succ IH).
Qed.

Example stratified_succ_inner (n : nat)
  : @ss_succ (Stratified (+N) 3) (n, fin_zero) = (n, fsucc fin_zero)
  := idpath.

Example stratified_succ_last (n : nat)
  : @ss_succ (Stratified (+N) 3) (n, fin_last) = (nat_succ n, fin_zero)
  := idpath.

Example ssfam_sshomotopy_succ {A : SuccStr} {P : ssFam A} (f g : ssForall P)
  (x : A) (p : f x = g x)
  : @dss_succ _ (ssfam_sshomotopy f g) x p
    = ss_fun_succ f x @ ap dss_succ p @ (ss_fun_succ g x)^
  := idpath.
