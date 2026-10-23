(** The homotopical interval, as the suspension of the unit type: two
    points [zero] and [one] and a path [seg] between them. Its
    induction principle computes judgmentally on the points and up to a
    path on [seg]; its recursion principle follows, and the interval is
    contractible.

    Adapted from Coq-HoTT (commit fd312335), module HIT.Interval; the
    Coq-HoTT contributors. Upstream declares the interval as a private
    inductive type with an axiom [seg] and an axiom for the computation
    rule on [seg]. By the owner's decision of 2026-10-23 on the seeds of
    the closed core (docs/standards/kernel.md) it is not a seed, so here
    it is Hierarchy/Suspension's [Susp Unit], a pushout, and the
    computation rule on [seg] is [Susp_ind_beta_merid], a theorem.

    Contents:
    1. The interval and its induction principle
    2. Recursion
    3. Contractibility

    Layer: SyntheticHomotopy.
    Dependencies: Hierarchy Suspension; SyntheticHomotopy
    SuspensionFunctor; HoTT Basics, Types.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Suspension.
From Quince.SyntheticHomotopy Require Import SuspensionFunctor.

Local Open Scope path_scope.

(** * 1. The interval and its induction principle *)

Definition interval : Type := Susp Unit.

Definition zero : interval := North.

Definition one : interval := South.

Definition seg : zero = one := merid tt.

Definition interval_ind (P : interval -> Type)
  (a : P zero) (b : P one) (p : seg # a = b)
  : forall x : interval, P x
  := Susp_ind P a b (fun u => match u with tt => p end).

(** The points' rules hold judgmentally. *)
Example interval_ind_zero (P : interval -> Type)
  (a : P zero) (b : P one) (p : seg # a = b)
  : interval_ind P a b p zero = a
  := idpath.

Example interval_ind_one (P : interval -> Type)
  (a : P zero) (b : P one) (p : seg # a = b)
  : interval_ind P a b p one = b
  := idpath.

(** The rule on [seg], an axiom upstream, is a theorem here. *)
Definition interval_ind_beta_seg (P : interval -> Type)
  (a : P zero) (b : P one) (p : seg # a = b)
  : apD (interval_ind P a b p) seg = p
  := Susp_ind_beta_merid P a b _ tt.

(** * 2. Recursion *)

Definition interval_rec (P : Type) (a b : P) (p : a = b)
  : interval -> P
  := interval_ind (fun _ => P) a b (transport_const _ _ @ p).

Example interval_rec_one (P : Type) (a b : P) (p : a = b)
  : interval_rec P a b p one = b
  := idpath.

Definition interval_rec_beta_seg (P : Type) (a b : P) (p : a = b)
  : ap (interval_rec P a b p) seg = p.
Proof.
  refine (cancelL (transport_const seg a) _ _ _).
  refine ((apD_const (interval_ind (fun _ => P) a b _) seg)^ @ _).
  exact (interval_ind_beta_seg (fun _ => P) _ _ _).
Qed.

(** * 3. Contractibility *)

Instance contr_interval : Contr interval | 0.
Proof.
  apply (Build_Contr _ zero).
  refine (interval_ind _ 1 seg _).
  exact (transport_paths_r _ _ @ concat_1p _).
Defined. (* data: the centre and contraction, which the examples below compute *)

(** The centre is [zero], and the contraction at [zero] is [idpath]. *)
Example center_interval : center interval = zero
  := idpath.

Example contr_interval_zero : contr zero = idpath
  := idpath.
