(** Divisibility of natural numbers: the class [NatDivides] with its
    notation [(n | m)], reflexive, transitive and antisymmetric, closed
    under products, sums and differences, and bounded by a positive
    multiple.

    Re-proved from Coq-HoTT (commit fd312335), module
    Spaces.Nat.Division, lines 10–165; the Coq-HoTT contributors. The
    module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md); its proofs are upstream's, over the
    kernel's Spaces.Nat.Core. Combinatorics/NatDivision re-exports the
    whole module.

    Contents:
    1. Divisibility
    2. Examples

    Layer: Combinatorics.

    Provenance: Coq-HoTT; module HoTT.Spaces.Nat.Division (lines 10–165:
    NatDivides to divides_divisor); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 132 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Spaces.Nat.Core.

Local Set Universe Minimization ToSet.

Local Open Scope nat_scope.

(** * 1. Divisibility *)

(** We define divisibility as a relation between natural numbers. *)
Class NatDivides (n m : nat) : Type0 := nat_divides : {k : nat & k * n = m}.

Notation "( n | m )" := (NatDivides n m) : nat_scope.

(** Any number divides [0]. *)
Instance nat_divides_zero_r n : (n | 0)
  := (0; idpath).

(** [1] divides any number. *)
Instance nat_divides_one_l n : (1 | n)
  := (n; nat_mul_one_r _).

(** Any number divides itself. Divisibility is a reflexive relation. *)
Instance nat_divides_refl n : (n | n)
  := (1; nat_mul_one_l _).

Instance reflexive_nat_divides : Reflexive NatDivides := nat_divides_refl.

(** Divisibility is transitive. *)
Definition nat_divides_trans {n m l} : (n | m) -> (m | l) -> (n | l).
Proof.
  intros [x p] [y q].
  exists (y * x).
  lhs_V napply nat_mul_assoc.
  lhs napply (ap _ p).
  exact q.
Defined. (* data: a divisibility carries its quotient *)
Hint Immediate nat_divides_trans : typeclass_instances.

Instance transitive_nat_divides : Transitive NatDivides := @nat_divides_trans.

(** A left factor divides a product. *)
Instance nat_divides_mul_l' n m : (n | n * m)
  := (m; nat_mul_comm _ _).

(** A right factor divides a product. *)
Instance nat_divides_mul_r' n m : (m | n * m)
  := (n; idpath).

(** Divisibility of the product is implied by divisibility of the left
    factor. *)
Instance nat_divides_mul_l {n m} l : (n | m) -> (n | m * l)
  := fun H => nat_divides_trans _ _.

(** Divisibility of the product is implied by divisibility of the right
    factor. *)
Instance nat_divides_mul_r {n m} l : (n | m) -> (n | l * m)
  := fun H => nat_divides_trans _ _.

(** Multiplication is monotone with respect to divisibility. *)
Instance nat_divides_mul_monotone n m l p
  : (n | m) -> (l | p) -> (n * l | m * p).
Proof.
  intros [x r] [y q].
  exists (x * y).
  destruct r, q.
  lhs napply nat_mul_assoc.
  rhs napply nat_mul_assoc.
  napply (ap (fun x => nat_mul x _)).
  lhs_V napply nat_mul_assoc.
  rhs_V napply nat_mul_assoc.
  napply ap.
  apply nat_mul_comm.
Defined. (* data: a divisibility carries its quotient *)

(** Divisibility of the sum is implied by divisibility of the summands. *)
Instance nat_divides_add n m l : (n | m) -> (n | l) -> (n | m + l).
Proof.
  intros [x p] [y q].
  exists (x + y).
  destruct p, q.
  napply nat_dist_r.
Defined. (* data: a divisibility carries its quotient *)

(** If [n] divides a sum and the left summand, then [n] divides the
    right summand. *)
Definition nat_divides_add_r n m l : (n | m) -> (n | m + l) -> (n | l).
Proof.
  intros [x p] [y q].
  exists (y - x).
  lhs napply nat_dist_sub_r.
  apply nat_moveR_nV.
  lhs exact q.
  lhs napply nat_add_comm.
  exact (ap _ p^).
Defined. (* data: a divisibility carries its quotient *)

(** If [n] divides a sum and the right summand, then [n] divides the
    left summand. *)
Definition nat_divides_add_l n m l : (n | l) -> (n | m + l) -> (n | m).
Proof.
  rewrite nat_add_comm; apply nat_divides_add_r.
Defined. (* data: a divisibility carries its quotient *)

(** Divisibility of the difference is implied by divisibility of the
    minuend and subtrahend. *)
Instance nat_divides_sub n m l : (n | m) -> (n | l) -> (n | m - l).
Proof.
  intros [x p] [y q].
  exists (x - y).
  destruct p, q.
  napply nat_dist_sub_r.
Defined. (* data: a divisibility carries its quotient *)

(** The divisor is greater than zero when the number being divided is
    greater than zero. *)
Definition gt_zero_divides n m (d : (n | m)) (gt0 : 0 < m)
  : 0 < n.
Proof.
  destruct d as [d H].
  destruct H.
  destruct (nat_zero_or_gt_zero n) as [z | s].
  2: exact s.
  (* The remaining case is impossible. *)
  destruct z; cbn in gt0.
  rewrite nat_mul_zero_r in gt0.
  exact gt0.
Qed.

(** Divisibility implies that the divisor is less than or equal to the
    dividend. *)
Definition leq_divides n m : 0 < m -> (n | m) -> n <= m.
Proof.
  intros H1 [x p].
  destruct p, x.
  1: contradiction (not_lt_zero_r _ H1).
  rapply (leq_mul_l _ _ 0).
Defined. (* computes: NumberTheory/IntBezout's Example reduces nat_bezout through it *)

(** The divisor is strictly less than the dividend when the other factor
    is greater than one. *)
Definition lt_divides n m (d : (n | m)) (gt0 : 0 < m) (gt1 : 1 < d.1)
  : n < m.
Proof.
  rewrite <- d.2.
  snapply (lt_leq_lt_trans (m:=1*n)).
  1: rapply (leq_mul_l _ _ 0).
  srapply (nat_mul_r_strictly_monotone (l:=0)).
  rapply (gt_zero_divides n m).
Defined. (* computes: NumberTheory/PrimeFactorization's Example reduces through it *)

(** Divisibility is antisymmetric *)
Definition nat_divides_antisym n m : (n | m) -> (m | n) -> n = m.
Proof.
  intros H1 H2.
  destruct m; only 1: exact (H2.2^ @ nat_mul_zero_r _).
  destruct n; only 1: exact ((nat_mul_zero_r _)^ @ H1.2).
  snapply leq_antisym; napply leq_divides; exact _.
Defined. (* computes: NumberTheory/IntBezout's Example reduces nat_bezout through it *)

Instance antisymmetric_divides : AntiSymmetric NatDivides
  := nat_divides_antisym.

(** If [n] divides [m], then the other factor also divides [m]. *)
Instance divides_divisor n m (H : (n | m)) : (H.1 | m).
Proof.
  exists n.
  lhs napply nat_mul_comm.
  exact H.2.
Defined. (* data: a divisibility carries its quotient *)

(** * 2. Examples *)

Example nat_divides_three_twelve : (3 | 12) := (4; idpath).

Example nat_divides_twelve_trans : (2 | 12)
  := nat_divides_trans ((2; idpath) : (2 | 4)) ((3; idpath) : (4 | 12)).
