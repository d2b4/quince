(** A number below [n] as an element of [Fin n] ([fin_of_nat]), and
    the embedding [r ↦ off + r] of [Fin a] into [Fin b] when
    [off + a ≤ b] ([fin_offset]); at offset [0] it is the inclusion of
    the first [a] indices. LinearAlgebra's EckartYoung, SVDThin and
    CourantFischer use both. Logic/UniversalModel keeps its own
    [fin_lift], the same map by recursion on [a ≤ b], because its
    weakening [ctx_lift_succ] holds by computation, as [fin_incl].

    Original, over Hierarchy/FinNat's [finnat_to_fin].

    Contents:
    1. An index from its number
    2. The embedding at an offset

    Layer: Hierarchy.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Fin FinNat.

Local Open Scope nat_scope.

(** * 1. An index from its number *)

Definition fin_of_nat {n : nat} (k : nat) (h : k < n) : Fin n := finnat_to_fin (k; h).

Example fin_of_nat_two : fin_to_nat (fin_of_nat (n := 4) 2 _) = 2 := idpath.

Lemma fin_of_nat_to_nat {n : nat} (k : nat) (h : k < n) : fin_to_nat (fin_of_nat k h) = k.
Proof. exact (ap pr1 (path_finnat_to_fin_to_finnat _)). Qed.

(** * 2. The embedding at an offset *)

(** The indices [off, …, off + a - 1] of [Fin b]. *)
Definition fin_offset {a b : nat} (off : nat) (h : off + a <= b) (r : Fin a) : Fin b.
Proof.
  refine (fin_of_nat (off + fin_to_nat r) (leq_trans _ h)).
  rewrite <- nat_add_succ_r. exact (nat_add_l_monotone off (is_bounded_fin_to_nat r)).
Defined. (* data: an index, computed with *)

Example fin_offset_one : fin_to_nat (fin_offset (a := 1) (b := 3) 2 _ (inr tt)) = 2
  := idpath.

Example fin_offset_zero : fin_to_nat (fin_offset (a := 2) (b := 3) 0 _ (inr tt)) = 1
  := idpath.

Lemma fin_offset_nat {a b : nat} (off : nat) (h : off + a <= b) (r : Fin a)
  : fin_to_nat (fin_offset off h r) = off + fin_to_nat r.
Proof. exact (fin_of_nat_to_nat _ _). Qed.
