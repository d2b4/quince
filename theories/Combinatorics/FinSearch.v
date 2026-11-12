(** Search over a finite type: a decidable predicate on [Fin m] holds
    at some index, found by search, or fails at every index. The
    search tries the indices in order, so the index found is the least;
    the type of [search_fin] does not record this, and nothing here
    proves it.

    Contents:
    1. Searching [Fin m]

    Layer: Combinatorics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinNat.

(** * 1. Searching [Fin m] *)

Definition search_fin {m : nat} (P : Fin m -> Type) (d : forall i, Decidable (P i))
  : {i : Fin m & P i} + (forall i, ~ P i).
Proof.
  induction m as [| m IH].
  - right. intros [].
  - destruct (IH (fun i => P (inl i)) (fun i => d (inl i))) as [[i r] | z].
    + left. exact (inl i; r).
    + destruct (d (inr tt)) as [r | r].
      * left. exact (inr tt; r).
      * right. intros [i | []]; [exact (z i) | exact r].
Defined. (* data: its value is computed with *)

Example search_fin_two
  : match search_fin (m := 3) (fun i => fin_to_nat i = 2%nat) (fun _ => _) with
    | inl s => fin_to_nat s.1 | inr _ => 0%nat end = 2%nat
  := idpath.
