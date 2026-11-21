(** Search over a finite type: a decidable predicate on [Fin m] holds
    at some index, found by search, or fails at every index. The
    search tries the indices in order, so the index found is the least:
    [search_fin_least] proves that whenever [P j] holds the search
    succeeds at an index at most [j], and [search_fin_min] is the
    search with that minimality in its type.

    Contents:
    1. Searching [Fin m]
    2. The least witness

    Layer: Combinatorics.

    Provenance: original.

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

(** * 2. The least witness *)

(** If [P j] holds, [search_fin] succeeds, at an index at most [j]. *)
Theorem search_fin_least {m : nat} (P : Fin m -> Type) (d : forall i, Decidable (P i))
  (j : Fin m) (p : P j)
  : match search_fin P d with
    | inl s => (fin_to_nat s.1 <= fin_to_nat j)%nat
    | inr _ => Empty
    end.
Proof.
  induction m as [| m IH].
  - destruct j.
  - cbn. change (nat_rect ?M ?b ?s m) with (fun Q e => @search_fin m Q e); cbv beta.
    destruct j as [j | []].
    + pose proof (IH _ (fun i => d (inl i)) j p) as h.
      destruct (search_fin _ _) as [[i r] | z]; [exact h | destruct h].
    + destruct (search_fin _ _) as [[i r] | z].
      * exact (leq_succ_l (is_bounded_fin_to_nat i)).
      * destruct (d (inr tt)) as [r | r]; [exact (leq_refl m) | exact (r p)].
Qed.

(** The search with its least witness: an index where [P] holds and
    which is at most every index where [P] holds, or a proof that [P]
    fails everywhere. *)
Definition search_fin_min {m : nat} (P : Fin m -> Type) (d : forall i, Decidable (P i))
  : {i : Fin m & P i * forall j, P j -> (fin_to_nat i <= fin_to_nat j)%nat}
    + (forall i, ~ P i).
Proof.
  pose proof (search_fin_least P d) as h.
  destruct (search_fin P d) as [[i r] | z].
  - left. exact (i; (r, h)).
  - right. exact z.
Defined. (* data: its value is computed with *)

Example search_fin_min_first
  : match search_fin_min (m := 5) (fun i => (2 <= fin_to_nat i)%nat) (fun _ => _) with
    | inl s => fin_to_nat s.1 | inr _ => 0%nat end = 2%nat
  := idpath.

Example search_fin_min_none
  : match search_fin_min (m := 3) (fun i => (5 <= fin_to_nat i)%nat) (fun _ => _) with
    | inl _ => false | inr _ => true end = true
  := idpath.
