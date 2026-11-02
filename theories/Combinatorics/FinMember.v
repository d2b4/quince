(** Lists of the coordinates of [Fin m]: [fin_memb i l], whether [i]
    occurs in [l], decided by [dec_paths]; [fin_all m], every
    coordinate, the last first, so [fin_memb i (fin_all m) = true]
    ([fin_memb_all]). They let an argument replace the coordinates of a
    vector one at a time, by induction on a list.

    Original.

    Contents:
    1. Membership and the list of every coordinate
    2. Examples

    Layer: Combinatorics.
    Dependencies: Hierarchy List, FinSets; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import List FinSets.

(** * 1. Membership and the list of every coordinate *)

(** Whether [i] occurs in a list of coordinates. *)
Fixpoint fin_memb {m : nat} (i : Fin m) (l : list (Fin m)) : Bool
  := match l with
     | nil => false
     | cons k l => match dec_paths i k with inl _ => true | inr _ => fin_memb i l end
     end.

(** Every coordinate of [Fin m], the last first. *)
Fixpoint fin_all (m : nat) : list (Fin m)
  := match m with
     | O => nil
     | S m => cons (inr tt) (list_map inl (fin_all m))
     end.

Lemma fin_memb_map_inl {m : nat} (j : Fin m) (l : list (Fin m))
  : fin_memb (inl j : Fin (S m)) (list_map inl l) = fin_memb j l.
Proof.
  induction l as [| k l IH]; [reflexivity |]. cbn.
  destruct (dec_paths (inl j : Fin (S m)) (inl k)) as [e | e];
    destruct (dec_paths j k) as [e' | e']; try reflexivity; try exact IH.
Qed.

Lemma fin_memb_all {m : nat} (i : Fin m) : fin_memb i (fin_all m) = true.
Proof.
  induction m as [| m IH]; [destruct i |].
  destruct i as [j | []]; [| reflexivity].
  exact (fin_memb_map_inl j _ @ IH j).
Qed.

(** * 2. Examples *)

Example fin_memb_last : fin_memb (inr tt : Fin 2) (fin_all 2) = true := idpath.

Example fin_all_length : length (fin_all 3) = 3%nat := idpath.
