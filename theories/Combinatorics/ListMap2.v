(** Two laws of Hierarchy/List's [list_map2] with truncating defaults: a map
    that ignores its first argument is a [list_map] of the second list,
    and a post-composed function factors out as a [list_map].

    Original, written for the statistics line. Rocq Stdlib has no
    [map2] on lists, and the lemmas of its [Vector.map2]
    ([nth_map2], [map2_ext]) are not these laws.

    Layer: Combinatorics.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import List ListTheory.
Local Open Scope list_scope.

Lemma list_map2_snd {A B C : Type} (f : B -> C) (l1 : list A) (l2 : list B)
  (p : length l1 = length l2)
  : list_map2 (fun _ y => f y) (fun _ => nil) (fun _ => nil) l1 l2 = list_map f l2.
Proof.
  revert l2 p; induction l1 as [| a l1 IH]; intros [| b l2] p; try reflexivity.
  - exact (Empty_rec (neq_nat_zero_succ _ p)).
  - exact (ap (cons (f b)) (IH l2 (path_nat_succ _ _ p))).
Qed.

Lemma list_map2_map {A B C D : Type} (f : A -> B -> C) (g : C -> D)
  (l1 : list A) (l2 : list B)
  : list_map2 (fun a b => g (f a b)) (fun _ => nil) (fun _ => nil) l1 l2
    = list_map g (list_map2 f (fun _ => nil) (fun _ => nil) l1 l2).
Proof.
  revert l2; induction l1 as [| a l1 IH]; intros [| b l2]; try reflexivity.
  exact (ap (cons (g (f a b))) (IH l2)).
Qed.
