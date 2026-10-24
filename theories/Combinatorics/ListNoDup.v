(** Lists without repetition. [list_nodup l] says that no element of
    [l] occurs again later in [l]. It is invariant under permutation, so
    removing a member by [perm_select] leaves a list without repetition
    that misses the member; with decidable paths it is decidable.

    Original. The statement list is Rocq Stdlib's Lists.List
    ([NoDup], [NoDup_cons_iff]) and Lists.Permutation
    ([Permutation_NoDup]), nothing copied.

    Contents:
    1. The predicate
    2. Invariance under permutation
    3. Selection

    Layer: Combinatorics.
    Dependencies: Permutation, PermutationCons; Hierarchy List; HoTT
    Basics, Types, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import List ListTheory.
From Quince.Combinatorics Require Import Permutation PermutationCons.
Local Open Scope list_scope.

(** * 1. The predicate *)

Fixpoint list_nodup {A : Type} (l : list A) : Type
  := match l with
     | nil => Unit
     | x :: l => (~ InList x l) * list_nodup l
     end.

Example list_nodup_example : list_nodup (1 :: 2 :: nil)%nat.
Proof. refine (_, (Empty_rec, tt)). intros [e | []]. discriminate e. Qed.

(** * 2. Invariance under permutation *)

Section Permute.
  Context {A : Type}.

  Fixpoint perm_nodup {l l' : list A} (p : Permutation l l') : list_nodup l -> list_nodup l'
    := match p with
       | perm_nil => idmap
       | perm_skip x _ _ q
         => fun h => (fun i => fst h (perm_inlist (perm_sym q) x i), perm_nodup q (snd h))
       | perm_swap x y l
         => fun h => (fun i => match i with
                               | inl e => fst h (inl e^)
                               | inr j => fst (snd h) j
                               end,
                      (fun j => fst h (inr j), snd (snd h)))
       | perm_trans _ _ _ q r => fun h => perm_nodup r (perm_nodup q h)
       end.

  (** * 3. Selection *)

  Definition nodup_select (x : A) (l : list A) (i : InList x l) (h : list_nodup l)
    : (~ InList x (list_select x l i)) * list_nodup (list_select x l i)
    := perm_nodup (perm_select x l i) h.

  (** A member other than [x] stays after [x] is removed. *)
  Definition inlist_select (x y : A) (l : list A) (i : InList x l) (j : InList y l)
    (ne : x <> y) : InList y (list_select x l i).
  Proof.
    destruct (perm_inlist (perm_select x l i) y j) as [e | k]; [elim (ne e) | exact k].
  Defined. (* data: its value is computed with *)

  Definition length_select (x : A) (l : list A) (i : InList x l)
    : length l = S (length (list_select x l i))
    := perm_length (perm_select x l i).

End Permute.
