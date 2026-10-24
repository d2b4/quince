(** Selecting an element of a list up to permutation: if [x] is in [l]
    then [l] is a permutation of [x :: l'] for the list [l'] of the
    other elements, computed by [list_select].

    Original. The statement list is Rocq Stdlib's Lists.Permutation
    ([Permutation_cons_app] with [in_split]),
    nothing copied; the proofs compute.

    Contents:
    1. Selecting a member
    2. Examples

    Layer: Combinatorics.
    Dependencies: Permutation; HoTT Basics, Types, Spaces.Nat,
    Hierarchy List.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import List ListTheory.
From Quince.Combinatorics Require Import Permutation.
Local Open Scope list_scope.

(** * 1. Selecting a member *)

Section Select.
  Context {A : Type}.

  (** The list of the other elements, which [perm_select] rearranges. *)
  Fixpoint list_select (x : A) (l : list A) : InList x l -> list A
    := match l return InList x l -> list A with
       | nil => fun i => Empty_rec i
       | y :: l => fun i => match i with
                           | inl _ => l
                           | inr j => y :: list_select x l j
                           end
       end.

  Fixpoint perm_select (x : A) (l : list A)
    : forall i : InList x l, Permutation l (x :: list_select x l i)
    := match l return forall i : InList x l, Permutation l (x :: list_select x l i) with
       | nil => fun i => Empty_rec i
       | y :: l => fun i => match i with
                           | inl e => match e with idpath => perm_refl (y :: l) end
                           | inr j => perm_trans (perm_skip y (perm_select x l j))
                                        (perm_swap x y (list_select x l j))
                           end
       end.

End Select.

(** * 2. Examples *)

Example list_select_example
  : list_select 2%nat (1 :: 2 :: 3 :: nil)%nat (inr (inl idpath)) = (1 :: 3 :: nil)%nat
  := idpath.

Example perm_select_example
  : Permutation (1 :: 2 :: 3 :: nil)%nat (2 :: 1 :: 3 :: nil)%nat
  := perm_select 2%nat (1 :: 2 :: 3 :: nil)%nat (inr (inl idpath)).
