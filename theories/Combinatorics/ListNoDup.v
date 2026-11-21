(** Lists without repetition. [list_nodup l] says that no element of
    [l] occurs again later in [l]. It is invariant under permutation, so
    removing a member by [perm_select] leaves a list without repetition
    that misses the member. Under decidable paths, membership of a list
    ([inlist_dec]) and being without repetition ([list_nodup_dec]) are
    decidable, by functions that compute.

    Original. The statement list is Rocq Stdlib's Lists.List
    ([NoDup], [NoDup_cons_iff], which holds here by definition),
    Sorting.Permutation ([Permutation_NoDup]) and, for section 4,
    Lists.ListDec of Rocq Stdlib 9.1.0 ([In_decidable] and
    [NoDup_decidable], whose [decidable] is a disjunction in [Prop];
    here the answer is a [Decidable] type, which carries the proof),
    nothing copied.

    Contents:
    1. The predicate
    2. Invariance under permutation
    3. Selection
    4. Decidability

    Layer: Combinatorics.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import List.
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

(** * 4. Decidability *)

(** Membership of a list is decidable when paths in [A] are; the
    answer is computed by comparing [a] with each entry in turn. *)
Fixpoint inlist_dec {A : Type} `{DecidablePaths A} (a : A) (l : list A) : Decidable (InList a l)
  := match l with
     | nil => inr idmap
     | b :: m =>
         match dec_paths b a with
         | inl p => inl (inl p)
         | inr np =>
             match inlist_dec a m with
             | inl i => inl (inr i)
             | inr ni => inr (fun h => match h with inl p => np p | inr i => ni i end)
             end
         end
     end.

Example inlist_dec_example
  : (if inlist_dec 2%nat (1%nat :: 2%nat :: nil) then true else false) = true
  := idpath.

(** Being without repetition is decidable when paths in [A] are: the
    head is checked against the tail by [inlist_dec], then the tail in
    turn. *)
Fixpoint list_nodup_dec {A : Type} `{DecidablePaths A} (l : list A)
  : Decidable (list_nodup l)
  := match l with
     | nil => inl tt
     | x :: m =>
         match inlist_dec x m with
         | inl i => inr (fun h => fst h i)
         | inr ni =>
             match list_nodup_dec m with
             | inl h => inl (ni, h)
             | inr nh => inr (fun h => nh (snd h))
             end
         end
     end.

Example list_nodup_dec_yes
  : (if list_nodup_dec (1 :: 2 :: 3 :: nil)%nat then true else false) = true
  := idpath.

Example list_nodup_dec_no
  : (if list_nodup_dec (1 :: 2 :: 1 :: nil)%nat then true else false) = false
  := idpath.

(** The decision is a [Decidable] instance, so [dec] finds it. *)
#[export] Instance decidable_list_nodup {A : Type} `{DecidablePaths A} (l : list A)
  : Decidable (list_nodup l)
  := list_nodup_dec l.

Example decidable_list_nodup_example
  : (if dec (list_nodup (0 :: 0 :: nil)%nat) then true else false) = false
  := idpath.
