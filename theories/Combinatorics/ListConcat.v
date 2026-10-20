(** Flattening a list of lists: [list_concat], its laws for [app],
    [list_map] and [length], and the sum of a flattened list; and the
    kernel's [for_all] on an append.

    Original. The kernel's Spaces.List has no [concat]; the statement
    shapes are Stdlib's [List.concat] lemmas and Mathlib's [List.join].

    Contents:
    1. [list_concat] and its laws
    2. The sum of a flattened list
    3. [for_all] on an append

    Layer: Combinatorics.
    Dependencies: Combinatorics ListSum; Hierarchy Operations,
    Notations, Monoid; HoTT Basics, Types, Spaces.Nat, Spaces.List.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.List.Core Spaces.List.Theory.
From Quince.Hierarchy Require Import Operations Notations Monoid.
From Quince.Combinatorics Require Import ListSum.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. [list_concat] and its laws *)

Fixpoint list_concat {A : Type} (ls : list (list A)) : list A :=
  match ls with
  | nil => nil
  | l :: ls => l ++ list_concat ls
  end.

Example list_concat_example
  : list_concat ((1 :: 2 :: nil) :: nil :: (3 :: nil) :: nil)%nat = (1 :: 2 :: 3 :: nil)%nat
  := idpath.

Definition list_concat_cons {A : Type} (l : list A) (ls : list (list A))
  : list_concat (l :: ls) = l ++ list_concat ls
  := idpath.

Lemma list_concat_app {A : Type} (ls ls' : list (list A))
  : list_concat (ls ++ ls') = list_concat ls ++ list_concat ls'.
Proof.
  induction ls as [| l ls IH]; [reflexivity |].
  exact (ap (app l) IH @ app_assoc l _ _).
Qed.

Lemma list_map_concat {A B : Type} (f : A -> B) (ls : list (list A))
  : list_map f (list_concat ls) = list_concat (list_map (list_map f) ls).
Proof.
  induction ls as [| l ls IH]; [reflexivity |].
  exact (list_map_app f l _ @ ap (app (list_map f l)) IH).
Qed.

(** * 2. The sum of a flattened list *)

Lemma list_sum_concat {A : Type} `{Plus A, Zero A} `{!IsMonoid (A := A) plus zero}
  (ls : list (list A))
  : list_sum (list_concat ls) = list_sum (list_map list_sum ls).
Proof.
  induction ls as [| l ls IH]; [reflexivity |].
  exact (fold_list_app l _ @ ap (plus (list_sum l)) IH).
Qed.

(** * 3. [for_all] on an append *)

Lemma for_all_app {A : Type} (P : A -> Type) (l l' : list A)
  : for_all P l -> for_all P l' -> for_all P (l ++ l').
Proof.
  induction l as [| x l IH]; [intros _ h; exact h |].
  intros [hx hl] h. exact (hx, IH hl h).
Qed.
