(** Flattening a list of lists: [list_concat], its laws for [app],
    [list_map] and [length], and the sum of a flattened list; the
    kernel's [for_all] on an append; and the flat map [flat_map h l],
    the lists [h x] along [l] joined, with its laws for [list_map] and
    membership.

    Original. The kernel's Spaces.List has no [concat]; the statement
    shapes are Stdlib's [List.concat] and [List.flat_map] lemmas and
    Mathlib's [List.join] and [List.flatMap].

    Contents:
    1. [list_concat] and its laws
    2. The sum of a flattened list
    3. [for_all] on an append
    4. Flat maps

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

(** * 4. Flat maps *)

Fixpoint flat_map {A B : Type} (h : A -> list B) (l : list A) : list B
  := match l with
     | nil => nil
     | x :: l' => h x ++ flat_map h l'
     end.

Example flat_map_example
  : flat_map (fun n => n :: n :: nil) (1 :: 2 :: nil)%nat = (1 :: 1 :: 2 :: 2 :: nil)%nat
  := idpath.

Lemma flat_map_concat {A B : Type} (h : A -> list B) (l : list A)
  : flat_map h l = list_concat (list_map h l).
Proof.
  induction l as [| x l IH]; [reflexivity |].
  exact (ap (app (h x)) IH).
Qed.

Lemma flat_map_ext {A B : Type} (h h' : A -> list B) (e : forall x, h x = h' x) (l : list A)
  : flat_map h l = flat_map h' l.
Proof.
  induction l as [| x l IH]; [reflexivity |].
  exact (ap011 app (e x) IH).
Qed.

Lemma flat_map_nil {A B : Type} (l : list A) : flat_map (fun _ => nil : list B) l = nil.
Proof. induction l as [| x l IH]; [reflexivity | exact IH]. Qed.

Lemma list_map_flat_map {A B C : Type} (g : B -> C) (h : A -> list B) (l : list A)
  : list_map g (flat_map h l) = flat_map (fun x => list_map g (h x)) l.
Proof.
  induction l as [| x l IH]; [reflexivity |].
  exact (list_map_app g (h x) _ @ ap (app (list_map g (h x))) IH).
Qed.

(** A member of [h x], for [x] in [l], is in the flat map. *)
Lemma inlist_flat_map {A B : Type} (h : A -> list B) (l : list A) (x : A) (y : B)
  (hx : InList x l) (hy : InList y (h x))
  : InList y (flat_map h l).
Proof.
  induction l as [| x' l IH]; [destruct hx |].
  destruct hx as [p | hx].
  - destruct p. exact (equiv_inlist_app _ _ y (inl hy)).
  - exact (equiv_inlist_app _ _ y (inr (IH hx))).
Qed.
