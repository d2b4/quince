(** Shapes and index tuples. A shape is the list [[n₁; ...; nₖ]] of the
    dimensions of an array, and an index into it is a tuple
    [(i₁, (..., (iₖ, tt)))] with [iⱼ : Fin nⱼ]. The size of a shape is
    the product of its dimensions. Indices into [s ++ t] are pairs of
    indices into [s] and into [t]; indices into [s] are numbered by
    [Fin (size s)], lexicographically, through [equiv_fin_mul]. Two
    operations on indices act at a position [s] in a shape [s ++ t]:
    exchanging the next two coordinates, which commutes with splitting
    the index after [s], and inserting a repeated coordinate, the index
    pattern of a contraction. An index into the shape [[n; ...; n]] of
    [k] equal dimensions is read as a word of [k] letters in [Fin n].

    Original; numpy's [ndarray.shape] and [ravel_multi_index] for the
    shapes of the statements.

    Contents:
    1. Shapes, indices and sizes
    2. Indices into a concatenation
    3. Numbering the indices
    4. Operations at a position
    5. Repeated dimensions and words
    6. Examples

    Layer: Tensor.
    Dependencies: Combinatorics FinArith; HoTT Basics, Types, Spaces.Nat.Core,
    Spaces.List.Core, Spaces.Finite.Fin.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.List.Core.
From Quince.Hierarchy Require Import FinSets.
From Quince.Combinatorics Require Import FinArith.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. Shapes, indices and sizes *)

Definition shape : Type := list nat.

Fixpoint idx (s : shape) : Type :=
  match s with
  | nil => Unit
  | n :: s => Fin n * idx s
  end.

Fixpoint shape_size (s : shape) : nat :=
  match s with
  | nil => 1
  | n :: s => n * shape_size s
  end.

(** * 2. Indices into a concatenation *)

Fixpoint equiv_idx_app (s t : shape) : idx (s ++ t) <~> idx s * idx t :=
  match s with
  | nil => (prod_unit_l (idx t))^-1
  | n :: s => equiv_prod_assoc (Fin n) (idx s) (idx t) oE equiv_functor_prod_l (equiv_idx_app s t)
  end.

(** * 3. Numbering the indices *)

Fixpoint equiv_idx_fin (s : shape) : idx s <~> Fin (shape_size s) :=
  match s with
  | nil => (sum_empty_l Unit)^-1
  | n :: s => equiv_fin_mul n (shape_size s) oE equiv_functor_prod_l (equiv_idx_fin s)
  end.

(** * 4. Operations at a position *)

Section AtPosition.

  Context (n m : nat) (t : shape).

  Fixpoint idx_swap (s : shape) : idx (s ++ n :: m :: t) -> idx (s ++ m :: n :: t) :=
    match s with
    | nil => fun x => (fst (snd x), (fst x, snd (snd x)))
    | k :: s => fun x => (fst x, idx_swap s (snd x))
    end.

End AtPosition.

Theorem idx_swap_swap (n m : nat) (t s : shape) (x : idx (s ++ n :: m :: t))
  : idx_swap m n t s (idx_swap n m t s x) = x.
Proof.
  induction s as [| k s IH]; cbn.
  - reflexivity.
  - exact (ap (fun y => (fst x, y)) (IH (snd x))).
Qed.

Definition equiv_idx_swap (n m : nat) (t s : shape) : idx (s ++ n :: m :: t) <~> idx (s ++ m :: n :: t)
  := equiv_adjointify (idx_swap n m t s) (idx_swap m n t s) (idx_swap_swap m n t s) (idx_swap_swap n m t s).

(** Splitting an index after [s] commutes with transposing the two
    indices after [s]. *)
Theorem equiv_idx_app_swap (n m : nat) (t s : shape) (x : idx (s ++ n :: m :: t))
  : equiv_idx_app s (m :: n :: t) (idx_swap n m t s x)
    = (fst (equiv_idx_app s (n :: m :: t) x), idx_swap n m t nil (snd (equiv_idx_app s (n :: m :: t) x))).
Proof.
  induction s as [| k s IH]; cbn.
  - reflexivity.
  - rewrite (IH (snd x)). reflexivity.
Qed.

Section Repeat.

  Context (n : nat) (t : shape).

  Fixpoint idx_repeat (s : shape) : idx (s ++ t) -> Fin n -> idx (s ++ n :: n :: t) :=
    match s with
    | nil => fun x k => (k, (k, x))
    | j :: s => fun x k => (fst x, idx_repeat s (snd x) k)
    end.

End Repeat.

(** * 5. Repeated dimensions and words *)

(** The shape [[n; ...; n]] with [k] entries. *)
Fixpoint shape_repeat (k n : nat) : shape :=
  match k with
  | O => nil
  | S k => n :: shape_repeat k n
  end.

(** The word read off an index of [shape_repeat k n]. *)
Fixpoint word_of_idx {n : nat} (k : nat) : idx (shape_repeat k n) -> list (Fin n) :=
  match k with
  | O => fun _ => nil
  | S k => fun a => fst a :: word_of_idx k (snd a)
  end.

Lemma length_word_of_idx {n : nat} (k : nat) (a : idx (shape_repeat k n))
  : length (word_of_idx k a) = k.
Proof.
  induction k as [| k IH].
  - reflexivity.
  - exact (ap S (IH (snd a))).
Qed.

(** * 6. Examples *)

Example idx_two (i : Fin 2) (j : Fin 3) : idx (2 :: 3 :: nil) := (i, (j, tt)).

Example shape_size_two_three : shape_size (2 :: 3 :: nil) = 6 := idpath.

Example equiv_idx_app_pair (i : Fin 2) (j : Fin 3)
  : equiv_idx_app (2 :: nil) (3 :: nil) (i, (j, tt)) = ((i, tt), (j, tt)) := idpath.

Example idx_swap_head (i : Fin 2) (j : Fin 3) (x : idx nil)
  : idx_swap 2 3 nil nil (i, (j, x)) = (j, (i, x)) := idpath.

Example idx_repeat_at (k : Fin 2) (i : Fin 4) (j : Fin 5)
  : idx_repeat 2 (5 :: nil) (4 :: nil) (i, (j, tt)) k = (i, (k, (k, (j, tt)))) := idpath.

Example shape_repeat_three : shape_repeat 3 2 = 2 :: 2 :: 2 :: nil := idpath.

Example word_of_idx_two (i j : Fin 4) : word_of_idx 2 (i, (j, tt)) = i :: j :: nil := idpath.
