(** Iterated partial derivatives of a map [Rⁿ → R], and their symmetry.
    A word [a₁ ⋯ aₖ] of coordinates names the partial derivative
    [∂_{a₁} ⋯ ∂_{aₖ} f], the last letter taken first: a family [P] of
    maps indexed by words is the iterated partials of [f] to order [K]
    when [P nil = f] and each [P (i :: w)] with [w] shorter than [K] is
    the partial of [P w] in the [i]-th coordinate, at every point of
    [Rⁿ]. The partials of order [k] form an array of shape
    [[n; ...; n]] (Tensor/TensorArray). When moreover the partials
    [i ↦ P (i :: w)] are continuous, exchanging two adjacent letters of
    a word of length at most [K] does not change its partial, so the
    array is fixed by the transposition of any two adjacent indices:
    Tensor/IteratedPartialsOpen proves this on an open set and gets
    these whole-space statements from it ([partials_swap],
    [partials_array_at_symmetric], [partials_array_symmetric]).

    Original; Spivak, *Calculus on Manifolds*, chapter 2, for the
    statements. Over all of [Rⁿ], not an open subset.

    Contents:
    1. Words and iterated partials
    2. Exchanging two adjacent letters keeps the length
    3. The array of partials of order [k]

    Layer: Tensor.
    Dependencies: TensorArray, Shape; Analysis PartialIncrement,
    FrechetDerivative, Derivatives; LinearAlgebra DotProduct; Algebra
    Module, FreeModule, Matrix, MatrixTranspose; Reals Axioms, Ring,
    Inequalities; Hierarchy Operations, Notations, Orders, List,
    ListTheory, FinSets; HoTT Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import List ListTheory FinSets Operations
  Notations Orders.
From Quince.Reals Require Import Axioms Ring Inequalities.
From Quince.Algebra Require Import Module FreeModule Matrix MatrixTranspose.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import Derivatives FrechetDerivative PartialIncrement.
From Quince.Tensor Require Import Shape TensorArray.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Words and iterated partials *)

(** [P] is the family of iterated partials of [f] up to order [K]. *)
Definition IsIteratedPartials {n : nat} (K : nat) (f : fvec (R := R) n -> R)
  (P : list (Fin n) -> fvec (R := R) n -> R) : Type
  := (forall y, P nil y = f y)
     * (forall w, (length w < K)%nat -> forall y i, rpartial (P w) y i (P (i :: w) y)).

(** The partials [i ↦ P (i :: w)] of order at most [K] are continuous. *)
Definition PartialsContinuous {n : nat} (K : nat) (P : list (Fin n) -> fvec (R := R) n -> R)
  : Type
  := forall w, (length w < K)%nat -> forall y, continuous_at_vec (fun z i => P (i :: w) z) y.

Example isiteratedpartials_at {n : nat} (K : nat) (f : fvec (R := R) n -> R)
  (P : list (Fin n) -> fvec (R := R) n -> R)
  : IsIteratedPartials K f P
    = ((forall y, P nil y = f y)
       * (forall w, (length w < K)%nat -> forall y i,
            derivable_pt_lim (fun t => P w (y + scalar t (fbasis n i))) 0 (P (i :: w) y)))
  := idpath.

Example partialscontinuous_at {n : nat} (K : nat) (P : list (Fin n) -> fvec (R := R) n -> R)
  : PartialsContinuous K P
    = forall w, (length w < K)%nat -> forall y, continuous_at_vec (fun z i => P (i :: w) z) y
  := idpath.

(** * 2. Exchanging two adjacent letters keeps the length *)

Lemma length_swap {A : Type} (u : list A) (i j : A) (w : list A)
  : length (u ++ i :: j :: w) = length (u ++ j :: i :: w).
Proof.
  induction u as [| a u IH].
  - reflexivity.
  - exact (ap S IH).
Qed.

(** * 3. The array of partials of order [k] *)

(** The partials of order [k] at [y] as an array. *)
Definition partials_array {n : nat} (P : list (Fin n) -> fvec (R := R) n -> R) (k : nat)
  (y : fvec n) : tensor_array (R := R) (shape_repeat k n)
  := fun a => P (word_of_idx k a) y.

(** The partials of order [p + 2 + k] at [y], their indices split
    after the first [p], so that the next two may be transposed. *)
Definition partials_array_at {n : nat} (P : list (Fin n) -> fvec (R := R) n -> R) (p k : nat)
  (y : fvec n) : tensor_array (R := R) (shape_repeat p n ++ n :: n :: shape_repeat k n)
  := fun a => P (word_of_idx p (fst (equiv_idx_app _ _ a))
                 ++ word_of_idx (S (S k)) (snd (equiv_idx_app _ _ a))) y.

Example partials_array_entry {n : nat} (P : list (Fin n) -> fvec (R := R) n -> R) (y : fvec n)
  (i j : Fin n)
  : partials_array P 2%nat y (i, (j, tt)) = P (i :: j :: nil) y
  := idpath.

Example partials_array_at_entry {n : nat} (P : list (Fin n) -> fvec (R := R) n -> R) (y : fvec n)
  (a i j : Fin n)
  : partials_array_at P 1%nat 0%nat y (a, (i, (j, tt))) = P (a :: i :: j :: nil) y
  := idpath.
