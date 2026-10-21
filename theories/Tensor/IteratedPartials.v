(** Iterated partial derivatives of a map [Rⁿ → R], and their symmetry.
    A word [a₁ ⋯ aₖ] of coordinates names the partial derivative
    [∂_{a₁} ⋯ ∂_{aₖ} f], the last letter taken first: a family [P] of
    maps indexed by words is the iterated partials of [f] to order [K]
    when [P nil = f] and each [P (i :: w)] with [w] shorter than [K] is
    the partial of [P w] in the [i]-th coordinate, at every point of
    [Rⁿ]. When moreover the partials [i ↦ P (i :: w)] are continuous,
    exchanging two adjacent letters of a word of length at most [K]
    does not change its partial: for two letters at the front this is
    Schwarz's theorem (Analysis/SecondPartials) for [P w], and a prefix
    takes partials of two maps already equal. So the partials of order
    [k] form an array of shape [[n; ...; n]] (Tensor/TensorArray),
    fixed by the transposition of any two adjacent indices.

    Original; Spivak, *Calculus on Manifolds*, chapter 2, for the
    statements. Over all of [Rⁿ], not an open subset.

    Contents:
    1. Words and iterated partials
    2. Exchanging two adjacent letters
    3. The array of partials of order [k]

    Layer: Tensor.
    Dependencies: TensorArray, Shape; Analysis SecondPartials,
    PartialIncrement, FrechetDerivative, Derivatives; LinearAlgebra
    DotProduct; Algebra Module, FreeModule, Matrix, MatrixTranspose; Reals
    Axioms, Ring, Inequalities; Hierarchy Operations, Notations, Orders,
    Monoid, Ring, Field, OrderedRing, OrderedField; HoTT Basics, Types,
    ExcludedMiddle, Spaces.Nat.Core, Spaces.List.Core,
    Spaces.List.Theory, Spaces.Finite.Fin.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core Spaces.List.Core
  Spaces.List.Theory Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring Field OrderedRing
  OrderedField.
From Quince.Reals Require Import Axioms Ring Inequalities.
From Quince.Algebra Require Import Module FreeModule Matrix MatrixTranspose.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import Derivatives FrechetDerivative PartialIncrement
  SecondPartials.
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

(** * 2. Exchanging two adjacent letters *)

Lemma length_swap {A : Type} (u : list A) (i j : A) (w : list A)
  : length (u ++ i :: j :: w) = length (u ++ j :: i :: w).
Proof.
  induction u as [| a u IH].
  - reflexivity.
  - exact (ap S IH).
Qed.

Section Swap.

  Context `{em : ExcludedMiddle} `{fe : Funext}.

  Theorem partials_swap {n : nat} (K : nat) (f : fvec (R := R) n -> R)
    (P : list (Fin n) -> fvec (R := R) n -> R) (hP : IsIteratedPartials K f P)
    (hc : PartialsContinuous K P)
    : forall u i j w, (length (u ++ i :: j :: w) <= K)%nat
      -> forall y, P (u ++ i :: j :: w) y = P (u ++ j :: i :: w) y.
  Proof.
    intro u; induction u as [| a u IH]; intros i j w hl y.
    - exact (ap (fun A => A i j)
               (hessian_symmetric (P w) y (fun z j' => P (j' :: w) z)
                  (fun z j' i' => P (i' :: j' :: w) z) 1 Rlt_0_1
                  (fun k _ j' => snd hP w (leq_succ_l hl) (y + k) j')
                  (fun k _ i' j' => snd hP (j' :: w) hl (y + k) i')
                  (fun j' => hc (j' :: w) hl y))).
    - pose proof (path_forall _ _ (IH i j w (leq_succ_l hl))) as e.
      pose proof (snd hP (u ++ i :: j :: w) hl y a) as p1.
      pose proof (snd hP (u ++ j :: i :: w)
                    (transport (fun l => (S l <= K)%nat) (length_swap u i j w) hl) y a) as p2.
      exact (uniqueness_limite _ 0 _ _ (transport (fun g => rpartial g y a _) e p1) p2).
  Qed.

End Swap.

(** * 3. The array of partials of order [k] *)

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

Example shape_repeat_three : shape_repeat 3 2 = (2 :: 2 :: 2 :: nil)%nat := idpath.

Example partials_array_entry {n : nat} (P : list (Fin n) -> fvec (R := R) n -> R) (y : fvec n)
  (i j : Fin n)
  : partials_array P 2%nat y (i, (j, tt)) = P (i :: j :: nil) y
  := idpath.

Example partials_array_at_entry {n : nat} (P : list (Fin n) -> fvec (R := R) n -> R) (y : fvec n)
  (a i j : Fin n)
  : partials_array_at P 1%nat 0%nat y (a, (i, (j, tt))) = P (a :: i :: j :: nil) y
  := idpath.

Section Symmetric.

  Context `{em : ExcludedMiddle} `{fe : Funext}.

  (** The array of partials of order [p + 2 + k ≤ K] is fixed by the
      transposition of its indices [p] and [p + 1]. *)
  Theorem partials_array_at_symmetric {n : nat} (K : nat) (f : fvec (R := R) n -> R)
    (P : list (Fin n) -> fvec (R := R) n -> R) (hP : IsIteratedPartials K f P)
    (hc : PartialsContinuous K P) (p k : nat) (hl : (p + S (S k) <= K)%nat) (y : fvec n)
    : array_transpose_at n n (shape_repeat k n) (shape_repeat p n) (partials_array_at P p k y)
      = partials_array_at P p k y.
  Proof.
    apply path_forall; intro x.
    unfold array_transpose_at, array_reindex, partials_array_at.
    rewrite equiv_idx_app_swap.
    destruct (equiv_idx_app (shape_repeat p n) (n :: n :: shape_repeat k n) x) as [b [i [j a]]].
    cbn.
    refine (partials_swap K f P hP hc _ j i _ _ y).
    refine (transport (fun l => (l <= K)%nat) (length_app _ _ @ _)^ hl).
    exact (ap011 (fun l l' => (l + S (S l'))%nat) (length_word_of_idx p b) (length_word_of_idx k a)).
  Qed.

  (** At the front: the array of partials of order [k + 2 ≤ K] is fixed
      by transposing its first two indices. *)
  Corollary partials_array_symmetric {n : nat} (K : nat) (f : fvec (R := R) n -> R)
    (P : list (Fin n) -> fvec (R := R) n -> R) (hP : IsIteratedPartials K f P)
    (hc : PartialsContinuous K P) (k : nat) (hl : (S (S k) <= K)%nat) (y : fvec n)
    : array_transpose_at n n (shape_repeat k n) nil (partials_array P (S (S k)) y)
      = partials_array P (S (S k)) y.
  Proof. exact (partials_array_at_symmetric K f P hP hc 0 k hl y). Qed.

End Symmetric.
