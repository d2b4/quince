(** Range sums of real vectors. A sum [Σ_{i<N} f i] of vectors in
    [fvec d] is read coordinatewise ([vec_sum_range_at]), and the dot
    product with a fixed vector passes inside it ([dot_sum_range]).

    Original over section 9's FreeModule and section 11's DotProduct.

    Contents:
    1. Range sums of vectors
    2. Examples

    Layer: LinearAlgebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From Quince.Hierarchy Require Import FinSets.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import RangeSum.
From Quince.Reals Require Import Axioms.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.

Local Open Scope hierarchy_scope.

(** * 1. Range sums of vectors *)

(** A sum of vectors, read at one coordinate. *)
Lemma vec_sum_range_at {d : nat} (f : nat -> fvec (R := R) d) (n : nat) (j : Fin d)
  : sum_range f n j = sum_range (fun m => f m j) n.
Proof.
  induction n as [|n IH]; [reflexivity|].
  change (sum_range f n j + f n j = sum_range (fun m => f m j) n + f n j).
  rewrite IH. reflexivity.
Qed.

(** [⟨v, Σ_{l<n} f l⟩ = Σ_{l<n} ⟨v, f l⟩]. *)
Lemma dot_sum_range `{ua : Univalence}
    {d : nat} (v : fvec (R := R) d) (f : nat -> fvec (R := R) d)
  (n : nat) : dot v (sum_range f n) = sum_range (fun l => dot v (f l)) n.
Proof.
  induction n as [|n IH].
  - exact (dot_zero_r v).
  - change (dot v (sum_range f n + f n) = sum_range (fun l => dot v (f l)) n + dot v (f n)).
    rewrite dot_plus_r, IH. reflexivity.
Qed.

(** * 2. Examples *)

Example vec_sum_range_at_one {d : nat} (f : nat -> fvec (R := R) d) (j : Fin d)
  : sum_range f 1 j = 0 + f 0%nat j := idpath.
