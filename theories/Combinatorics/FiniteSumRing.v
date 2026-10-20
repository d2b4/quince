(** The ring laws of finite sums. In a ring a constant factor comes out
    of a sum on either side, a sum of negatives is the negative of the
    sum, and a difference of sums is the sum of the differences; each
    holds for [sum_fin] by induction on the length, and for [fsum] at an
    enumeration.

    Original; the statement shapes are Mathlib's [Finset.mul_sum],
    [Finset.sum_mul], [Finset.sum_neg_distrib] and [Finset.sum_sub_distrib].

    Contents:
    1. Sums over [Fin n]
    2. Sums over a finite type

    Layer: Combinatorics.
    Dependencies: ListSum, FiniteSum; Hierarchy Operations, Notations,
    Monoid, Ring; HoTT Basics, Types, Truncations, Spaces.Finite.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Finite.Fin Spaces.Finite.Finite.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Combinatorics Require Import ListSum FiniteSum.
Local Open Scope hierarchy_scope.

Section FiniteSumRing.

  Context {A : Type} `{IsRing A}.

  #[local] Instance iscommutativemonoid_plus_finitesumring : IsCommutativeMonoid (A := A) plus zero
    := iscommutativemonoid_isabgroup.

  (** * 1. Sums over [Fin n] *)

  Lemma sum_fin_mult_l (c : A) (n : nat) (u : Fin n -> A)
    : c * sum_fin n u = sum_fin n (fun k => c * u k).
  Proof.
    induction n as [| n IH].
    - exact (ring_mult_0_r c).
    - exact (ring_distr_l _ _ _ @ ap (fun w => w + _) (IH _)).
  Qed.

  Lemma sum_fin_mult_r (c : A) (n : nat) (u : Fin n -> A)
    : sum_fin n u * c = sum_fin n (fun k => u k * c).
  Proof.
    induction n as [| n IH].
    - exact (ring_mult_0_l c).
    - exact (ring_distr_r _ _ _ @ ap (fun w => w + _) (IH _)).
  Qed.

  Lemma sum_fin_neg (n : nat) (f : Fin n -> A)
    : sum_fin n (fun k => - f k) = - sum_fin n f.
  Proof.
    induction n as [| n IH].
    - exact (group_inv_unit (op := plus))^.
    - refine (ap (fun w => w + _) (IH _) @ abgroup_comm (op := plus) _ _ @ _).
      exact (group_inv_op (op := plus) _ _)^.
  Qed.

  Lemma sum_fin_minus (n : nat) (a b : Fin n -> A)
    : sum_fin n a - sum_fin n b = sum_fin n (fun i => a i - b i).
  Proof. exact (ap (plus _) (sum_fin_neg n b)^ @ (sum_fin_plus n a _)^). Qed.

  (** * 2. Sums over a finite type *)

  Lemma fsum_mult_l {X : Type} `{Finite X} (c : A) (f : X -> A)
    : c * fsum f = fsum (fun x => c * f x).
  Proof.
    pose proof (merely_equiv_fin X) as e. strip_truncations.
    exact (ap (mult c) (fsum_enum _ e f) @ sum_fin_mult_l c _ _ @ (fsum_enum _ e _)^).
  Qed.

  Lemma fsum_mult_r {X : Type} `{Finite X} (f : X -> A) (c : A)
    : fsum f * c = fsum (fun x => f x * c).
  Proof.
    pose proof (merely_equiv_fin X) as e. strip_truncations.
    exact (ap (fun w => w * c) (fsum_enum _ e f) @ sum_fin_mult_r c _ _ @ (fsum_enum _ e _)^).
  Qed.

  Lemma fsum_neg {X : Type} `{Finite X} (f : X -> A) : fsum (fun x => - f x) = - fsum f.
  Proof.
    pose proof (merely_equiv_fin X) as e. strip_truncations.
    exact (fsum_enum _ e _ @ sum_fin_neg _ _ @ ap neg (fsum_enum _ e f)^).
  Qed.

End FiniteSumRing.
