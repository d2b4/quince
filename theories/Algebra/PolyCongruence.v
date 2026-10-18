(** Equality of coefficients is a congruence. Two coefficient lists are
    identified when all their coefficients agree, so a list and its
    extension by zeros are identified. Sums, negatives, scalar
    multiples, shifts and cons respect the identification, entry by
    entry. So does the Horner product in each argument: a list whose
    coefficients all vanish has a product with vanishing coefficients,
    and otherwise the heads agree and the tails are identified, so
    induction on the list applies.

    Original. The relation is that of Mathlib's [Polynomial.ext_iff]:
    polynomials are equal when their coefficients are.

    Contents:
    1. The identification
    2. Sums, negatives, scalars and shifts
    3. Products

    Layer: Algebra.
    Dependencies: PolyList; Hierarchy Operations, Notations, Monoid,
    Ring; HoTT Basics, Types, Spaces.Nat, Spaces.List.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.List.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Algebra Require Import PolyList.

Local Open Scope list_scope.
Local Open Scope hierarchy_scope.

Section PolyCongruence.

  Context {R : Type} `{IsRing R}.

  (** * 1. The identification *)

  Definition peq (p q : list R) : Type := forall n, coeff p n = coeff q n.

  Example peq_pad (a : R) : peq [a] [a, 0]
    := fun n => match n with O => idpath | S O => idpath | S (S _) => idpath end.

  Definition peq_refl (p : list R) : peq p p := fun _ => idpath.

  Definition peq_symm (p q : list R) (h : peq p q) : peq q p := fun n => (h n)^.

  Definition peq_trans (p q r : list R) (h : peq p q) (k : peq q r) : peq p r := fun n => h n @ k n.

  Definition peq_cons (a b : R) (p q : list R) (e : a = b) (h : peq p q) : peq (a :: p) (b :: q)
    := fun n => match n with O => e | S n => h n end.

  Definition peq_head (a b : R) (p q : list R) (h : peq (a :: p) (b :: q)) : a = b := h O.

  Definition peq_tail (a b : R) (p q : list R) (h : peq (a :: p) (b :: q)) : peq p q
    := fun n => h (S n).

  (** * 2. Sums, negatives, scalars and shifts *)

  Lemma peq_padd (p p' q q' : list R) (h : peq p p') (k : peq q q')
    : peq (padd p q) (padd p' q').
  Proof. intro n. rewrite !coeff_padd. exact (ap011 plus (h n) (k n)). Qed.

  Lemma peq_pneg (p p' : list R) (h : peq p p') : peq (pneg p) (pneg p').
  Proof. intro n. rewrite !coeff_pneg. exact (ap neg (h n)). Qed.

  Lemma peq_pscale (a : R) (p p' : list R) (h : peq p p') : peq (pscale a p) (pscale a p').
  Proof. intro n. rewrite !coeff_pscale. exact (ap (mult a) (h n)). Qed.

  Definition peq_pshift (p p' : list R) (h : peq p p') : peq (pshift p) (pshift p')
    := peq_cons 0 0 p p' idpath h.

  (** * 3. Products *)

  Lemma pmul_vanish (p q : list R) (h : peq p nil) : peq (pmul p q) nil.
  Proof.
    induction p as [| a p IH]; [exact (peq_refl nil) |]. intro n.
    rewrite coeff_pmul_cons, (h O : a = 0), ring_mult_0_l, (monoid_unit_l (op := plus)).
    destruct n as [| n]; [reflexivity |]. exact (IH (fun k => h (S k)) n).
  Qed.

  Lemma peq_pmul_l (p p' q : list R) (h : peq p p') : peq (pmul p q) (pmul p' q).
  Proof.
    revert p' h. induction p as [| a p IH]; intros [| b p'] h.
    - exact (peq_refl nil).
    - exact (peq_symm _ _ (pmul_vanish (b :: p') q (peq_symm _ _ h))).
    - exact (pmul_vanish (a :: p) q h).
    - refine (peq_padd _ _ _ _ _ (peq_pshift _ _ (IH p' (peq_tail _ _ _ _ h)))).
      rewrite (peq_head _ _ _ _ h). exact (peq_refl _).
  Qed.

  Lemma peq_pmul_r (p q q' : list R) (h : peq q q') : peq (pmul p q) (pmul p q').
  Proof.
    induction p as [| a p IH]; [exact (peq_refl nil) |].
    exact (peq_padd _ _ _ _ (peq_pscale a q q' h) (peq_pshift _ _ IH)).
  Qed.

End PolyCongruence.
