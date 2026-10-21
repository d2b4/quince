(** Sums over permutations and products over [Fin n], the tools of the
    Leibniz formula. A product over [Fin n] is a sum in the
    multiplicative monoid of a commutative ring, so it is unchanged by
    reindexing along a permutation; it vanishes with one factor, and it
    is one factor times the product with that factor replaced by [1].
    The sign of a permutation, read in a ring as [1] or [-1], is
    multiplicative.

    Original over section 9's Sign and section 4's FiniteSumTypes; the
    statement shapes are Mathlib's [Finset.prod_equiv] and
    [Equiv.Perm.sign_mul].

    Contents:
    1. Products over [Fin n]
    2. The sign in a ring

    Layer: LinearAlgebra.
    Dependencies: Algebra GroupHom, SymmetricGroup, Sign, FreeModule,
    Matrix, CRingTactic; Combinatorics ListSum, FinSumPermute,
    FiniteSumTypes; Hierarchy Operations, Notations, Monoid, Ring; HoTT
    Basics, Types, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Combinatorics Require Import ListSum FinSumPermute FiniteSumTypes.
From Quince.Algebra Require Import GroupHom SymmetricGroup Sign FreeModule Matrix CRingTactic.

Local Open Scope hierarchy_scope.

Section PermSum.

  Context {R : Type} `{IsCommutativeRing R}.

  (** * 1. Products over [Fin n] *)

  Definition prod_fin (n : nat) (f : Fin n -> R) : R := @sum_fin R mult one n f.

  Example prod_fin_succ (n : nat) (f : Fin (S n) -> R)
    : prod_fin (S n) f = prod_fin n (fun i => f (inl i)) * f (inr tt) := idpath.

  Lemma prod_fin_ext (n : nat) (f g : Fin n -> R) (h : forall i, f i = g i)
    : prod_fin n f = prod_fin n g.
  Proof. exact (@sum_fin_ext R mult one n f g h). Qed.

  Lemma prod_fin_equiv (n : nat) (e : Fin n <~> Fin n) (f : Fin n -> R)
    : prod_fin n (fun i => f (e i)) = prod_fin n f.
  Proof. exact (@sum_fin_equiv R mult one iscommutativemonoid_mult_iscommutativering n e f). Qed.

  Lemma prod_fin_zero (n : nat) (f : Fin n -> R) (i : Fin n) (z : f i = 0)
    : prod_fin n f = 0.
  Proof.
    induction n as [| n IH]; [destruct i |]. destruct i as [i | []].
    - refine (ap (fun w => w * _) (IH (fun k => f (inl k)) i z) @ ring_mult_0_l _).
    - exact (ap (mult _) z @ ring_mult_0_r _).
  Qed.

  (** The product with the factor at [r] replaced by [1], and the
      product as that factor times it: Combinatorics' [sum_fin_rest] and
      [sum_fin_pick] in the multiplicative monoid. *)
  Definition prod_fin_rest (n : nat) (f : Fin n -> R) (r : Fin n) : R
    := @sum_fin_rest R mult one n f r.

  Lemma prod_fin_pick (n : nat) (f : Fin n -> R) (r : Fin n)
    : prod_fin n f = f r * prod_fin_rest n f r.
  Proof. exact (@sum_fin_pick R mult one iscommutativemonoid_mult_iscommutativering n f r). Qed.

  Lemma prod_fin_rest_ext (n : nat) (f g : Fin n -> R) (r : Fin n)
    (h : forall i, i <> r -> f i = g i) : prod_fin_rest n f r = prod_fin_rest n g r.
  Proof. exact (@sum_fin_rest_ext R mult one n f g r h). Qed.

  Context `{Funext}.

  (** * 2. The sign in a ring *)

  Definition sign_ring {n : nat} (s : perm (Fin n)) : R
    := if sign s then - (1 : R) else 1.

  Example sign_ring_id_3 : sign_ring (perm_id (X := Fin 3)) = 1 := idpath.

  Lemma sign_ring_compose {n : nat} (s t : perm (Fin n))
    : sign_ring (perm_op s t) = sign_ring s * sign_ring t.
  Proof.
    unfold sign_ring. rewrite sign_compose.
    destruct (sign s), (sign t); cbn; cring_paths.
  Qed.

  Lemma sign_ring_swap {n : nat} (a b : Fin n) (q : a <> b) : sign_ring (swap a b) = - (1 : R).
  Proof. unfold sign_ring. rewrite (sign_swap a b q). reflexivity. Qed.

  Lemma sign_id {n : nat} : sign (perm_id (X := Fin n)) = false.
  Proof.
    refine (ap sign (path_perm (f := perm_op perm_id perm_id) (g := perm_id) (fun _ => idpath))^
              @ sign_compose _ _ @ _).
    destruct (sign perm_id); reflexivity.
  Qed.

  Lemma sign_ring_inv {n : nat} (s : perm (Fin n)) : sign_ring (perm_inv s) = sign_ring s.
  Proof.
    unfold sign_ring.
    assert (e : xorb (sign s) (sign (perm_inv s)) = false).
    { refine ((sign_compose _ _)^ @ _ @ sign_id).
      apply ap. apply path_perm. intro x. exact (eisretr s x). }
    destruct (sign s), (sign (perm_inv s)); try reflexivity; elim (true_ne_false e).
  Qed.

  Lemma sign_ring_sq {n : nat} (s : perm (Fin n)) : sign_ring s * sign_ring s = 1.
  Proof.
    unfold sign_ring. destruct (sign s).
    - rewrite ring_neg_mult_l, ring_neg_mult_r, (monoid_unit_l (op := mult)).
      exact (group_inv_inv (op := plus) _).
    - exact (monoid_unit_l (op := mult) _).
  Qed.

End PermSum.
