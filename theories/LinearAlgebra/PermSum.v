(** Sums over permutations and products over [Fin n], the tools of the
    Leibniz formula. A product over [Fin n] is a sum in the
    multiplicative monoid of a commutative ring, so it is unchanged by
    reindexing along a permutation; it vanishes with one factor, and it
    is one factor times the product with that factor replaced by [1].
    A sum over a finite type, the library's [fsum], is unchanged by an
    automorphism of the type, and equals its one term when all others
    vanish. The sign of a permutation, read in a ring as [1] or [-1],
    is multiplicative.

    Original over section 9's Sign and section 4's FiniteSum; the
    statement shapes are Mathlib's [Finset.prod_equiv],
    [Finset.sum_eq_single] and [Equiv.Perm.sign_mul].

    Contents:
    1. A decision for every index
    2. Products over [Fin n]
    3. Sums over a finite type
    4. The sign in a ring

    Layer: LinearAlgebra.
    Dependencies: Algebra GroupHom, SymmetricGroup, PairSums, Sign,
    FreeModule, CRingTactic; Combinatorics ListSum, FinSumPermute,
    FiniteSum; Hierarchy Operations, Notations, Monoid, Ring; HoTT
    Basics, Types, Truncations, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Finite.Fin Spaces.Finite.Finite.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Combinatorics Require Import ListSum FinSumPermute FiniteSum.
From Quince.Algebra Require Import GroupHom SymmetricGroup PairSums Sign FreeModule CRingTactic.

Local Open Scope hierarchy_scope.

(** * 1. A decision for every index *)

Definition fin_forall_dec {n : nat} (P : Fin n -> Type) (d : forall i, Decidable (P i))
  : (forall i, P i) + {i : Fin n & ~ P i}.
Proof.
  induction n as [| n IH].
  - left. intros [].
  - destruct (IH (fun i => P (inl i)) (fun i => d (inl i))) as [a | [i r]].
    + destruct (d (inr tt)) as [r | r].
      * left. intros [i | []]; [exact (a i) | exact r].
      * right. exact (inr tt; r).
    + right. exact (inl i; r).
Defined.

Example fin_forall_dec_two
  : match fin_forall_dec (n := 3) (fun i => nat_ltb (fin_to_nat i) 2 = true) (fun i => dec_paths _ _) with
    | inl _ => 0%nat | inr s => fin_to_nat s.1 end = 2%nat
  := idpath.

Section PermSum.

  Context {R : Type} `{IsCommutativeRing R}.

  (** * 2. Products over [Fin n] *)

  #[local] Instance iscommutativemonoid_plus_permsum : IsCommutativeMonoid (A := R) plus zero
    := iscommutativemonoid_isabgroup.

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

  (** The product with the factor at [r] replaced by [1]. *)
  Definition prod_fin_rest (n : nat) (f : Fin n -> R) (r : Fin n) : R
    := prod_fin n (fun i => match dec_paths i r with inl _ => 1 | inr _ => f i end).

  Lemma prod_fin_pick (n : nat) (f : Fin n -> R) (r : Fin n)
    : prod_fin n f = f r * prod_fin_rest n f r.
  Proof.
    unfold prod_fin_rest.
    induction n as [| n IH]; [destruct r |]. destruct r as [r | []].
    - change (prod_fin n (fun k => f (inl k)) * f (inr tt)
              = f (inl r) * (prod_fin n (fun k => match dec_paths (inl k : Fin n.+1) (inl r) with
                                                    inl _ => 1 | inr _ => f (inl k) end)
                             * match dec_paths (inr tt : Fin n.+1) (inl r) with
                               inl _ => 1 | inr _ => f (inr tt) end)).
      destruct (dec_paths (inr tt : Fin n.+1) (inl r)) as [e | _]; [elim (inr_ne_inl _ _ e) |].
      rewrite (IH (fun k => f (inl k)) r).
      refine ((sg_assoc (op := mult) _ _ _)^ @ ap (fun w => f (inl r) * (w * f (inr tt))) _).
      apply prod_fin_ext. intro k.
      destruct (dec_paths (inl k : Fin n.+1) (inl r)) as [e | e];
        destruct (dec_paths k r) as [e' | e']; try reflexivity.
      + elim (e' (path_sum_inl _ e)).
      + elim (e (ap inl e')).
    - change (prod_fin n (fun k => f (inl k)) * f (inr tt)
              = f (inr tt) * (prod_fin n (fun k => match dec_paths (inl k : Fin n.+1) (inr tt) with
                                                     inl _ => 1 | inr _ => f (inl k) end)
                              * match dec_paths (inr tt : Fin n.+1) (inr tt) with
                                inl _ => 1 | inr _ => f (inr tt) end)).
      destruct (dec_paths (inr tt : Fin n.+1) (inr tt)) as [_ | ne]; [| elim (ne idpath)].
      rewrite (prod_fin_ext n (fun k => match dec_paths (inl k : Fin n.+1) (inr tt) with
                                         inl _ => 1 | inr _ => f (inl k) end)
                 (fun k => f (inl k))).
      + exact (cring_mult_comm _ _ @ ap (mult _) (monoid_unit_r (op := mult) _)^).
      + intro k. destruct (dec_paths (inl k : Fin n.+1) (inr tt)) as [e | _]; [elim (inl_ne_inr _ _ e) |].
        reflexivity.
  Qed.

  Lemma prod_fin_rest_ext (n : nat) (f g : Fin n -> R) (r : Fin n)
    (h : forall i, i <> r -> f i = g i) : prod_fin_rest n f r = prod_fin_rest n g r.
  Proof.
    apply prod_fin_ext. intro i. destruct (dec_paths i r) as [_ | ne]; [reflexivity | exact (h i ne)].
  Qed.

  (** * 3. Sums over a finite type *)

  Context `{Funext}.

  Lemma fsum_equiv {X : Type} `{Finite X} (e : X <~> X) (f : X -> R)
    : fsum (fun x => f (e x)) = fsum f.
  Proof.
    pose proof (merely_equiv_fin X) as en. strip_truncations.
    refine (fsum_enum _ (en oE e) _ @ _ @ (fsum_enum _ en f)^).
    unfold sum_along. apply sum_fin_ext. intro k. exact (ap f (eisretr e _)).
  Qed.

  Lemma fsum_single {X : Type} `{Finite X} `{DecidablePaths X} (x0 : X) (f : X -> R)
    (h : forall x, x <> x0 -> f x = 0) : fsum f = f x0.
  Proof.
    pose proof (merely_equiv_fin X) as en. strip_truncations.
    refine (fsum_enum _ en f @ _ @ ap f (eissect en x0)).
    unfold sum_along. apply (sum_fin_single _ (en x0)). intros k q. apply h.
    intro e. apply q. exact ((eisretr en k)^ @ ap en e).
  Qed.

  Lemma fsum_neg {X : Type} `{Finite X} (f : X -> R) : fsum (fun x => - f x) = - fsum f.
  Proof.
    refine ((monoid_unit_r (op := plus) _)^ @ ap (plus _) (group_inv_r (op := plus) (fsum f))^ @ _).
    refine (sg_assoc (op := plus) _ _ _ @ _ @ monoid_unit_l (op := plus) _).
    apply (ap (fun w => w + _)).
    refine ((fsum_plus _ _)^ @ _ @ fsum_zero).
    apply fsum_ext. intro x. exact (group_inv_l (op := plus) _).
  Qed.

  (** * 4. The sign in a ring *)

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

End PermSum.
