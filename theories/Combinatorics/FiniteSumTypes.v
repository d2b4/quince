(** Sums over sums, products and equivalent types, in a commutative
    monoid. The library's [fsum] over a finite type is moved along an
    equivalence of types; over [X + Y] it is the sum of the two parts,
    over [X * Y] an iterated sum, and over a contractible type its one
    term. A sum over [Fin n] is one term plus the sum with that term
    replaced by [0]; in the multiplicative monoid of a commutative ring
    this is the product with one factor picked out.

    Original over FiniteSum; the statement shapes are Mathlib's
    [Fintype.sum_equiv], [Fintype.sum_sum_type], [Fintype.sum_prod_type]
    and [Finset.add_sum_erase]. Moved from LinearAlgebra FunSum and
    PermSum on 2026-10-20, where they were proved over a commutative
    ring.

    [Bool] is finite with two elements, and a sum over it is its two
    terms.

    Contents:
    1. Sums along equivalences, over sums, over products and over [Bool]
    2. One term picked out

    Layer: Combinatorics.
    Dependencies: FiniteSum, ListSum, FiniteTypes; Hierarchy Operations,
    Notations, Monoid, FinSets; HoTT Basics, Types, Truncations.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid.
From Quince.Combinatorics Require Import FiniteTypes ListSum FiniteSum.
Local Open Scope hierarchy_scope.

(** [Bool] is [Unit + Unit], so finite with two elements. Moved from
    Algebra SylowSet on 2026-10-28. *)
Definition equiv_bool_unit_sum : Unit + Unit <~> Bool.
Proof.
  srapply (equiv_adjointify (fun u => match u with inl _ => true | inr _ => false end)
                            (fun b : Bool => if b then inl tt else inr tt)).
  - intros []; reflexivity.
  - intros [[]|[]]; reflexivity.
Defined. (* data: its value is computed with *)

#[global] Instance finite_bool : Finite Bool := finite_equiv' _ equiv_bool_unit_sum _.

Example fcard_bool : fcard Bool = 2%nat := idpath.

Section FiniteSumTypes.

  Context {A : Type} `{Plus A, Zero A} `{!IsCommutativeMonoid (A := A) plus zero}.

  (** * 1. Sums along equivalences, over sums and over products *)

  Lemma fsum_equiv {X Y : Type} {fX : Finite X} {fY : Finite Y} (e : Y <~> X) (f : X -> A)
    : fsum (fun y => f (e y)) = fsum f.
  Proof.
    pose proof (merely_equiv_fin X) as en. strip_truncations.
    refine (fsum_enum _ (en oE e) _ @ _ @ (fsum_enum _ en f)^).
    unfold sum_along. apply sum_fin_ext. intro k. exact (ap f (eisretr e _)).
  Qed.

  Lemma fsum_unit {X : Type} {fX : Finite X} {fXU : Finite (X + Unit)} (f : X + Unit -> A)
    : fsum f = fsum (fun x => f (inl x)) + f (inr tt).
  Proof.
    pose proof (merely_equiv_fin X) as en. strip_truncations.
    refine (fsum_enum (S (fcard X)) (en +E 1) f @ _).
    exact (ap (fun w => w + _) (fsum_enum _ en _)^).
  Qed.

  Lemma fsum_fin_zero {fE : Finite (Fin 0)} (f : Fin 0 -> A) : fsum f = 0.
  Proof. exact (fsum_enum 0 (equiv_idmap _) f). Qed.

  Lemma fsum_sum_fin {X : Type} {fX : Finite X} (k : nat) {fXk : Finite (X + Fin k)}
    (f : X + Fin k -> A) : fsum f = fsum (fun x => f (inl x)) + fsum (fun y => f (inr y)).
  Proof.
    revert fXk f; induction k as [| k IH]; intros fXk f.
    - refine ((fsum_equiv (sum_empty_r X)^-1 f)^ @ _).
      refine ((monoid_unit_r (op := plus) _)^ @ ap (plus _) (fsum_fin_zero _)^).
    - refine ((fsum_equiv (equiv_sum_assoc X (Fin k) Unit) f)^ @ _).
      refine (fsum_unit _ @ _).
      refine (ap (fun w => w + _) (IH _ _) @ _).
      refine ((sg_assoc (op := plus) _ _ _)^ @ ap (plus _) _).
      exact (fsum_unit (fun y => f (inr y)))^.
  Qed.

  Lemma fsum_sum {X Y : Type} {fX : Finite X} {fY : Finite Y} {fXY : Finite (X + Y)}
    (f : X + Y -> A) : fsum f = fsum (fun x => f (inl x)) + fsum (fun y => f (inr y)).
  Proof.
    pose proof (merely_equiv_fin Y) as en. strip_truncations.
    refine ((fsum_equiv (1 +E en^-1) f)^ @ fsum_sum_fin _ _ @ _).
    exact (ap (plus _) (fsum_equiv en^-1 (fun y => f (inr y)))).
  Qed.

  Lemma fsum_prod_fin {Y : Type} {fY : Finite Y} (k : nat) {fkY : Finite (Fin k * Y)}
    (f : Fin k * Y -> A) : fsum f = fsum (fun x => fsum (fun y => f (x, y))).
  Proof.
    revert fkY f; induction k as [| k IH]; intros fkY f.
    - exact ((fsum_equiv (prod_empty_l Y)^-1 f)^ @ fsum_fin_zero _ @ (fsum_fin_zero _)^).
    - refine ((fsum_equiv (sum_distrib_r Y (Fin k) Unit)^-1 f)^ @ fsum_sum _ @ _).
      refine (_ @ (fsum_unit _)^).
      refine (ap011 plus (IH _ _) _).
      exact (fsum_equiv (prod_unit_l Y)^-1 _)^.
  Qed.

  Lemma fsum_prod {X Y : Type} {fX : Finite X} {fY : Finite Y} {fXY : Finite (X * Y)}
    (f : X * Y -> A) : fsum f = fsum (fun x => fsum (fun y => f (x, y))).
  Proof.
    pose proof (merely_equiv_fin X) as en. strip_truncations.
    refine ((fsum_equiv (en^-1 *E 1) f)^ @ fsum_prod_fin _ _ @ _).
    exact (fsum_equiv en^-1 (fun x => fsum (fun y => f (x, y)))).
  Qed.

  Lemma fsum_contr {X : Type} `{Contr X} {fX : Finite X} (f : X -> A) : fsum f = f (center X).
  Proof.
    pose (e := equiv_adjointify (fun _ : X => inr tt : Fin 1) (fun _ => center X)
                 (fun y => match y with inl e => match e with end | inr tt => idpath end)
                 (fun x => path_contr _ x)).
    exact (fsum_enum 1 e f @ monoid_unit_l (op := plus) _).
  Qed.

  Lemma fsum_bool (f : Bool -> A) : fsum f = f true + f false.
  Proof.
    refine ((fsum_equiv equiv_bool_unit_sum f)^ @ fsum_sum _ @ _).
    exact (ap011 plus (fsum_contr _) (fsum_contr _)).
  Qed.

  (** * 2. One term picked out *)

  (** The sum with the term at [r] replaced by [0]. *)
  Definition sum_fin_rest (n : nat) (f : Fin n -> A) (r : Fin n) : A
    := sum_fin n (fun i => match dec_paths i r with inl _ => 0 | inr _ => f i end).

  Lemma sum_fin_rest_ext (n : nat) (f g : Fin n -> A) (r : Fin n)
    (h : forall i, i <> r -> f i = g i) : sum_fin_rest n f r = sum_fin_rest n g r.
  Proof.
    apply sum_fin_ext. intro i. destruct (dec_paths i r) as [_ | ne]; [reflexivity | exact (h i ne)].
  Qed.

  Lemma sum_fin_pick (n : nat) (f : Fin n -> A) (r : Fin n)
    : sum_fin n f = f r + sum_fin_rest n f r.
  Proof.
    unfold sum_fin_rest.
    induction n as [| n IH]; [destruct r |]. destruct r as [r | []].
    - change (sum_fin n (fun k => f (inl k)) + f (inr tt)
              = f (inl r) + (sum_fin n (fun k => match dec_paths (inl k : Fin n.+1) (inl r) with
                                                   inl _ => 0 | inr _ => f (inl k) end)
                             + match dec_paths (inr tt : Fin n.+1) (inl r) with
                               inl _ => 0 | inr _ => f (inr tt) end)).
      destruct (dec_paths (inr tt : Fin n.+1) (inl r)) as [e | _]; [elim (inr_ne_inl _ _ e) |].
      refine (ap (fun w => w + _) (IH (fun k => f (inl k)) r) @ _).
      refine ((sg_assoc (op := plus) _ _ _)^ @ ap (fun w => f (inl r) + (w + f (inr tt))) _).
      apply sum_fin_ext. intro k.
      destruct (dec_paths (inl k : Fin n.+1) (inl r)) as [e | e];
        destruct (dec_paths k r) as [e' | e']; try reflexivity.
      + elim (e' (path_sum_inl _ e)).
      + elim (e (ap inl e')).
    - change (sum_fin n (fun k => f (inl k)) + f (inr tt)
              = f (inr tt) + (sum_fin n (fun k => match dec_paths (inl k : Fin n.+1) (inr tt) with
                                                    inl _ => 0 | inr _ => f (inl k) end)
                              + match dec_paths (inr tt : Fin n.+1) (inr tt) with
                                inl _ => 0 | inr _ => f (inr tt) end)).
      destruct (dec_paths (inr tt : Fin n.+1) (inr tt)) as [_ | ne]; [| elim (ne idpath)].
      refine (commonoid_comm _ _ @ ap (plus _) (_ @ (monoid_unit_r (op := plus) _)^)).
      apply sum_fin_ext. intro k.
      destruct (dec_paths (inl k : Fin n.+1) (inr tt)) as [e | _]; [elim (inl_ne_inr _ _ e) |].
      reflexivity.
  Qed.

End FiniteSumTypes.

Section Examples.

  #[local] Instance plus_bool_example : Plus Bool := andb.
  #[local] Instance zero_bool_example : Zero Bool := true.
  #[local] Instance commonoid_bool_example : IsCommutativeMonoid (A := Bool) plus zero
    := iscommutativemonoid_andb.

  Example sum_fin_rest_bool_example
    : sum_fin_rest 3 (fun k : Fin 3 => match k with inr _ => false | _ => true end) (inr tt) = true
    := idpath.

  Example sum_fin_rest_bool_example' : sum_fin_rest 3 (fun _ : Fin 3 => false) (inr tt) = false
    := idpath.

End Examples.
