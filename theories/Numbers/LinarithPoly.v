(** Products distributed over sums, for [linarith]. A term of
    LinearTerm.v expands to a polynomial, a list of monomials of
    Monomial.v with rational coefficients, each monomial sorted, so
    that [x * y] and [y * x] are one monomial and [2 * x * y] twice it.
    In an ordered field the expansion has the term's value
    ([poly_of_sound]) when each inverse in the term is of a constant.
    LinarithPolyCheck.v reads hypotheses over the monomials.

    Original. The expansion is the one of Algebra/CRingNormal.v with
    rational coefficients and no cancelling, which the linear check
    does when it adds coefficients.

    Contents:
    1. Polynomials and the expansion of a term
    2. Soundness
    3. Examples

    Layer: Numbers.
    Dependencies: Monomial, Rationals, RationalsField,
    RationalsOrderedField (for the examples), OfQ, LinearForm,
    LinearTerm, Hierarchy Operations, Notations, Monoid, Ring, Field,
    OrderedRing; Hierarchy List; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import List Operations Notations Lattice Monoid Ring
  Field OrderedRing.
From Quince.Numbers Require Import Monomial Rationals RationalsField RationalsOrderedField OfQ.
From Quince.Numbers Require Import LinearForm LinearTerm.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Polynomials and the expansion of a term *)

(** A sum of monomials, each with its coefficient. *)
Definition Poly : Type := list (Q * list nat).

Definition poly_scale (c : Q) (p : Poly) : Poly := list_map (fun u => (c * fst u, snd u)) p.

Fixpoint poly_mult (p q : Poly) : Poly :=
  match p with
  | nil => nil
  | u :: p' => list_map (fun v => (fst u * fst v, csort_nat (snd u ++ snd v))) q ++ poly_mult p' q
  end.

(** The constant of a polynomial whose monomials are all empty. *)
Fixpoint poly_const (p : Poly) : Q :=
  match p with nil => 0 | u :: p' => fst u + poly_const p' end.

Fixpoint poly_constb (p : Poly) : Bool :=
  match p with
  | nil => true
  | (_, nil) :: p' => poly_constb p'
  | _ :: _ => false
  end.

Fixpoint poly_of (t : LinTerm) : Poly :=
  match t with
  | lin_var n => [(1, [n])]
  | lin_zero => nil
  | lin_one => [(1, nil)]
  | lin_const q => [(q, nil)]
  | lin_add s t => poly_of s ++ poly_of t
  | lin_sub s t => poly_of s ++ poly_scale (neg 1) (poly_of t)
  | lin_neg t => poly_scale (neg 1) (poly_of t)
  | lin_scale q t => poly_scale q (poly_of t)
  | lin_mult s t => poly_mult (poly_of s) (poly_of t)
  | lin_inv t => [(/ poly_const (poly_of t), nil)]
  end.

(** A term expands when each inverse is of a constant. *)
Fixpoint poly_okb (t : LinTerm) : Bool :=
  match t with
  | lin_add s t | lin_sub s t | lin_mult s t => andb (poly_okb s) (poly_okb t)
  | lin_neg t | lin_scale _ t => poly_okb t
  | lin_inv t => andb (poly_okb t) (poly_constb (poly_of t))
  | _ => true
  end.

(** * 2. Soundness *)

Section Soundness.

  Context {F : Type} `{IsOrderedField F}.

  Fixpoint poly_den (env : nat -> F) (p : Poly) : F :=
    match p with
    | nil => 0
    | u :: p' => of_Q (fst u) * mono_den env (snd u) + poly_den env p'
    end.

  Context (env : nat -> F).

  Lemma poly_den_app (p q : Poly) : poly_den env (p ++ q) = poly_den env p + poly_den env q.
  Proof.
    induction p as [| u p IH]; cbn [app poly_den].
    - exact (monoid_unit_l _)^.
    - exact (ap (plus _) IH @ sg_assoc (op := plus) _ _ _).
  Qed.

  Lemma poly_den_scale (c : Q) (p : Poly) : poly_den env (poly_scale c p) = of_Q c * poly_den env p.
  Proof.
    induction p as [| u p IH]; cbn [poly_scale list_map poly_den fst snd].
    - exact (ring_mult_0_r _)^.
    - rewrite (IH : poly_den env (poly_scale c p) = _), of_Q_mult, ring_distr_l.
      exact (ap (fun x => x + _) (sg_assoc (op := mult) _ _ _)^).
  Qed.

  Lemma poly_den_map_mult (u : Q * list nat) (q : Poly)
    : poly_den env (list_map (fun v => (fst u * fst v, csort_nat (snd u ++ snd v))) q)
      = (of_Q (fst u) * mono_den env (snd u)) * poly_den env q.
  Proof.
    induction q as [| v q IH]; cbn [list_map poly_den fst snd].
    - exact (ring_mult_0_r _)^.
    - rewrite IH, of_Q_mult, mono_den_sort, mono_den_app. refine (_ @ (ring_distr_l _ _ _)^).
      exact (ap (fun x => x + _) (cring_mult_interchange _ _ _ _)).
  Qed.

  Lemma poly_den_mult (p q : Poly) : poly_den env (poly_mult p q) = poly_den env p * poly_den env q.
  Proof.
    induction p as [| u p IH]; cbn [poly_mult poly_den].
    - exact (ring_mult_0_l _)^.
    - rewrite poly_den_app, poly_den_map_mult, IH. exact (ring_distr_r _ _ _)^.
  Qed.

  Lemma poly_den_const (p : Poly) (c : poly_constb p = true)
    : poly_den env p = of_Q (poly_const p).
  Proof.
    induction p as [| [q [| i m]] p IH]; cbn in *.
    - exact of_Q_zero^.
    - rewrite (IH c), of_Q_plus. exact (ap (fun x => x + _) (monoid_unit_r (op := mult) _)).
    - exact (Empty_rec (false_ne_true c)).
  Qed.

  Theorem poly_of_sound (t : LinTerm) (ok : poly_okb t = true)
    : poly_den env (poly_of t) = lin_den env t.
  Proof.
    induction t as [n | | | q | s IHs t IHt | s IHs t IHt | t IHt | q t IHt | s IHs t IHt | t IHt];
      cbn [poly_of poly_okb lin_den] in *.
    - cbn. rewrite of_Q_one.
      exact (monoid_unit_r (op := plus) _ @ monoid_unit_l (op := mult) _
             @ monoid_unit_r (op := mult) _).
    - reflexivity.
    - cbn. rewrite of_Q_one. exact (monoid_unit_r (op := plus) _ @ monoid_unit_r (op := mult) _).
    - cbn. exact (monoid_unit_r (op := plus) _ @ monoid_unit_r (op := mult) _).
    - destruct (andb_true _ _ ok) as [os ot]. rewrite poly_den_app, (IHs os), (IHt ot). reflexivity.
    - destruct (andb_true _ _ ok) as [os ot].
      rewrite poly_den_app, poly_den_scale, (IHs os), (IHt ot), of_Q_neg_one_mult. reflexivity.
    - rewrite poly_den_scale, (IHt ok). exact (of_Q_neg_one_mult _).
    - rewrite poly_den_scale, (IHt ok). reflexivity.
    - destruct (andb_true _ _ ok) as [os ot]. rewrite poly_den_mult, (IHs os), (IHt ot). reflexivity.
    - destruct (andb_true _ _ ok) as [ot c]. cbn.
      rewrite of_Q_inv, <- (poly_den_const _ c), (IHt ot).
      exact (monoid_unit_r (op := plus) _ @ monoid_unit_r (op := mult) _).
  Qed.

End Soundness.

(** * 3. Examples *)

(** [(x₀ + x₁) x₀] expands to the monomials [x₀ x₀] and [x₀ x₁], and
    [x₁ x₀] to [x₀ x₁]. *)
Example poly_of_monomials
  : list_map snd (poly_of (lin_mult (lin_add (lin_var 0) (lin_var 1)) (lin_var 0)))
    = ((0 :: 0 :: nil) :: (0 :: 1 :: nil) :: nil)%nat := idpath.

Example poly_of_comm
  : list_map snd (poly_of (lin_mult (lin_var 1) (lin_var 0))) = ((0 :: 1 :: nil) :: nil)%nat
  := idpath.

(** An inverse of a variable does not expand. *)
Example poly_okb_inv : poly_okb (lin_inv (lin_var 0)) = false := idpath.

(** [(x₀ + 1)(x₀ - 1)] in [Q] at the environment n ↦ n + 3 is [8]. *)
Example poly_den_Q
  : Q_eqb (poly_den (fun n => of_nat (S (S (S n))))
             (poly_of (lin_mult (lin_add (lin_var 0) lin_one) (lin_sub (lin_var 0) lin_one))))
      (of_nat 8) = true := idpath.
