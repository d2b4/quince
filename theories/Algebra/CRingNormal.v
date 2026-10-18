(** Normal forms of commutative ring expressions. An expression is built
    from numbered variables, zero, one, sums, products and negatives. It
    expands to a list of signed monomials, a monomial being a list of
    variable numbers; normalising sorts each monomial, sorts the terms,
    a negative term before a positive one with the same monomial, and
    cancels each term against an adjacent one with the same monomial
    and the cterm_opposite sign. Two expressions that are equal as
    polynomials have the same normal form. [CRingTactic] proves that
    normalising preserves the denotation in a commutative ring and
    builds the [cring_paths] tactic on it.

    Original. The shape is Rocq Stdlib's [ring] (Ring_polynom,
    rocq-stdlib 9.1.0), whose normal forms are sparse Horner
    polynomials with coefficients; here a normal form is a sorted list
    of signed monomials without coefficients, and nothing is copied.

    Contents:
    1. Expressions, monomials and terms
    2. Sorting and cancelling

    Layer: Algebra.
    Dependencies: HoTT Basics, Types, Spaces.Nat, Spaces.List.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.List.Core.

Local Open Scope list_scope.

(** * 1. Expressions, monomials and terms *)

Inductive cexpr : Type :=
  | cvar (n : nat) | czero | cone
  | cadd (e1 e2 : cexpr) | cmul (e1 e2 : cexpr) | cneg (e : cexpr).

Definition cterm : Type := prod Bool (list nat).

Definition sign_mul (s1 s2 : Bool) : Bool := if s1 then s2 else negb s2.

Definition term_mul (t u : cterm) : cterm := (sign_mul (fst t) (fst u), snd t ++ snd u).

Fixpoint poly_mul (p q : list cterm) : list cterm :=
  match p with nil => nil | t :: p => list_map (term_mul t) q ++ poly_mul p q end.

Definition poly_neg (p : list cterm) : list cterm := list_map (fun t => (negb (fst t), snd t)) p.

Fixpoint to_poly (e : cexpr) : list cterm :=
  match e with
  | cvar n => [(true, [n])]
  | czero => nil
  | cone => [(true, nil)]
  | cadd e1 e2 => to_poly e1 ++ to_poly e2
  | cmul e1 e2 => poly_mul (to_poly e1) (to_poly e2)
  | cneg e => poly_neg (to_poly e)
  end.

Example to_poly_square
  : to_poly (cmul (cadd (cvar 0) cone) (cvar 1)) = [(true, [0, 1]), (true, [1])]%nat := idpath.

(** * 2. Sorting and cancelling *)

Fixpoint cnat_leb (i j : nat) : Bool :=
  match i, j with O, _ => true | S _, O => false | S i, S j => cnat_leb i j end.

Fixpoint cnat_eqb (i j : nat) : Bool :=
  match i, j with O, O => true | S i, S j => cnat_eqb i j | _, _ => false end.

Fixpoint mono_eqb (m1 m2 : list nat) : Bool :=
  match m1, m2 with
  | nil, nil => true
  | i :: m1, j :: m2 => if cnat_eqb i j then mono_eqb m1 m2 else false
  | _, _ => false
  end.

Fixpoint mono_leb (m1 m2 : list nat) : Bool :=
  match m1, m2 with
  | nil, _ => true
  | _ :: _, nil => false
  | i :: m1, j :: m2 => if cnat_eqb i j then mono_leb m1 m2 else cnat_leb i j
  end.

Fixpoint cinsert_nat (i : nat) (m : list nat) : list nat :=
  match m with nil => [i] | j :: m' => if cnat_leb i j then i :: m else j :: cinsert_nat i m' end.

Fixpoint csort_nat (m : list nat) : list nat :=
  match m with nil => nil | i :: m => cinsert_nat i (csort_nat m) end.

(** Terms are ordered by monomial, a negative term before a positive. *)
Definition term_leb (t u : cterm) : Bool
  := if mono_eqb (snd t) (snd u) then (if fst t then fst u else true) else mono_leb (snd t) (snd u).

Fixpoint insert_term (t : cterm) (p : list cterm) : list cterm :=
  match p with nil => [t] | u :: p' => if term_leb t u then t :: p else u :: insert_term t p' end.

Fixpoint sort_terms (p : list cterm) : list cterm :=
  match p with nil => nil | t :: p => insert_term t (sort_terms p) end.

Definition cterm_opposite (t u : cterm) : Bool
  := if mono_eqb (snd t) (snd u) then (if fst t then negb (fst u) else fst u) else false.

Fixpoint ccancel (p : list cterm) : list cterm :=
  match p with
  | nil => nil
  | t :: p' => match ccancel p' with
               | nil => [t]
               | u :: r => if cterm_opposite t u then r else t :: u :: r
               end
  end.

Definition cnormalize (e : cexpr) : list cterm
  := ccancel (sort_terms (list_map (fun t => (fst t, csort_nat (snd t))) (to_poly e))).

Example normalize_cancel : cnormalize (cadd (cvar 0) (cneg (cvar 0))) = nil := idpath.

Lemma cnat_eqb_eq (i j : nat) : cnat_eqb i j = true -> i = j.
Proof.
  revert j. induction i as [| i IH]; intros [| j] p; try reflexivity; try discriminate.
  exact (ap S (IH j p)).
Qed.

Lemma mono_eqb_eq (m1 m2 : list nat) : mono_eqb m1 m2 = true -> m1 = m2.
Proof.
  revert m2. induction m1 as [| i m1 IH]; intros [| j m2] p; try reflexivity; try discriminate.
  cbn in p. remember (cnat_eqb i j) as b eqn:q; destruct b; [| discriminate].
  exact (ap011 cons (cnat_eqb_eq i j q) (IH m2 p)).
Qed.
