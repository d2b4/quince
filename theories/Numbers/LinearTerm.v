(** Linear terms: a reified syntax of expressions in numbered
    variables with the numerals 0 and 1, rational constants, rational
    scalars and products, its denotation in an ordered field,
    normalisation to a linear form computed in Gallina, the test
    [lin_linearb] that every product has a constant factor, and
    soundness: a linear term and its normal form denote the same
    element under every environment. The numerals and products make
    the denotation of a reified expression the expression itself, up
    to conversion, which Linarith.v uses.

    Original. The shape is Rocq Stdlib micromega/RingMicromega and
    EnvRing (rocq-stdlib 9.1.0): a syntax ([PExpr]) normalised to
    coefficient lists ([Pol]) with a soundness lemma ([norm_aux_spec]);
    here a product of two variables is not linear, and the forms are
    LinearForm.v's.

    Contents:
    1. Terms and their denotation
    2. Normalisation; linearity
    3. Soundness
    4. Examples

    Layer: Numbers.
    Dependencies: Int, Rationals, RationalsRing, RationalsField, OfQ,
    LinearForm, RationalsOrder and RationalsOrderedField (for the
    examples), Hierarchy Operations, Notations, Orders, Monoid, Ring,
    Field, OrderedRing, OrderedField, HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring Field.
From Quince.Hierarchy Require Import OrderedRing OrderedField.
From Quince.Numbers Require Import Int Rationals RationalsRing RationalsField OfQ.
From Quince.Numbers Require Import RationalsOrder RationalsOrderedField LinearForm.
Local Open Scope hierarchy_scope.

(** * 1. Terms *)

Inductive LinTerm :=
  | lin_var (n : nat)
  | lin_zero
  | lin_one
  | lin_const (q : Q)
  | lin_add (s t : LinTerm)
  | lin_sub (s t : LinTerm)
  | lin_neg (t : LinTerm)
  | lin_scale (q : Q) (t : LinTerm)
  | lin_mult (s t : LinTerm)
  | lin_inv (t : LinTerm).

Section Denotation.

  Context {F : Type} `{IsOrderedField F}.

  Fixpoint lin_den (env : nat -> F) (t : LinTerm) : F :=
    match t with
    | lin_var n => env n
    | lin_zero => 0
    | lin_one => 1
    | lin_const q => of_Q q
    | lin_add s t => lin_den env s + lin_den env t
    | lin_sub s t => lin_den env s - lin_den env t
    | lin_neg t => - lin_den env t
    | lin_scale q t => of_Q q * lin_den env t
    | lin_mult s t => lin_den env s * lin_den env t
    | lin_inv t => / lin_den env t
    end.

End Denotation.

(** * 2. Normalisation *)

Fixpoint lin_normalise (t : LinTerm) : LinForm :=
  match t with
  | lin_var n => lf_var n
  | lin_zero => lf_constant 0
  | lin_one => lf_constant 1
  | lin_const q => lf_constant q
  | lin_add s t => lf_add (lin_normalise s) (lin_normalise t)
  | lin_sub s t => lf_add (lin_normalise s) (lf_scale (neg 1) (lin_normalise t))
  | lin_neg t => lf_scale (neg 1) (lin_normalise t)
  | lin_scale q t => lf_scale q (lin_normalise t)
  | lin_mult s t => lf_mult (lin_normalise s) (lin_normalise t)
  | lin_inv t => lf_constant (/ lf_const (lin_normalise t))
  end.

(** A term is linear when each product has a factor whose normal form
    is a constant. *)
Fixpoint lin_linearb (t : LinTerm) : Bool :=
  match t with
  | lin_add s t | lin_sub s t => andb (lin_linearb s) (lin_linearb t)
  | lin_neg t | lin_scale _ t => lin_linearb t
  | lin_mult s t =>
      andb (andb (lin_linearb s) (lin_linearb t))
        (orb (coefs_zerob (lf_coefs (lin_normalise s)))
             (coefs_zerob (lf_coefs (lin_normalise t))))
  | lin_inv t => andb (lin_linearb t) (coefs_zerob (lf_coefs (lin_normalise t)))
  | _ => true
  end.

(** * 3. Soundness *)

Section Soundness.

  Context {F : Type} `{IsOrderedField F}.

  Local Lemma of_Q_neg_one_mult (x : F) : of_Q (neg 1) * x = - x.
  Proof.
    rewrite of_Q_neg, of_Q_one, ring_neg_mult_l.
    exact (ap neg (monoid_unit_l (op := mult) x)).
  Qed.

  Theorem lin_normalise_sound (env : nat -> F) (t : LinTerm) (l : lin_linearb t = true)
    : lf_den env (lin_normalise t) = lin_den env t.
  Proof.
    induction t as [n | | | q | s IHs t IHt | s IHs t IHt | t IHt | q t IHt | s IHs t IHt | t IHt];
      cbn in *.
    - exact (lf_den_var env n).
    - exact (lf_den_constant env zero @ of_Q_zero).
    - exact (lf_den_constant env one @ of_Q_one).
    - exact (lf_den_constant env q).
    - destruct (andb_true _ _ l) as [ls lt].
      rewrite lf_den_add, (IHs ls), (IHt lt). reflexivity.
    - destruct (andb_true _ _ l) as [ls lt].
      rewrite lf_den_add, lf_den_scale, (IHs ls), (IHt lt), of_Q_neg_one_mult. reflexivity.
    - rewrite lf_den_scale, (IHt l). exact (of_Q_neg_one_mult _).
    - rewrite lf_den_scale, (IHt l). reflexivity.
    - destruct (andb_true _ _ l) as [lst z]. destruct (andb_true _ _ lst) as [ls lt].
      rewrite (lf_den_mult env _ _ z), (IHs ls), (IHt lt). reflexivity.
    - destruct (andb_true _ _ l) as [lt z].
      rewrite lf_den_constant, of_Q_inv, <- (lf_den_of_zerob env _ z), (IHt lt). reflexivity.
  Qed.

End Soundness.

(** * 4. Examples *)

(** [x0 - (x1 + x0)] in [Q] at the environment n ↦ n is [- 1]. *)
Example lin_den_Q
  : Q_eqb (lin_den (fun n => of_nat n) (lin_sub (lin_var 0) (lin_add (lin_var 1) (lin_var 0))))
      (neg 1) = true := idpath.

Example lin_normalise_Q
  : Q_eqb (lf_den (fun n => of_nat n)
             (lin_normalise (lin_sub (lin_var 0) (lin_add (lin_var 1) (lin_var 0)))))
      (neg 1) = true := idpath.

(** A scaled variable normalises to its coefficient in place. *)
Example lin_normalise_scale_var
  : lin_normalise (lin_scale (frac 2 1 tt) (lin_var 1))
    = lf_scale (frac 2 1 tt) (lf_var 1) := idpath.
