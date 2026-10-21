(** Linear forms with rational coefficients: a constant and a list of
    coefficients, the i-th for the i-th variable; their sum, scaling,
    constants and variables, computed in Gallina over [Q]; and the
    denotation of a form in an ordered field under an environment of
    values for the variables, through [of_Q], with its laws; and the
    product of two forms when one is a constant.

    Original. The shape is Rocq Stdlib micromega/RingMicromega and
    EnvRing (rocq-stdlib 9.1.0), whose polynomials are over a general
    coefficient ring; here they are linear and over [Q], and the
    denotation is into any ordered field.

    Contents:
    1. Coefficient lists and linear forms; constant forms and products
    2. Ring identities in a commutative ring
    3. The denotation and its laws
    4. Examples

    Layer: Numbers.
    Dependencies: Int, Rationals, RationalsRing, RationalsField, OfQ,
    RationalsOrder and RationalsOrderedField (for the examples),
    Hierarchy Operations, Notations, Orders, Monoid, Ring, Field,
    OrderedRing, OrderedField, HoTT Basics, Types, Spaces.List.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.List.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring Field.
From Quince.Hierarchy Require Import OrderedRing OrderedField.
From Quince.Numbers Require Import Int Rationals RationalsRing RationalsField OfQ.
From Quince.Numbers Require Import RationalsOrder RationalsOrderedField.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Coefficient lists and linear forms *)

(** Pointwise sum; a missing coefficient is zero. *)
Fixpoint coefs_add (xs ys : list Q) : list Q :=
  match xs, ys with
  | nil, _ => ys
  | _, nil => xs
  | x :: xs', y :: ys' => (x + y) :: coefs_add xs' ys'
  end.

Fixpoint coefs_scale (c : Q) (xs : list Q) : list Q :=
  match xs with
  | nil => nil
  | x :: xs' => (c * x) :: coefs_scale c xs'
  end.

(** The coefficients of the n-th variable. *)
Fixpoint coefs_var (n : nat) : list Q :=
  match n with
  | O => [1]
  | S n => 0 :: coefs_var n
  end.

Record LinForm := Build_LinForm { lf_const : Q ; lf_coefs : list Q }.

Definition lf_add (f g : LinForm) : LinForm
  := Build_LinForm (lf_const f + lf_const g) (coefs_add (lf_coefs f) (lf_coefs g)).

Definition lf_scale (c : Q) (f : LinForm) : LinForm
  := Build_LinForm (c * lf_const f) (coefs_scale c (lf_coefs f)).

Definition lf_constant (q : Q) : LinForm := Build_LinForm q nil.

Definition lf_var (n : nat) : LinForm := Build_LinForm 0 (coefs_var n).

(** Whether every coefficient is zero, so that the form is a constant. *)
Fixpoint coefs_zerob (cs : list Q) : Bool :=
  match cs with
  | nil => true
  | c :: cs' => andb (Q_eqb c 0) (coefs_zerob cs')
  end.

(** The product of two forms one of which is a constant; it is the
    product only under that condition, [lf_den_mult]. *)
Definition lf_mult (f g : LinForm) : LinForm
  := if coefs_zerob (lf_coefs f) then lf_scale (lf_const f) g
     else lf_scale (lf_const g) f.

Lemma andb_true (a b : Bool) (e : andb a b = true) : (a = true) * (b = true).
Proof.
  destruct a, b; try exact (idpath, idpath);
    exact (Empty_rec (false_ne_true e)).
Qed.

(** * 2. Ring identities *)

(** The identities the laws below need, each a chain of the ring's
    laws. They were [dec_ring] calls until 2026-10-21; registering the
    ring's theory needs a monomorphic section, whose fixed universe
    reached every field [linarith] was used over. *)
Section RingIdentities.

  Context {F : Type} `{IsCommutativeRing F}.

  Lemma lf_pair_identity (a b c d : F) : (a + b) + (c + d) = (a + c) + (b + d).
  Proof.
    refine ((sg_assoc (op := plus) _ _ _)^ @ ap (plus a) _ @ sg_assoc (op := plus) _ _ _).
    exact (sg_assoc (op := plus) _ _ _ @ ap (fun u => u + d) (abgroup_comm (op := plus) b c)
           @ (sg_assoc (op := plus) _ _ _)^).
  Qed.

  Lemma lf_add_identity (a b e c d : F)
    : (a + b) * e + (c + d) = (a * e + c) + (b * e + d).
  Proof. exact (ap (fun u => u + (c + d)) (ring_distr_r _ _ _) @ lf_pair_identity _ _ _ _). Qed.

  Lemma lf_scale_identity (a b e d : F) : (a * b) * e + a * d = a * (b * e + d).
  Proof.
    exact (ap (fun u => u + a * d) (sg_assoc (op := mult) _ _ _)^ @ (ring_distr_l _ _ _)^).
  Qed.

  Lemma lf_one_identity (e : F) : 1 * e + 0 = e.
  Proof. exact (monoid_unit_r (op := plus) _ @ monoid_unit_l (op := mult) _). Qed.

  Lemma lf_zero_identity (e d : F) : 0 * e + d = d.
  Proof. exact (ap (fun u => u + d) (ring_mult_0_l e) @ monoid_unit_l (op := plus) _). Qed.

End RingIdentities.

(** * 3. The denotation *)

Section Denotation.

  Context {F : Type} `{IsOrderedField F}.

  #[local] Instance decidablepaths_F : DecidablePaths F := ordered_field_decidable_paths.

  (** The i-th coefficient multiplies the i-th value of the
      environment; the tail is read in the shifted environment. *)
  Fixpoint coefs_den (env : nat -> F) (cs : list Q) : F :=
    match cs with
    | nil => 0
    | c :: cs' => of_Q c * env O + coefs_den (fun n => env (S n)) cs'
    end.

  Definition lf_den (env : nat -> F) (f : LinForm) : F
    := of_Q (lf_const f) + coefs_den env (lf_coefs f).

  Lemma coefs_den_add (env : nat -> F) (xs ys : list Q)
    : coefs_den env (coefs_add xs ys) = coefs_den env xs + coefs_den env ys.
  Proof.
    revert env ys. induction xs as [| x xs IH]; intros env [| y ys]; cbn.
    - exact (monoid_unit_l (op := plus) 0)^.
    - exact (monoid_unit_l (op := plus) _)^.
    - exact (monoid_unit_r (op := plus) _)^.
    - rewrite of_Q_plus, IH. exact (lf_add_identity _ _ _ _ _).
  Qed.

  Lemma coefs_den_scale (env : nat -> F) (c : Q) (xs : list Q)
    : coefs_den env (coefs_scale c xs) = of_Q c * coefs_den env xs.
  Proof.
    revert env. induction xs as [| x xs IH]; intro env; cbn.
    - exact (ring_mult_0_r _)^.
    - rewrite of_Q_mult, IH. exact (lf_scale_identity _ _ _ _).
  Qed.

  Lemma coefs_den_var (env : nat -> F) (n : nat) : coefs_den env (coefs_var n) = env n.
  Proof.
    revert env. induction n as [| n IH]; intro env; cbn.
    - rewrite of_Q_one. exact (lf_one_identity _).
    - rewrite of_Q_zero, IH. exact (lf_zero_identity _ _).
  Qed.

  Lemma lf_den_add (env : nat -> F) (f g : LinForm)
    : lf_den env (lf_add f g) = lf_den env f + lf_den env g.
  Proof.
    unfold lf_den, lf_add; cbn [lf_const lf_coefs].
    rewrite of_Q_plus, coefs_den_add. exact (lf_pair_identity _ _ _ _).
  Qed.

  Lemma lf_den_scale (env : nat -> F) (c : Q) (f : LinForm)
    : lf_den env (lf_scale c f) = of_Q c * lf_den env f.
  Proof.
    unfold lf_den, lf_scale; cbn [lf_const lf_coefs].
    rewrite of_Q_mult, coefs_den_scale. exact (ring_distr_l _ _ _)^.
  Qed.

  Lemma lf_den_constant (env : nat -> F) (q : Q) : lf_den env (lf_constant q) = of_Q q.
  Proof. exact (monoid_unit_r (op := plus) _). Qed.

  Lemma lf_den_var (env : nat -> F) (n : nat) : lf_den env (lf_var n) = env n.
  Proof.
    unfold lf_den, lf_var; cbn [lf_const lf_coefs].
    rewrite of_Q_zero, coefs_den_var. exact (monoid_unit_l (op := plus) _).
  Qed.

  Lemma coefs_den_zero (env : nat -> F) (cs : list Q) (z : coefs_zerob cs = true)
    : coefs_den env cs = 0.
  Proof.
    revert env. induction cs as [| c cs IH]; intro env; cbn in *.
    - reflexivity.
    - destruct (andb_true _ _ z) as [e z'].
      rewrite (Q_paths_of_eqb c 0 e), of_Q_zero, ring_mult_0_l, (IH z').
      exact (monoid_unit_l (op := plus) 0).
  Qed.

  Lemma lf_den_of_zerob (env : nat -> F) (f : LinForm) (z : coefs_zerob (lf_coefs f) = true)
    : lf_den env f = of_Q (lf_const f).
  Proof.
    unfold lf_den. rewrite (coefs_den_zero env _ z). exact (monoid_unit_r (op := plus) _).
  Qed.

  Lemma lf_den_mult (env : nat -> F) (f g : LinForm)
    (z : orb (coefs_zerob (lf_coefs f)) (coefs_zerob (lf_coefs g)) = true)
    : lf_den env (lf_mult f g) = lf_den env f * lf_den env g.
  Proof.
    unfold lf_mult. revert z.
    refine (match coefs_zerob (lf_coefs f) as b
              return coefs_zerob (lf_coefs f) = b ->
                     orb b _ = true -> lf_den env (if b then _ else _) = _
            with true => fun zf _ => _ | false => fun _ zg => _ end idpath).
    - rewrite lf_den_scale, (lf_den_of_zerob env f zf). reflexivity.
    - rewrite lf_den_scale, (lf_den_of_zerob env g zg). exact (cring_mult_comm _ _).
  Qed.

End Denotation.

(** * 4. Examples *)

Example coefs_var_two : coefs_var 2 = [0, 0, 1] := idpath.

Example lf_coefs_add_vars
  : lf_coefs (lf_add (lf_var 0) (lf_scale (frac 2 1 tt) (lf_var 1)))
    = [1 + frac 2 1 tt * 0, frac 2 1 tt * 1] := idpath.

(** In [Q] with the i-th variable worth i, [x1 + 2 x0 + 3] is 4. *)
Example lf_den_Q
  : Q_eqb (lf_den (fun n => of_nat n)
             (lf_add (lf_add (lf_var 1) (lf_scale (frac 2 1 tt) (lf_var 0)))
                (lf_constant (frac 3 1 tt))))
      (frac 4 1 tt) = true := idpath.
