(** Finite types: a type is finite when it is merely equivalent to a
    canonical finite set [Fin n]. Being finite is a proposition, since
    canonical finite sets of different cardinalities are not
    equivalent, so the cardinality [fcard X] is well defined.
    Finiteness passes along equivalences, which preserve the
    cardinality; canonical finite sets, the numbers [FinNat n] below
    [n] (Quince's addition), the empty, unit and contractible types,
    decidable propositions, truncations of finite types, path types in
    finite types and successors [X + Unit] are finite.

    Re-proved from Coq-HoTT (commit fd312335), module
    Spaces.Finite.Finite, lines 1–147; the Coq-HoTT contributors. The
    module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md); the proofs are upstream's, over the
    kernel's Basics, Types, Truncations and Spaces.Nat.Core and
    Quince's Hierarchy/Fin and FinEquiv.

    Contents:
    1. Finite types and their cardinality
    2. Equivalences
    3. Simple examples of finite types
    4. Examples

    Layer: Combinatorics.

    Provenance: Coq-HoTT; module HoTT.Spaces.Finite.Finite (lines 1–147:
    Finite to fcard_succ); commit fd312335d7949eb2b29aa33ad8552d5f49018a32;
    122 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Fin FinEquiv FinNat.

Local Open Scope path_scope.
Local Open Scope nat_scope.

(** * 1. Finite types and their cardinality *)

Class Finite (X : Type) :=
  { fcard : nat ;
    merely_equiv_fin : merely (X <~> Fin fcard) }.

Arguments fcard X {_}.
Arguments merely_equiv_fin X {_}.

Definition issig_finite X
  : { n : nat & merely (X <~> Fin n) } <~> Finite X.
Proof.
  issig.
Defined. (* data: an equivalence *)

(** The sigma over cardinalities is not truncated. Being finite is
    still a proposition, because canonical finite sets of different
    cardinalities are not equivalent. *)
Instance ishprop_finite X
  : IsHProp (Finite X).
Proof.
  refine (istrunc_equiv_istrunc _ (issig_finite X)).
  apply ishprop_sigma_disjoint; intros n m Hn Hm.
  strip_truncations.
  exact (nat_eq_fin_equiv n m (Hm oE Hn^-1)).
Qed.

(** * 2. Equivalences *)

Definition finite_equiv X {Y} (e : X -> Y) `{IsEquiv X Y e}
  : Finite X -> Finite Y.
Proof.
  intros ?.
  refine (Build_Finite Y (fcard X) _).
  assert (f := merely_equiv_fin X); strip_truncations.
  apply tr.
  exact (equiv_compose f e^-1).
Defined. (* data: a finite structure, whose cardinality Examples compute *)

Definition finite_equiv' X {Y} (e : X <~> Y)
  : Finite X -> Finite Y
  := finite_equiv X e.

Corollary finite_equiv_equiv X Y
  : (X <~> Y) -> (Finite X <~> Finite Y).
Proof.
  intros ?; apply equiv_iff_hprop; apply finite_equiv';
    [ assumption | symmetry; assumption ].
Defined. (* data: an equivalence *)

Definition fcard_equiv {X Y} (e : X -> Y) `{IsEquiv X Y e}
  `{Finite X} `{Finite Y}
  : fcard X = fcard Y.
Proof.
  transitivity (@fcard Y (finite_equiv X e _)).
  - reflexivity.
  - exact (ap (@fcard Y) (path_ishprop _ _)).
Qed.

Definition fcard_equiv' {X Y} (e : X <~> Y)
  `{Finite X} `{Finite Y}
  : fcard X = fcard Y
  := fcard_equiv e.

(** * 3. Simple examples of finite types *)

Instance finite_fin n : Finite (Fin n)
  := Build_Finite _ n (tr (equiv_idmap _)).

(** The numbers below [n] form a finite type, along
    [equiv_fin_finnat]; Quince's addition, not upstream's. *)
Instance finite_finnat n : Finite (FinNat n)
  := finite_equiv' _ (equiv_fin_finnat n) _.

Instance finite_empty : Finite Empty
  := finite_fin 0.

Instance finite_unit : Finite Unit.
Proof.
  refine (finite_equiv' (Fin 1) _ _); simpl.
  apply sum_empty_l.
Defined. (* data: a finite structure, whose cardinality Examples compute *)

Instance finite_contr X `{Contr X} : Finite X
  := finite_equiv Unit equiv_contr_unit^-1 _.

(** A decidable proposition is equivalent to [Empty] or [Unit]. *)
Definition finite_decidable_hprop X `{IsHProp X} `{Decidable X}
  : Finite X.
Proof.
  destruct (dec X) as [x|nx].
  - apply finite_contr.
    by apply contr_inhabited_hprop.
  - refine (finite_equiv Empty nx^-1 _).
Defined. (* data: a finite structure, whose cardinality Examples compute *)

#[export]
Hint Immediate finite_decidable_hprop : typeclass_instances.

(** The truncation of a finite type is finite. As in
    [decidable_finite_hprop], casing on the cardinality first avoids
    funext. *)
Instance finite_merely X {fX : Finite X}
  : Finite (merely X).
Proof.
  destruct fX as [[|n] e]; refine (finite_decidable_hprop _).
  - right.
    intros x; strip_truncations; exact (e x).
  - left.
    strip_truncations; exact (tr (e^-1 (inr tt))).
Defined. (* data: a finite structure, whose cardinality Examples compute *)

(** Path types in a finite type are finite, without funext, since
    [Finite] is a proposition without it. *)
Instance finite_paths {X} `{Finite X} (x y : X)
  : Finite (x = y).
Proof.
  assert (e := merely_equiv_fin X).
  strip_truncations.
  refine (finite_equiv _ (ap e)^-1 _).
  apply finite_decidable_hprop; exact _.
Defined. (* data: a finite structure, whose cardinality Examples compute *)

Instance finite_succ X `{Finite X} : Finite (X + Unit).
Proof.
  refine (Build_Finite _ (fcard X).+1 _).
  pose proof (merely_equiv_fin X).
  strip_truncations; apply tr.
  refine (_ +E 1); assumption.
Defined. (* data: a finite structure, whose cardinality Examples compute *)

Definition fcard_succ X `{Finite X}
  : fcard (X + Unit) = (fcard X).+1
  := 1.

(** * 4. Examples *)

Example fcard_fin_example : fcard (Fin 3) = 3.
Proof. reflexivity. Qed.

Example fcard_finnat_example : fcard (FinNat 4) = 4.
Proof. reflexivity. Qed.

Example fcard_unit_example : fcard Unit = 1.
Proof. reflexivity. Qed.

Example fcard_succ_example : fcard (Fin 2 + Unit) = 3.
Proof. reflexivity. Qed.

Example fcard_decidable_example
  : @fcard _ (finite_decidable_hprop (1 = 1 :> nat)) = 1.
Proof. reflexivity. Qed.

Example fcard_merely_example : fcard (merely (Fin 2)) = 1.
Proof. reflexivity. Qed.
