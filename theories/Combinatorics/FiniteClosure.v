(** Finite types are closed under binary sums, binary products,
    dependent function types and automorphism types, with cardinalities
    the sum, the product, the power and the factorial. Each closure is
    proved by induction on the cardinality, and the cardinality follows
    from the same recurrence; [fcard] still computes, as the examples
    check.

    Re-proved from Coq-HoTT (commit fd312335), module
    Spaces.Finite.Finite, lines 233–391; the Coq-HoTT contributors.
    The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md); the proofs are upstream's, over the
    kernel's Basics, Types, Truncations and Spaces.Nat.Core and
    Quince's Hierarchy/Fin, FinEquiv and Combinatorics/Factorial,
    FiniteType.

    Contents:
    1. Binary sums
    2. Binary products
    3. Function types
    4. Automorphism types
    5. Examples

    Layer: Combinatorics.

    Provenance: Coq-HoTT; module HoTT.Spaces.Finite.Finite (lines 233–391:
    finite_sum to fcard_aut); commit fd312335d7949eb2b29aa33ad8552d5f49018a32;
    140 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Fin FinEquiv.
From Quince.Combinatorics Require Import Factorial FiniteType.

Local Open Scope path_scope.
Local Open Scope nat_scope.

(** * 1. Binary sums *)

Instance finite_sum X Y `{Finite X} `{Finite Y}
  : Finite (X + Y).
Proof.
  assert (e := merely_equiv_fin Y).
  strip_truncations.
  refine (finite_equiv _ (functor_sum idmap e^-1) _).
  generalize (fcard Y); intros n.
  induction n as [|n IH].
  - exact (finite_equiv _ (sum_empty_r X)^-1 _).
  - exact (finite_equiv _ (equiv_sum_assoc X _ Unit) _).
Defined. (* data: a finite structure, whose cardinality Examples compute *)

Definition fcard_sum X Y `{Finite X} `{Finite Y}
  : fcard (X + Y) = (fcard X + fcard Y).
Proof.
  refine (_ @ nat_add_comm _ _).
  assert (e := merely_equiv_fin Y).
  strip_truncations.
  refine (fcard_equiv' (1 +E e) @ _).
  refine (_ @ ap (fun y => (y + fcard X)) (fcard_equiv e^-1)).
  generalize (fcard Y); intros n.
  induction n as [|n IH].
  - exact (fcard_equiv (sum_empty_r X)^-1).
  - refine (fcard_equiv (equiv_sum_assoc _ _ _)^-1 @ _).
    exact (ap S IH).
Qed.

(** * 2. Binary products *)

Instance finite_prod X Y `{Finite X} `{Finite Y}
  : Finite (X * Y).
Proof.
  assert (e := merely_equiv_fin Y).
  strip_truncations.
  refine (finite_equiv _ (functor_prod idmap e^-1) _).
  generalize (fcard Y); intros n.
  induction n as [|n IH].
  - refine (finite_equiv _ (prod_empty_r X)^-1 _).
  - refine (finite_equiv _ (sum_distrib_l X _ Unit)^-1 (finite_sum _ _)).
    refine (finite_equiv _ (prod_unit_r X)^-1 _).
Defined. (* data: a finite structure, whose cardinality Examples compute *)

Definition fcard_prod X Y `{Finite X} `{Finite Y}
  : fcard (X * Y) = fcard X * fcard Y.
Proof.
  assert (e := merely_equiv_fin X).
  strip_truncations.
  refine (fcard_equiv' (e *E 1) @ _).
  refine (_ @ ap (fun x => x * fcard Y) (fcard_equiv e^-1)).
  generalize (fcard X); intros n.
  induction n as [|n IH].
  - refine (fcard_equiv (prod_empty_l Y)).
  - refine (fcard_equiv (sum_distrib_r Y (Fin n) Unit) @ _).
    refine (fcard_sum _ _ @ _).
    simpl.
    refine (_ @ nat_add_comm _ _).
    refine (ap011 nat_add _ _).
    + exact IH.
    + apply fcard_equiv', prod_unit_l.
Qed.

(** * 3. Function types *)

Instance finite_forall `{Funext} {X} (Y : X -> Type)
  `{Finite X} `{forall x, Finite (Y x)}
  : Finite (forall x:X, Y x).
Proof.
  assert (e := merely_equiv_fin X).
  strip_truncations.
  simple refine (finite_equiv' _
    (equiv_functor_forall' (P := fun x => Y (e^-1 x)) e _) _); try exact _.
  { intros x; refine (equiv_transport _ (eissect e x)). }
  set (Y' := Y o e^-1); change (Finite (forall x, Y' x)).
  assert (forall x, Finite (Y' x)) by exact _; clearbody Y'; clear e.
  generalize dependent (fcard X); intros n Y' ?.
  induction n as [|n IH].
  - exact _.
  - refine (finite_equiv _ (equiv_sum_ind Y') _).
    apply finite_prod.
    + apply IH; exact _.
    + refine (finite_equiv _ (@Unit_ind (fun u => Y' (inr u))) _).
      refine (isequiv_unit_ind (Y' o inr)).
Defined. (* data: a finite structure, whose cardinality Examples compute *)

#[local] Hint Extern 4 => progress (cbv beta iota) : typeclass_instances.

Definition fcard_arrow `{Funext} X Y `{Finite X} `{Finite Y}
  : fcard (X -> Y) = nat_pow (fcard Y) (fcard X).
Proof.
  assert (e := merely_equiv_fin X).
  strip_truncations.
  refine (fcard_equiv (functor_arrow e idmap)^-1 @ _).
  refine (_ @ ap (fun x => nat_pow (fcard Y) x) (fcard_equiv e)).
  generalize (fcard X); intros n.
  induction n as [|n IH].
  - reflexivity.
  - refine (fcard_equiv (equiv_sum_ind (fun (_:Fin n.+1) => Y))^-1 @ _).
    refine (fcard_prod _ _ @ _).
    lhs napply nat_mul_comm.
    apply (ap011 nat_mul).
    + refine (fcard_equiv (@Unit_ind (fun (_:Unit) => Y))^-1).
    + assumption.
Qed.

(** * 4. Automorphism types *)

(** The symmetric groups. *)
Instance finite_aut `{Funext} X `{Finite X}
  : Finite (X <~> X).
Proof.
  assert (e := merely_equiv_fin X).
  strip_truncations.
  refine (finite_equiv _
    (equiv_functor_equiv e^-1 e^-1) _).
  generalize (fcard X); intros n.
  induction n as [|n IH].
  - exact _.
  - refine (finite_equiv _ (equiv_fin_equiv n n) _).
Defined. (* data: a finite structure, whose cardinality Examples compute *)

Definition fcard_aut `{Funext} X `{Finite X}
  : fcard (X <~> X) = factorial (fcard X).
Proof.
  assert (e := merely_equiv_fin X).
  strip_truncations.
  refine (fcard_equiv
    (equiv_functor_equiv e^-1 e^-1)^-1 @ _).
  generalize (fcard X); intros n.
  induction n as [|n IH].
  - reflexivity.
  - refine (fcard_equiv (equiv_fin_equiv n n)^-1 @ _).
    refine (fcard_prod _ _ @ _).
    apply ap011.
    + reflexivity.
    + assumption.
Qed.

(** * 5. Examples *)

Example fcard_sum_example : fcard (Fin 3 + Fin 4) = 7.
Proof. reflexivity. Qed.

Example fcard_prod_example : fcard (Fin 3 * Fin 4) = 12.
Proof. reflexivity. Qed.

Example fcard_arrow_example `{Funext} : fcard (Fin 3 -> Fin 4) = 64.
Proof. reflexivity. Qed.

Example fcard_aut_example `{Funext} : fcard (Fin 4 <~> Fin 4) = 24.
Proof. reflexivity. Qed.
