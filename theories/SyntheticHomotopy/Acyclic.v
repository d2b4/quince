(** Acyclic types. A type [A] is acyclic when its suspension is
    contractible ([IsAcyclicType]); being acyclic is a proposition. Acyclic
    types are closed under equivalence and retracts, and contractible
    types are acyclic. An acyclic loop space is contractible
    ([contr_isacyclic_loops]): the pointed maps [ΣΩA ->* A] form a
    contractible type, so through the loop-suspension adjunction the
    identity of [ΩA] is the constant pointed map.

    Adapted from agda-unimath (commit 75518656), module
    synthetic-homotopy-theory.acyclic-types ([is-acyclic],
    [is-prop-is-acyclic], [is-acyclic-equiv], [is-acyclic-retract-of],
    [is-acyclic-is-contr], [is-acyclic-unit],
    [is-contr-is-acyclic-loop-space]); Tom de Jong, Egbert Rijke, Fredrik Bakke and the
    agda-unimath contributors. Here the suspension is the kernel's
    [Susp], a retract is a section-retraction pair of maps, and the
    adjunction is SyntheticHomotopy/PointedSusp's
    [loop_susp_adjoint_book].

    Contents:
    1. Acyclic types
    2. Equivalences, retracts and contractible types
    3. Acyclic loop spaces

    Layer: SyntheticHomotopy.

    Provenance: agda-unimath; module synthetic-homotopy-theory.acyclic-types
    (`is-acyclic`, `is-acyclic-equiv`, `is-acyclic-retract-of`,
    `is-acyclic-is-contr`, `is-contr-is-acyclic-loop-space`); commit
    75518656f287c203b41cb7f71df46e02b987a084; 154 upstream lines; adapted.

    License: MIT; adapted from agda-unimath, whose notice is kept
    verbatim in docs/sources/licenses/agda-unimath.md. *)

From HoTT Require Import Basics Types Pointed.Core Pointed.Loops.
From Quince.Hierarchy Require Import Suspension.
From Quince.SyntheticHomotopy Require Import SuspensionFunctor.
From Quince.SyntheticHomotopy Require Import PointedSusp.

Local Open Scope pointed_scope.

(** * 1. Acyclic types *)

(** A type is acyclic when its suspension is contractible. *)
Definition IsAcyclicType (A : Type) : Type := Contr (Susp A).

Definition ishprop_isacyclic `{Funext} (A : Type) : IsHProp (IsAcyclicType A)
  := _.

(** * 2. Equivalences, retracts and contractible types *)

(** A retract of an acyclic type is acyclic: the suspension of the
    retract is a retract of a contractible type. *)
Definition isacyclic_retract {A B : Type} (s : A -> B) (r : B -> A) (h : r o s == idmap)
  : IsAcyclicType B -> IsAcyclicType A.
Proof.
  intro ac; unfold IsAcyclicType in *.
  refine (contr_retract (functor_susp r) (functor_susp s) _).
  intro x.
  exact ((functor_susp_compose s r x)^ @ functor2_susp h x @ functor_susp_idmap x).
Qed.

Definition isacyclic_equiv {A B : Type} (e : A <~> B) : IsAcyclicType B -> IsAcyclicType A
  := isacyclic_retract e e^-1 (eissect e).

Definition isacyclic_equiv' {A B : Type} (e : A <~> B) : IsAcyclicType A -> IsAcyclicType B
  := isacyclic_equiv e^-1.

Definition isacyclic_contr (A : Type) `{Contr A} : IsAcyclicType A := contr_susp A.

Definition isacyclic_unit : IsAcyclicType Unit := isacyclic_contr Unit.

(** The centre of the suspension of [Unit] is its north pole. *)
Example isacyclic_unit_center : center (Susp Unit) (H := isacyclic_unit) = North
  := idpath.

(** * 3. Acyclic loop spaces *)

(** If [ΩA] is acyclic then pointed maps [ΣΩA ->* A] are a
    contractible type; under the loop-suspension adjunction the identity
    and the constant map of [ΩA] agree, so every loop is trivial. *)
Theorem contr_isacyclic_loops `{Funext} (A : pType) (ac : IsAcyclicType (loops A))
  : Contr (loops A).
Proof.
  pose (e := loop_susp_adjoint_book (loops A) A).
  assert (c : Contr (psusp (loops A) ->* A)).
  { refine (contr_equiv' {f : psusp (loops A) -> A & f (point _) = point A}
             (issig_pmap _ _)).
    unfold IsAcyclicType in ac.
    refine (contr_equiv' {a : A & a = point A}
             (equiv_functor_sigma_pb (Q := fun f : psusp (loops A) -> A => f pt = pt)
                (equiv_arrow_from_contr _ A)^-1)). }
  apply (Build_Contr _ (point (loops A))).
  intro p.
  pose (q := ap (fun g : psusp (loops A) ->* A => (e g : loops A ->* loops A) p)
               (path_contr (e^-1 pmap_idmap) (e^-1 pconst))).
  cbn beta in q. rewrite !eisretr in q.
  exact q^.
Qed.
