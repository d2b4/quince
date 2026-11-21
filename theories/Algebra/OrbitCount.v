(** Counting the orbits of a finite group acting on a finite set. The
    orbit relation is decidable, since [g · x = y] is decided for each
    of the finitely many [g]. A point is fixed when every [g] fixes it;
    the fixed points are the solitary points of the orbit relation, so
    the set has as many points as it has fixed points plus the sizes of
    its orbits of more than one point. Each orbit's size divides the
    order of the group, by the orbit-stabiliser theorem.

    Original. The statement shapes are Mathlib's
    [MulAction.card_eq_sum_card_group_div_card_stabilizer]
    (GroupTheory.GroupAction.CardCommute) and
    [MulAction.mem_fixedPoints_iff_card_orbit_eq_one]
    (GroupTheory.GroupAction.Basic); nothing is copied. Differences:
    the count [fcard_orbits] splits off the fixed points and sums the
    sizes of the other orbits, where Mathlib sums [|G| / |Stab ω|] over
    every orbit, a form not stated here; [solitary_iff_fixed] says a
    point is fixed when its orbit has no other point, where Mathlib's
    lemma says when its orbit has cardinality [1]; and sections 1 to 3
    assume [Univalence], which Mathlib does not. Classes are counted by
    Combinatorics/ClassCount.

    Contents:
    1. The orbit relation, decided
    2. Fixed points
    3. Counting

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient
  Spaces.Nat.Core.
From Quince.Combinatorics Require Import FiniteTypes NatDivision.
From Quince.Hierarchy Require Import Operations Notations Monoid AlgebraStructures.
From Quince.Combinatorics Require Import ClassCount.
From Quince.Algebra Require Import Subgroup GroupAction OrbitStabiliser.

Local Open Scope nat_scope.

(** The orbit relation is a family of propositions, found by instance
    search however the action is written. *)
Global Instance is_mere_relation_orbit {A X : Type} (act : A -> X -> X)
  : is_mere_relation X (orbit act) := fun x y => _.

Section OrbitCount.
  Context `{Univalence} {A X : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
    `{!IsGroup op e inv} (act : A -> X -> X) `{!IsAction op e act} `{Finite A} `{Finite X}.

  (** * 1. The orbit relation, decided *)

  Global Instance decidable_orbit (x y : X) : Decidable (orbit act x y)
    := decidable_merely_finite _.

  Local Notation R := (orbit act).

  (** The number of points in an orbit. *)
  Definition orbit_card (z : Quotient R) : nat := class_card R z.

  Lemma orbit_card_class (x : X) : orbit_card (class_of R x) = fcard (orbit_carrier act x).
  Proof. exact (fcard_equiv' equiv_idmap). Qed.

  Global Instance finite_stabiliser (x : X) : Finite (subgroup_carrier (stabiliser act x)).
  Proof. unfold subgroup_carrier, stabiliser. exact _. Defined. (* data: an instance *)

  (** The size of an orbit divides the order of the group. *)
  Theorem orbit_card_divides (x : X) : (orbit_card (class_of R x) | fcard A).
  Proof.
    exists (fcard (subgroup_carrier (stabiliser act x))).
    refine (_ @ (orbit_stabiliser_card act x)^).
    refine (nat_mul_comm _ _ @ ap (fun n => n * _) _).
    exact (fcard_equiv' equiv_idmap).
  Qed.

  (** * 2. Fixed points *)

  Definition fixed (x : X) : Type := forall g, act g x = x.

  Global Instance ishprop_fixed (x : X) : IsHProp (fixed x) := _.

  Lemma solitary_iff_fixed (x : X) : solitary R x <-> fixed x.
  Proof.
    split.
    - intros s g. exact (s _ (orbit_act act g x))^.
    - intros f y r. strip_truncations. destruct r as [g p]. exact ((f g)^ @ p).
  Qed.

  Definition equiv_solitary_fixed : {x : X & solitary R x} <~> {x : X & fixed x}
    := equiv_functor_sigma_id (fun x => equiv_iff_hprop_uncurried (solitary_iff_fixed x)).

  Global Instance finite_fixed : Finite {x : X & fixed x}
    := finite_equiv' _ equiv_solitary_fixed _.

  (** * 3. Counting *)

  (** The set has its fixed points and its orbits of more than one point. *)
  Theorem fcard_orbits
    : fcard X = fcard {x : X & fixed x}
                + finadd (fun u : {z : Quotient R & orbit_card z <> 1} => orbit_card u.1).
  Proof.
    refine (fcard_classes R @ ap (fun n => n + _) _).
    exact (fcard_equiv' equiv_solitary_fixed).
  Qed.
End OrbitCount.

(** Under [xorb], [true] lies in the orbit of [false]. *)
Example orbit_bool : orbit (fun a b : Bool => xorb a b) false true := tr (true; idpath).
