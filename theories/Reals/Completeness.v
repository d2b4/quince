(** Completeness of the real numbers: every predicate [E : R -> HProp]
    that is merely bounded above and merely inhabited has a least upper
    bound. Until 2026-11-18 this file declared [completeness] as the
    tenth axiom of [R]; since the switch of the foundation gap "The
    Dedekind cuts as the reals" (concept map) it is a theorem at the
    cuts, under [ExcludedMiddle] and [Univalence] as instance arguments:
    the least upper bound of [cuts_model] (Numbers/CutsModel). From
    2026-11-18 to 2026-11-19 it was section 4 of Reals/Dedekind, which
    this file re-exported (known defect S2-21). It re-exports
    Reals/Axioms. The axiomatic version is at commit 4a036699
    ([git show 4a036699:theories/Reals/Completeness.v]).

    Original over Numbers/CutsModel; nothing is ported.

    Layer: Reals.

    Provenance: original.

    License: MIT (this repository's LICENSE). *)


From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations CompleteField LtOrEqOrderedRing.
From Quince.Numbers Require Import CutsModel.
From Quince.Reals Require Export Axioms.
Local Open Scope hierarchy_scope.

(** Every constant of this file is monomorphic, as the axioms of
    Reals/Axioms were. A universe parameter of an operation would be
    fixed by a section [Context] over [R] above [Set], where a lemma
    proved with the structure asks for [Set]. *)
Local Unset Universe Polymorphism.

(** * Completeness *)

(** The predicates of Hierarchy/CompleteField, at [R]. *)
Notation is_upper_bound := (@is_upper_bound_pred R R_le).

Notation is_lub := (@is_lub_pred R R_le).

(** [bound] and [completeness] are universe polymorphic, as the axiom and
    the definition of Reals/Completeness were: monomorphic, they fixed the
    universe of every predicate given to them at one global level, and
    two statements that reached it by different routes, such as
    Measure/ContinuousDense's [tent_near] and [step_dense_lp], could not
    be used together. *)
#[universes(polymorphic)]
Definition bound (E : R -> HProp) : Type := merely {m : R & is_upper_bound E m}.

(** Completeness, an axiom of Reals/Completeness until 2026-11-18, a
    theorem here: the least upper bound of [cuts_model]. Opaque, so that the universes of its
    proof stay private: transparent, it took more than 300. *)
#[universes(polymorphic)]
Lemma completeness `{ExcludedMiddle} `{Univalence}
  : forall E : R -> HProp, bound E -> merely {x : R & E x} -> {m : R & is_lub E m}.
Proof.
  exact (transport (fun L : R -> R -> Type =>
                  forall E : R -> HProp,
                  merely {m : R & @is_upper_bound_pred R (@lt_or_eq R L) E m}
                  -> merely {x : R & E x} -> {m : R & @is_lub_pred R (@lt_or_eq R L) E m})
       path_Rlt (complete_field_lub (IsCompleteField := reals_complete cuts_model))).
Qed.

(** The predicate of being [0], and its least upper bound. *)
Definition is_zero `{Univalence} (x : R) : HProp := Build_HProp (x = 0).

Example is_lub_is_zero `{Univalence} : is_lub is_zero 0.
Proof.
  split.
  - intros x p. exact (inr p).
  - intros b Hb. exact (Hb 0 idpath).
Qed.
