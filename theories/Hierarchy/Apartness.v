(** Apartness relations as property classes over [Apart]: irreflexive,
    symmetric and cotransitive mere relations, and tight ones, whose
    carriers are sets. A type with decidable paths has the tight
    apartness x <> y.

    Re-proved from Coq-HoTT Classes.interfaces.abstract_algebra
    ([IsApart]) onto the Quince tower. Differences: tightness is a
    separate class, as in constructive mathematics generally;
    cotransitivity is a field rather than a class of its own; the
    carrier is proved a set under [Funext], not assumed one.

    Contents:
    1. Apartness [IsApart]
    2. Tight apartness [IsTightApart], whose carriers are sets
    3. Decidable paths give a tight apartness (under [Funext])
    4. An example on [Unit]

    Layer: Hierarchy.

    Provenance: Coq-HoTT; module HoTT.Classes.interfaces.abstract_algebra;
    commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 463 upstream lines;
    reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Universes.HSet.
From Quince.Hierarchy Require Import Operations Notations Orders.
Local Open Scope hierarchy_scope.

(** * 1. Apartness *)

Class IsApart (A : Type) `{Apart A} := {
  apart_mere :: forall x y : A, IsHProp (x ≶ y) ;
  apart_irreflexive :: Irreflexive (A := A) apart ;
  apart_symmetric :: Symmetric (A := A) apart ;
  apart_cotransitive : forall x y : A, x ≶ y ->
    forall z : A, merely (sum (x ≶ z) (z ≶ y)) }.

Global Instance ishprop_isapart `{Funext} {A : Type} `{Apart A}
  : IsHProp (IsApart A).
Proof.
  apply hprop_allpath. intros [m i s c] [m' i' s' c'].
  destruct (path_ishprop m m'), (path_ishprop i i'),
    (path_ishprop s s'), (path_ishprop c c').
  reflexivity.
Qed.

Lemma apart_ne {A : Type} `{IsApart A} (x y : A) : x ≶ y -> x <> y.
Proof.
  intros a p. destruct p. exact (irreflexivity x a).
Qed.

(** * 2. Tight apartness *)

Class IsTightApart (A : Type) `{Apart A} := {
  tight_apart_apart :: IsApart A ;
  tight_apart : forall x y : A, ~ (x ≶ y) -> x = y }.

(** The carrier of a tight apartness is a set: paths are equivalent to
    the relation ~ (x ≶ y), which is a proposition given [Funext]. *)
Global Instance ishset_istightapart `{Funext} {A : Type} `{IsTightApart A}
  : IsHSet A.
Proof.
  exact (@ishset_hrel_subpaths A (fun x y => ~ (x ≶ y))
    (fun x => irreflexivity x) _ tight_apart).
Qed.

Global Instance ishprop_istightapart `{Funext} {A : Type} `{Apart A}
  : IsHProp (IsTightApart A).
Proof.
  apply hprop_allpath. intros [a t] [a' t'].
  pose proof (@ishset_istightapart _ A _ (Build_IsTightApart A _ a t)).
  destruct (path_ishprop a a'), (path_ishprop t t').
  reflexivity.
Qed.

(** * 3. Decidable paths give a tight apartness *)

Section DecidablePaths.

  Context `{Funext} {A : Type} `{DecidablePaths A}.

  (** Named instances: [Apart A] is a choice, not an inference. *)
  Definition apart_decidable : Apart A := fun x y => x <> y.

  Definition isapart_decidable : @IsApart A apart_decidable.
  Proof.
    constructor.
    - intros x y. unfold apart, apart_decidable. exact _.
    - intros x p. exact (p idpath).
    - intros x y p q. exact (p q^).
    - intros x y p z.
      destruct (dec (x = z)) as [e | ne].
      + apply tr. right. intro q. exact (p (e @ q)).
      + exact (tr (inl ne)).
  Qed.

  Definition istightapart_decidable : @IsTightApart A apart_decidable.
  Proof.
    constructor.
    - exact isapart_decidable.
    - intros x y nn. destruct (dec (x = y)) as [e | ne].
      + exact e.
      + elim (nn ne).
  Qed.

End DecidablePaths.

Example istightapart_bool `{Funext} : @IsTightApart Bool apart_decidable
  := istightapart_decidable.

(** * 4. An example on [Unit] *)

Section Examples.

  #[local] Instance apart_unit : Apart Unit := fun _ _ => Empty.

  Example istightapart_unit : IsTightApart Unit.
  Proof.
    constructor.
    - constructor.
      + intros x y. exact _.
      + intros x e. exact e.
      + intros x y e. exact e.
      + intros x y e. elim e.
    - intros [] [] _. reflexivity.
  Qed.

End Examples.
