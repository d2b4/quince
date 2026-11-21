(** H-spaces. A (non-coherent) H-space is a pointed type [X] with a
    binary operation, Hierarchy/Operations' [Mult], for which the base
    point is a left and a right unit ([IsHSpace]). Translation by the
    base point is an equivalence on either side, and translation by any
    point [x] is a pointed map [X ->* [X, x]] ([pmap_hspace_left_op]).
    In a connected H-space every translation is an equivalence
    ([isequiv_hspace_left_op]). A homogeneous structure, a pointed
    equivalence [X <~>* [X, a]] for each [a], gives an H-space
    ([ishspace_homogeneous]), and a left-invertible H-space is
    homogeneous ([ishomogeneous_hspace]).

    Adapted from Coq-HoTT (commit fd312335), module Homotopy.HSpace.Core
    (lines 1-116); the Coq-HoTT contributors. The module is outside the
    closed core of Coq-HoTT (docs/standards/kernel.md), so it is
    re-proved here, with upstream's proofs. Upstream's operation class
    [SgOp] and unit-law classes [LeftIdentity], [RightIdentity] (from
    Coq-HoTT's Classes, above the kernel line) are Quince's [Mult] and
    the fields [hspace_left_identity], [hspace_right_identity];
    upstream's sections [(x *.)] and [(.* x)] are [mult x] and
    [fun y => y * x]. Upstream's instance [hspace_mon_unit] is not
    ported: Quince has no class of units alone. Upstream's
    [IsHomogeneous] is [IsHomogeneousType], since
    Combinatorics/Ramsey has an [IsHomogeneous].

    Contents:
    1. H-spaces and translations
    2. Connected H-spaces
    3. Homogeneous types

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.HSpace.Core (lines 1–116:
    IsHSpace, issig_ishspace, translations, pmap_hspace_left_op,
    pequiv_hspace_left_op, connected H-spaces, IsHomogeneous,
    ishspace_homogeneous, ishomogeneous_hspace); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 91 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core Pointed.pEquiv
  Truncations.Core Truncations.Connectedness.
From Quince.Hierarchy Require Import Operations Notations.

Local Open Scope pointed_scope.
Local Open Scope path_scope.
Local Open Scope hierarchy_scope.

(** * 1. H-spaces and translations *)

Class IsHSpace (X : pType) := {
  hspace_op :: Mult X ;
  hspace_left_identity : forall x : X, pt * x = x ;
  hspace_right_identity : forall x : X, x * pt = x }.

Arguments hspace_left_identity {X _} x.
Arguments hspace_right_identity {X _} x.

Definition issig_ishspace {X : pType}
  : { mu : X -> X -> X & prod (forall x, mu pt x = x) (forall x, mu x pt = x) }
      <~> IsHSpace X := ltac:(make_equiv).

(** Left and right multiplication by the base point is always an
    equivalence. *)
Global Instance isequiv_hspace_left_op_pt {X : pType} `{IsHSpace X}
  : IsEquiv (mult (point X)).
Proof.
  apply (isequiv_homotopic idmap); intro x.
  exact (hspace_left_identity x)^.
Defined. (* data: an equivalence, computed with *)

Global Instance isequiv_hspace_right_op_pt {X : pType} `{IsHSpace X}
  : IsEquiv (fun x : X => x * pt).
Proof.
  apply (isequiv_homotopic idmap); intro x.
  exact (hspace_right_identity x)^.
Defined. (* data: an equivalence, computed with *)

Definition equiv_hspace_left_op {X : pType} `{IsHSpace X}
  (x : X) `{IsEquiv _ _ (mult x)} : X <~> X
  := Build_Equiv _ _ (mult x) _.

Definition equiv_hspace_right_op {X : pType} `{IsHSpace X}
  (x : X) `{IsEquiv _ _ (fun y : X => y * x)} : X <~> X
  := Build_Equiv _ _ (fun y : X => y * x) _.

(** Any element of an H-space defines a pointed self-map by left
    multiplication, in the following sense. *)
Definition pmap_hspace_left_op {X : pType} `{IsHSpace X} (x : X)
  : X ->* [X, x] := Build_pMap (mult x) (hspace_right_identity x).

(** We make [mult x] into a pointed equivalence (when possible). In
    particular, this makes [mult pt] into a pointed self-equivalence.
    We could have also used the left identity to make [mult pt] into a
    pointed self-equivalence, and then we would get a map that's equal
    to the identity as a pointed map; but without coherence (see
    HSpaceCoherent) this is not necessarily the case for this map. *)
Definition pequiv_hspace_left_op {X : pType} `{IsHSpace X}
  (x : X) `{IsEquiv _ _ (mult x)} : X <~>* [X, x]
  := Build_pEquiv' (equiv_hspace_left_op x) (hspace_right_identity x).

(** * 2. Connected H-spaces *)

(** For connected H-spaces, left and right multiplication by an element
    is an equivalence. This is because left and right multiplication by
    the base point is one, and being an equivalence is a proposition. *)
Global Instance isequiv_hspace_left_op `{Univalence} {A : pType}
  `{IsHSpace A} `{IsConnected 0%trunc A}
  : forall (a : A), IsEquiv (mult a).
Proof.
  napply conn_point_elim; exact _.
Defined. (* data: an equivalence, computed with *)

Global Instance isequiv_hspace_right_op `{Univalence} {A : pType}
  `{IsHSpace A} `{IsConnected 0%trunc A}
  : forall (a : A), IsEquiv (fun x : A => x * a).
Proof.
  napply conn_point_elim; exact _.
Defined. (* data: an equivalence, computed with *)

(** * 3. Homogeneous types *)

(** A homogeneous structure on a pointed type [A] gives, for any point
    [a : A], a self-equivalence of [A] sending the base point to [a].
    (This is the same data as a left-invertible right-unital binary
    operation.) *)
Class IsHomogeneousType (A : pType)
  := ishomogeneous : forall a, A <~>* [A, a].

(** Any homogeneous structure can be modified so that the base point is
    mapped to the pointed identity map. *)
Definition homogeneous_pt_id {A : pType} `{IsHomogeneousType A}
  : forall a, A <~>* [A, a]
  := fun a => ishomogeneous a o*E (ishomogeneous (point A))^-1*.

Definition homogeneous_pt_id_beta {A : pType} `{IsHomogeneousType A}
  : homogeneous_pt_id (point A) ==* pequiv_pmap_idmap
  := peisretr _.

Definition homogeneous_pt_id_beta' `{Funext} {A : pType} `{IsHomogeneousType A}
  : homogeneous_pt_id (point A) = pequiv_pmap_idmap
  := ltac:(apply path_pequiv, peisretr).

(** This modified structure makes any homogeneous type into a
    (left-invertible) H-space. *)
Definition ishspace_homogeneous {A : pType} `{IsHomogeneousType A}
  : IsHSpace A.
Proof.
  snapply Build_IsHSpace.
  - exact (fun a b => homogeneous_pt_id a b).
  - intro a; cbn.
    apply eisretr.
  - intro a. exact (point_eq (homogeneous_pt_id a)).
Defined. (* computes: the Example below reduces through it *)

(** Left-invertible H-spaces are homogeneous, giving a logical
    equivalence between left-invertible H-spaces and homogeneous
    types. *)
Global Instance ishomogeneous_hspace {A : pType} `{IsHSpace A}
  `{forall a, IsEquiv (mult a)}
  : IsHomogeneousType A
  := (fun a => pequiv_hspace_left_op a).

(** * Examples *)

Example pmap_hspace_left_op_apply {X : pType} `{IsHSpace X} (x y : X)
  : pmap_hspace_left_op x y = x * y
  := idpath.

Example ishspace_homogeneous_mult {A : pType} `{IsHomogeneousType A} (a b : A)
  : @mult A (@hspace_op A ishspace_homogeneous) a b = homogeneous_pt_id a b
  := idpath.

Example ishomogeneous_hspace_apply {A : pType} `{IsHSpace A}
  `{forall a, IsEquiv (mult a)} (a b : A)
  : @ishomogeneous A ishomogeneous_hspace a b = a * b
  := idpath.
