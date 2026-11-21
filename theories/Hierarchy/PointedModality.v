(** Reflective subuniverses and pointed types. For a reflective
    subuniverse [O], the reflection [O X] of a pointed type is pointed
    by the unit at the base point, and the unit is a pointed map
    [pto O X]. A pointed map into an [O]-local pointed type extends
    along it as a pointed map, the pointed universal property; the
    reflection is functorial on pointed maps, pointed-naturally in the
    unit, and sends equivalences, and maps it inverts, to pointed
    equivalences.

    Re-proved from Coq-HoTT (commit fd312335), module Pointed.pModality;
    the Coq-HoTT contributors. The module is outside the closed core of
    Coq-HoTT (docs/standards/kernel.md), loaded by the kernel and not
    importable.

    Contents:
    1. The pointed unit
    2. The pointed universal property
    3. Pointed functoriality
    4. Examples

    Layer: Hierarchy.

    Provenance: Coq-HoTT; module HoTT.Pointed.pModality; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 62 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core.
From HoTT Require Import Modalities.ReflectiveSubuniverse.

Local Open Scope pointed_scope.

(** * 1. The pointed unit *)

#[export] Instance ispointed_O `{O : ReflectiveSubuniverse} (X : Type)
  `{IsPointed X} : IsPointed (O X) := to O _ (point X).

Definition pto (O : ReflectiveSubuniverse@{u}) (X : pType@{u})
  : X ->* [O X, _]
  := Build_pMap (to O X) idpath.

(** When [X] is already [O]-local, [pto] is an equivalence. *)
Definition pequiv_pto `{O : ReflectiveSubuniverse} {X : pType} `{In O X}
  : X <~>* [O X, _] := Build_pEquiv (pto O X) _.

(** * 2. The pointed universal property *)

(** [O_rec] of a pointed map is a pointed map. *)
Definition pO_rec `{O : ReflectiveSubuniverse} {X Y : pType}
  `{In O Y} (f : X ->* Y) : [O X, _] ->* Y
  := Build_pMap (O_rec f) (O_rec_beta _ _ @ point_eq f).

Definition pO_rec_beta `{O : ReflectiveSubuniverse} {X Y : pType}
  `{In O Y} (f : X ->* Y)
  : pO_rec f o* pto O X ==* f.
Proof.
  srapply Build_pHomotopy.
  1: napply O_rec_beta.
  cbn.
  apply moveL_pV.
  exact (concat_1p _)^.
Defined. (* data: a pointed homotopy, pto_O_natural *)

(** Precomposition with [pto] is a pointed equivalence of pointed
    mapping types. *)
Definition pequiv_o_pto_O `{Funext}
  (O : ReflectiveSubuniverse) (P Q : pType) `{In O Q}
  : ([O P, _] ->** Q) <~>* (P ->** Q).
Proof.
  snapply Build_pEquiv.
  (** Upstream: the underlying map is given first so that it unfolds
      at once to precomposition. *)
  - exact (Build_pMap (fun f => f o* pto O P) 1).
  (** An equivalence with definitionally the same underlying map. *)
  - transparent assert (e : (([O P, _] ->* Q) <~> (P ->* Q))).
    + refine (issig_pmap P Q oE _ oE (issig_pmap [O P, _] Q)^-1%equiv).
      snapply equiv_functor_sigma'.
      * rapply equiv_o_to_O.
      * intro f; cbn.
        (** Upstream: [reflexivity] works here, but then the underlying
            map would not agree definitionally with precomposition by
            [pto], since pointed composition inserts a reflexivity
            path. *)
        apply (equiv_concat_l 1).
    + exact (equiv_isequiv e).
Defined. (* data: the equivalence *)

(** * 3. Pointed functoriality *)

Definition O_pfunctor `(O : ReflectiveSubuniverse) {X Y : pType}
  (f : X ->* Y) : [O X, _] ->* [O Y, _]
  := pO_rec (pto O Y o* f).

(** [O_pfunctor O f] is an equivalence whenever [f] is. *)
Definition equiv_O_pfunctor `(O : ReflectiveSubuniverse) {X Y : pType}
  (f : X ->* Y) `{IsEquiv _ _ f} : [O X, _] <~>* [O Y, _]
  := Build_pEquiv (O_pfunctor O f) _.

Definition pto_O_natural `(O : ReflectiveSubuniverse) {X Y : pType}
  (f : X ->* Y) : O_pfunctor O f o* pto O X ==* pto O Y o* f.
Proof.
  napply pO_rec_beta.
Defined. (* data: a pointed homotopy *)

Definition pequiv_O_inverts `(O : ReflectiveSubuniverse) {X Y : pType}
  (f : X ->* Y) `{O_inverts O f}
  : [O X, _] <~>* [O Y, _]
  := Build_pEquiv (O_pfunctor O f) _.

(** * 4. Examples *)

(** The reflection is pointed by the unit at the base point, and [pto]
    is the unit with the trivial pointing path. *)
Example ispointed_O_point `{O : ReflectiveSubuniverse} (X : pType)
  : point [O X, _] = to O X (point X) := idpath.

Example pto_apply (O : ReflectiveSubuniverse) (X : pType) (x : X)
  : pto O X x = to O X x := idpath.

Example point_eq_pto (O : ReflectiveSubuniverse) (X : pType)
  : point_eq (pto O X) = idpath := idpath.

(** [pO_rec f] is [O_rec f] on underlying maps. *)
Example pO_rec_apply `{O : ReflectiveSubuniverse} {X Y : pType} `{In O Y}
  (f : X ->* Y) (x : O X)
  : pO_rec f x = O_rec f x := idpath.

(** [pequiv_o_pto_O] is precomposition with [pto]. *)
Example pequiv_o_pto_O_apply `{Funext} (O : ReflectiveSubuniverse)
  (P Q : pType) `{In O Q} (f : [O P, _] ->* Q)
  : pequiv_o_pto_O O P Q f = f o* pto O P := idpath.
