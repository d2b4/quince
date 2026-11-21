(** Wedges of families of pointed types. [FamilyWedge I X] is the
    pushout of [I -> sig X], [i |-> (i; pt)], and [I -> pUnit]: the
    summands [X i] with their base points identified. The index type
    need not be pointed, and the empty wedge is the unit type. Each
    summand includes into it ([fwedge_in']), a family of pointed maps
    out of the summands extends to it ([fwedge_rec]), and so it is the
    coproduct of the family in pointed types ([hasallcoproducts_ptype]).
    Over an index type with decidable paths, it includes into the
    product of the family ([fwedge_incl]).

    Adapted from Coq-HoTT (commit fd312335), module Homotopy.Wedge
    (lines 203-275); the Coq-HoTT contributors. The module is outside
    the closed core of Coq-HoTT (docs/standards/kernel.md), so it is
    re-proved here, with upstream's definitions and proofs, onto
    Categories' wild categories and [WildPType]'s instances for pointed
    types.

    Contents:
    1. The wedge of a family and its recursion principle
    2. The wedge of a family as a coproduct

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.Wedge (lines 203–275:
    FamilyWedge, fwedge_in', fwedge_in, fwedge_rec, hasallcoproducts_ptype,
    fwedge_incl); commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 67 upstream
    lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Colimits.Pushout Pointed.Core.
From Quince.Categories Require Import WildProducts
  WildCoproducts WildPType WildPTypeEquiv.

Local Open Scope pointed_scope.

(** * 1. The wedge of a family and its recursion principle *)

(** Note that the index type is not necessarily pointed. An empty wedge is the unit type which is the zero object in the category of pointed types. *)
Definition FamilyWedge (I : Type) (X : I -> pType) : pType.
Proof.
  snapply Build_pType.
  - srefine (Pushout (A := I) (B := sig X) (C := pUnit) _ _).
    + exact (fun i => (i; pt)).
    + exact (fun _ => pt).
  - apply pushr.
    exact pt.
Defined. (* data: a pointed type, a map or a homotopy, computed with *)

Example FamilyWedge_point (I : Type) (X : I -> pType)
  : point (FamilyWedge I X) = pushr (point pUnit)
  := idpath.

Definition fwedge_in' (I : Type) (X : I -> pType)
  : forall i, X i ->* FamilyWedge I X
  := fun i => Build_pMap (fun x => pushl (i; x)) (pglue i).

(** We have an inclusion map [pushl : sig X -> FamilyWedge X].  When [I] is pointed, so is [sig X], and then this inclusion map is pointed. *)
Definition fwedge_in (I : pType) (X : I -> pType)
  : psigma (pointed_fam X) ->* FamilyWedge I X
  := Build_pMap pushl (pglue pt).

(** Recursion principle for the wedge of an indexed family of pointed types. *)
Definition fwedge_rec (I : Type) (X : I -> pType) (Z : pType)
  (f : forall i, X i ->* Z)
  : FamilyWedge I X ->* Z.
Proof.
  snapply Build_pMap.
  - snapply Pushout_rec.
    + exact (sig_rec f).
    + exact pconst.
    + intros i.
      exact (point_eq (f i)).
  - exact idpath.
Defined. (* data: a pointed type, a map or a homotopy, computed with *)

Example fwedge_rec_in (I : Type) (X : I -> pType) (Z : pType)
  (f : forall i, X i ->* Z) (i : I) (x : X i)
  : fwedge_rec I X Z f (fwedge_in' I X i x) = f i x
  := idpath.

(** * 2. The wedge of a family as a coproduct *)

Global Instance hasallcoproducts_ptype : HasAllCoproducts pType.
Proof.
  intros I X.
  snapply Build_Coproduct.
  - exact (FamilyWedge I X).
  - exact (fwedge_in' I X).
  - exact (fwedge_rec I X).
  - intros Z f i.
    snapply Build_pHomotopy.
    1: reflexivity.
    simpl.
    apply moveL_pV.
    apply equiv_1p_q1.
    symmetry.
    exact (Pushout_rec_beta_pglue Z _ (unit_name pt) (fun i => point_eq (f i)) _).
  - intros Z f g h.
    snapply Build_pHomotopy.
    + snapply Pushout_ind.
      * intros [i x].
        napply h.
      * intros [].
        exact (point_eq _ @ (point_eq _)^).
      * intros i; cbn.
        transport_paths FlFr.
        lhs napply concat_p_pp.
        apply moveR_pV.
        rhs napply concat_pp_p.
        apply moveL_pM.
        symmetry.
        exact (dpoint_eq (h i)).
    + reflexivity.
Defined. (* data: a pointed type, a map or a homotopy, computed with *)

(** Wedge inclusions into the product can be defined if the indexing type has decidable paths. This is because we need to choose which factor a given wedge summand should land in. *)
Definition fwedge_incl `{Funext} (I : Type) `(DecidablePaths I) (X : I -> pType)
  : FamilyWedge I X ->* pproduct X
  := cat_coprod_prod X.

Example fwedge_incl_in `{Funext} (X : Bool -> pType) (x : X true)
  : fwedge_incl Bool _ X (fwedge_in' Bool X true x) false = point (X false)
  := idpath.
