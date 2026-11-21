(** The Baer sum makes the pointed type of short exact sequences
    [pabses B A], based at the split sequence, an H-space. Since a
    pointed homotopy into an H-space is determined by its underlying
    homotopy, the pointed sequences are a bifunctor
    [wild_op AbGroup -> AbGroup -> pType]: pulling back and pushing out
    commute as pointed maps.

    Re-proved from Coq-HoTT Algebra.AbSES.BaerSum ([ishspace_abses],
    [is0bifunctor_abses], [is1bifunctor_abses]). Coq-HoTT's [AbSES]
    is Quince's [AbSESPathData.pabses]; its [IsHSpace] is Quince's
    [HSpace.IsHSpace], and [hspace_phomotopy_from_homotopy] is
    [HSpaceHomotopy]'s. The unpointed bifunctor and the functors in
    each variable are in [Algebra.AbSESBifunctor]; this file is in
    SyntheticHomotopy because H-spaces are.

    Contents:
    1. The H-space of short exact sequences
    2. The pointed bifunctor

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Algebra.AbSES.BaerSum (`ishspace_abses`,
    `is0bifunctor_abses`, `is1bifunctor_abses`); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 23 upstream lines; adapted.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations AlgebraStructures.
From Quince.Categories Require Import WildOpposite WildPType WildBifunctor.
From Quince.Algebra Require Import AbGroupWild AbSES AbSESPathData AbSESBaerSum AbSESBifunctor.
From Quince.SyntheticHomotopy Require Import HSpace HSpaceHomotopy.

Local Open Scope wild_scope.

(** * 1. The H-space of short exact sequences *)

Global Instance ishspace_abses `{Univalence} (B A : AbGroup) : IsHSpace (pabses B A).
Proof.
  snapply Build_IsHSpace.
  - exact abses_baer_sum.
  - exact baer_sum_unit_l.
  - exact baer_sum_unit_r.
Defined. (* data: the H-space's operation is the Baer sum, computed with *)

Example ishspace_abses_op `{Univalence} {B A : AbGroup} (E F : AbSES B A)
  : @mult _ (hspace_op (IsHSpace := ishspace_abses B A)) E F = abses_baer_sum E F
  := idpath.

(** * 2. The pointed bifunctor *)

Global Instance is0bifunctor_pabses `{Univalence}
  : Is0Bifunctor (pabses : wild_op AbGroup -> AbGroup -> pType)
  := @Build_Is0Bifunctor'' _ _ _ _ _ _ _ pabses (fun B => is0functor_pabses01 B)
       (fun A => is0functor_pabses10 A).

Global Instance is1bifunctor_pabses `{Univalence}
  : Is1Bifunctor (pabses : wild_op AbGroup -> AbGroup -> pType).
Proof.
  snapply Build_Is1Bifunctor''.
  - exact (fun B => is1functor_pabses01 B).
  - exact (fun A => is1functor_pabses10 A).
  - intros B B' g A A' f.
    snapply hspace_phomotopy_from_homotopy.
    1: exact (ishspace_abses B' A').
    intro E; cbn.
    exact (abses_pushout_pullback_reorder E f.1 g.1).
Defined. (* data: the bifunctor's interchange cells, computed with *)
