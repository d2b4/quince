(** The pinch map of a suspension. [psusp_pinch X] sends the suspension
    of [X] to the wedge of two copies of itself, each meridian [merid x]
    to the loop [merid x @ (merid pt)^] in the first summand followed
    by the same loop in the second. Following it by either projection
    of the wedge is the identity ([wedge_pr1_psusp_pinch],
    [wedge_pr2_psusp_pinch]).

    Adapted from Coq-HoTT (commit fd312335), module Homotopy.Wedge
    (lines 277-387); the Coq-HoTT contributors. The module is outside
    the closed core of Coq-HoTT (docs/standards/kernel.md), so it is
    re-proved here, with upstream's proofs. Upstream's [psusp X] and
    [loop_susp_unit X x] (from [Pointed/pSusp], outside the core and
    not imported) are local notations here for [[Susp X, North]] and
    [merid x @ (merid pt)^].

    Contents:
    1. The pinch map
    2. The projections of the pinch map

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.Wedge (lines 277–387:
    psusp_pinch, psusp_pinch_beta_merid, wedge_pr1_psusp_pinch,
    wedge_pr2_psusp_pinch); commit fd312335d7949eb2b29aa33ad8552d5f49018a32;
    104 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Colimits.Pushout Pointed.Core.
From Quince.Hierarchy Require Import Suspension.
From Quince.SyntheticHomotopy Require Import Wedge.

Local Open Scope pointed_scope.

(** Upstream's pointed suspension and its unit, as notations. *)
Local Notation psusp X := ([Susp X, North] : pType).
Local Notation loop_susp_unit X x
  := (merid x @ (merid pt)^ : North = North :> psusp X).

(** * 1. The pinch map *)

(** Given a suspension, there is a natural map from the suspension to the wedge of the suspension with itself. This is known as the pinch map.

This is the image to keep in mind:
<<
                                    *
                                   /|\
                                  / | \
    Susp X                       /  |  \
                                /   |   \
       *                       * merid(x)*
      /|\                       \   |   /
     / | \                       \  |  /
    /  |  \                       \ | /
   /   |   \      Pinch            \|/
  * merid(x)*   ---------->         *
   \   |   /                       /|\
    \  |  /                       / | \
     \ | /                       /  |  \
      \|/                       /   |   \
       *                       * merid(x)*
                                \   |   /
                                 \  |  /
                                  \ | /
                                   \|/
                                    *
>>

Note that this is only a conceptual picture as we aren't working with "reduced suspensions". This means we have to track back along [merid pt] making this map a little trickier to imagine. *)

(** The pinch map for a suspension. *)
Definition psusp_pinch (X : pType) : psusp X ->* psusp X \/ psusp X.
Proof.
  refine (Build_pMap (Susp_rec pt pt _) idpath).
  intros x.
  refine (ap wedge_inl _ @ wglue @ ap wedge_inr _ @ wglue^).
  1,2: exact (loop_susp_unit X x).
Defined. (* data: a map, a homotopy or a path, computed with *)

Example psusp_pinch_south (X : pType)
  : psusp_pinch X South = pushl North
  := idpath.

(** It should compute when [ap]ed on a merid. *)
Definition psusp_pinch_beta_merid {X : pType} (x : X)
  : ap (psusp_pinch X) (merid x)
    = ap wedge_inl (loop_susp_unit X x) @ wglue
    @ ap wedge_inr (loop_susp_unit X x) @ wglue^.
Proof.
  rapply Susp_rec_beta_merid.
Defined. (* data: a map, a homotopy or a path, computed with *)

(** Doing wedge projections on the pinch map gives the identity. *)
(** * 2. The projections of the pinch map *)

Definition wedge_pr1_psusp_pinch {X}
  : wedge_pr1 o* psusp_pinch X ==* @pmap_idmap (psusp X).
Proof.
  snapply Build_pHomotopy.
  - snapply Susp_ind_FlFr.
    + reflexivity.
    + exact (merid pt).
    + intros x.
      rhs napply concat_1p.
      rhs napply ap_idmap.
      apply moveR_pM.
      change (?t = _) with (t = loop_susp_unit X x).
      lhs napply (ap_compose (psusp_pinch X)).
      lhs napply (ap _ (psusp_pinch_beta_merid x)).
      lhs napply ap_pV.
      apply moveR_pV.
      rhs napply (whiskerL _ (wedge_rec_beta_wglue _ _)).
      lhs napply ap_pp.
      lhs napply (ap (fun x => _ @ x)).
      { lhs_V napply ap_compose.
        apply ap_const. }
      lhs napply concat_p1.
      lhs napply ap_pp.
      lhs napply (ap (fun x => _ @ x) (wedge_rec_beta_wglue _ _)).
      f_ap.
      lhs_V napply (ap_compose wedge_inl).
      apply ap_idmap.
  - reflexivity.
Defined. (* data: a map, a homotopy or a path, computed with *)

Definition wedge_pr2_psusp_pinch {X}
  : wedge_pr2 o* psusp_pinch X ==* @pmap_idmap (psusp X).
Proof.
  snapply Build_pHomotopy.
  - snapply Susp_ind_FlFr.
    + reflexivity.
    + exact (merid pt).
    + intros x.
      rhs napply concat_1p.
      rhs napply ap_idmap.
      apply moveR_pM.
      change (?t = _) with (t = loop_susp_unit X x).
      lhs napply (ap_compose (psusp_pinch X)).
      lhs napply (ap _ (psusp_pinch_beta_merid x)).
      lhs napply ap_pV.
      apply moveR_pV.
      rhs napply (whiskerL _ (wedge_rec_beta_wglue _ _)).
      lhs napply ap_pp.
      lhs napply (ap (fun x => _ @ x) _).
      { lhs_V napply ap_compose.
        apply ap_idmap. }
      rhs napply concat_p1.
      apply moveR_pM.
      lhs napply ap_pp.
      rhs napply concat_pV.
      lhs napply (ap _ (wedge_rec_beta_wglue _ _)).
      apply moveR_pM.
      lhs_V napply (ap_compose wedge_inl).
      rapply ap_const.
  - reflexivity.
Defined. (* data: a map, a homotopy or a path, computed with *)

(** ** Connectivity of wedge inclusion *)
