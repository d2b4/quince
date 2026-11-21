(** Connectivity of wedges. A section [d] over the wedge of a family
    [P] over [X * Y] extends along [wedge_incl X Y] to any section [f]
    of [P] over the product that agrees with [d] on each axis,
    compatibly at the base point ([extension_wedge_incl]). So, for an [m+1]-connected [X] and an
    [n+1]-connected [Y], the inclusion of [X \/ Y] into [X * Y] is
    [m +2+ n]-connected ([conn_map_wedge_incl]), and a wedge of
    [n]-connected types is [n]-connected ([isconnected_wedge]).

    Adapted from Coq-HoTT (commit fd312335), module Homotopy.Wedge
    (lines 389-454); the Coq-HoTT contributors. The module is outside
    the closed core of Coq-HoTT (docs/standards/kernel.md), so it is
    re-proved here, with upstream's proofs, over the kernel's wedge
    connectivity lemma [wedge_incl_elim] (Truncations.Connectedness).

    Contents:
    1. Extensions along the wedge inclusion
    2. Connectivity

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.Wedge (lines 389–454:
    extension_wedge_incl, conn_map_wedge_incl, isconnected_wedge); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 63 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Colimits.Pushout Pointed.Core
  Truncations.Core Truncations.Connectedness Extensions.
From Quince.SyntheticHomotopy Require Import Wedge.

Local Open Scope pointed_scope.

(** * 1. Extensions along the wedge inclusion *)

Definition extension_wedge_incl {X Y : pType} (P : X * Y -> Type)
  (d : forall a : X \/ Y, P (wedge_incl X Y a))
  (f : forall (x : X) (y : Y), P (x, y))
  (p : forall (x : X), f x pt = d (wedge_inl x))
  (q : forall (y : Y), f pt y = d (wedge_inr y))
  (pq : p pt
        = q pt
            @ ((apD d wglue)^
                 @ transport_compose_path_ap P (wedge_incl X Y) (wedge_incl_beta_wglue) _))
  : ExtensionAlong (wedge_incl X Y) P d.
Proof.
  exists (prod_ind _ f).
  napply (wedge_ind _ p q).
  lhs napply (transport_paths_FlFr_D wglue).
  apply moveR_pM.
  apply moveR_Vp.
  unshelve lhs napply ap_homotopic_id.
  1: exact (transport_compose_path_ap P (wedge_incl X Y) wedge_incl_beta_wglue).
  change (prod_ind P f (wedge_incl X Y (pushl pt))) with (f pt pt).
  apply moveR_pV.
  rhs napply concat_pp_p.
  rhs napply (1 @@ concat_pp_p _ _ _).
  nrefine (_ @@ pq).
  symmetry.
  lhs napply apD_compose.
  unfold transport_compose_path_ap.
  apply whiskerL.
  lhs napply (apD02 _ wedge_incl_beta_wglue).
  apply concat_p1.
Defined. (* data: an extension, computed with *)

Example extension_wedge_incl_pair {X Y : pType} (P : X * Y -> Type)
  (d : forall a : X \/ Y, P (wedge_incl X Y a))
  (f : forall (x : X) (y : Y), P (x, y))
  (p : forall (x : X), f x pt = d (wedge_inl x))
  (q : forall (y : Y), f pt y = d (wedge_inr y))
  (pq : p pt
        = q pt
            @ ((apD d wglue)^
                 @ transport_compose_path_ap P (wedge_incl X Y) (wedge_incl_beta_wglue) _))
  (x : X) (y : Y)
  : (extension_wedge_incl P d f p q pq).1 (x, y) = f x y
  := idpath.

(** * 2. Connectivity *)

Definition conn_map_wedge_incl `{Univalence} {m n : trunc_index} (X Y : pType)
  `{!IsConnected m.+1 X, !IsConnected n.+1 Y}
  : IsConnMap (m +2+ n) (wedge_incl X Y).
Proof.
  apply conn_map_from_extension_elim.
  intros P h d.
  snapply extension_wedge_incl.
  - rapply (wedge_incl_elim _ _ (fun x y => P (x, y)) (d o wedge_inr) (d o wedge_inl)).
    lhs_V exact (apD d wglue).
    exact (transport_compose_path_ap P (wedge_incl X Y) wedge_incl_beta_wglue _).
  - napply wedge_incl_comp2.
  - napply wedge_incl_comp1.
  - napply wedge_incl_comp3.
Qed.

(** A more elementary fact is that a wedge of [n]-connected types is [n]-connected. *)
Definition isconnected_wedge `{Univalence} (n : trunc_index) (X Y : pType)
  `{IsConnected n X} `{IsConnected n Y}
  : IsConnected n (Wedge X Y).
Proof.
  destruct n.
  1: exact _.
  apply isconnected_from_elim.
  intros C H' f.  exists (f pt).
  intro x; symmetry; revert x.
  snapply wedge_ind; cbn.
  - by rapply conn_point_elim.
  - rapply conn_point_elim.
    apply ap, wglue.
  - transport_paths Fr.
    rewrite 2 conn_point_elim_comp.
    apply concat_1p.
Qed.
