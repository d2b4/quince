(** The mapping space [X -> B G] for a pointed 0-connected type [X].
    Under univalence its components are the conjugacy classes of
    homomorphisms [π_1 X -> G], and its fundamental group at the
    adjunct of a homomorphism [v] is the centralizer in [G] of the image
    of [v]. Both are the statements for [B (π_1 X) -> B G], carried
    along SyntheticHomotopy/ClassifyingSpaceAdjoint's [equiv_map_bg],
    which sends [B v] to the adjunct of [v] definitionally.

    Re-proved from Coq-HoTT Homotopy.ClassifyingSpace.Maps
    ([pi0_map_bg_groupreps_pi1], [pi1_map_bg_groupreps_pi1]) onto
    SyntheticHomotopy/ClassifyingSpaceMaps' [groupreps],
    ClassifyingSpaceMapsPi1's [pmap_bg] and PiSpheres'
    [grp_iso_pi1_pequiv]: upstream moves along [equiv_map_bg] with
    [groupiso_pi_functor]; here with [grp_iso_pi1_pequiv].

    Contents:
    1. The components
    2. The fundamental group

    Layer: SyntheticHomotopy.
    Dependencies: SyntheticHomotopy ClassifyingSpace,
    ClassifyingSpaceFunctor, ClassifyingSpaceMaps,
    ClassifyingSpaceMapsPi1, ClassifyingSpaceAdjoint, Pi1, PiSpheres;
    Algebra GroupHom, Subgroup, Centralizer, KernelImage, SubgroupFactor;
    Hierarchy Monoid, AlgebraStructures; HoTT Basics, Types, Pointed,
    Truncations, Colimits.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core Pointed.pEquiv Pointed.Loops.
From HoTT Require Import Truncations.Core Truncations.Connectedness Colimits.Quotient.
From Quince.Hierarchy Require Import Monoid AlgebraStructures.
From Quince.Algebra Require Import GroupHom Subgroup Centralizer KernelImage SubgroupFactor.
From Quince.SyntheticHomotopy Require Import ClassifyingSpace ClassifyingSpaceFunctor
  ClassifyingSpaceMaps ClassifyingSpaceMapsPi1 ClassifyingSpaceAdjoint Pi1 PiSpheres.

Local Open Scope pointed_scope.

Section MapsAdjoint.

  Context `{ua : Univalence} (X : pType) `{IsConnected 0 X} (G : Group).

  Local Notation grouphom
    := {f : Pi1 X -> G & IsGroupHom (group_op (Pi1 X)) (group_op G) f}.

  (** * 1. The components *)

  (** The components of [X -> B G] are the conjugacy classes of
      homomorphisms [π_1 X -> G]. *)
  Definition equiv_groupreps_pi1_pi0_map_bg
    : groupreps (G := Pi1 X) (H := G) <~> Tr 0 (X -> ClassifyingSpace G)
    := Trunc_functor_equiv 0 (equiv_map_bg X G) oE equiv_groupreps_to_pi0_map_bg.

  Example equiv_groupreps_pi1_pi0_map_bg_class (u : grouphom)
    : equiv_groupreps_pi1_pi0_map_bg (class_of _ u)
      = tr (pointed_fun (equiv_bg_pi1_adjoint X G u))
    := idpath.

  (** * 2. The fundamental group *)

  Context (v : Pi1 X -> G) `{hv : !IsGroupHom (group_op (Pi1 X)) (group_op G) v}.

  Local Notation Z := (subset_centralizer (op := group_op G) (image v)).
  Local Notation ZG
    := (subgroup_group (op := group_op G) (e := group_unit G) (inv := group_inv G) Z).

  (** The mapping space, pointed at the adjunct of [v]. *)
  Definition pmap_x_bg : pType
    := Build_pType (X -> ClassifyingSpace G) (equiv_bg_pi1_adjoint X G (v; hv)).

  Example pmap_x_bg_point : point pmap_x_bg = pointed_fun (equiv_bg_pi1_adjoint X G (v; hv))
    := idpath.

  (** [equiv_map_bg] is pointed, from [B v] to the adjunct of [v]. *)
  Definition pequiv_pmap_bg_pmap_x_bg : pmap_bg v <~>* pmap_x_bg
    := Build_pEquiv' (equiv_map_bg X G) idpath.

  Example pequiv_pmap_bg_pmap_x_bg_apply (h : pmap_bg v)
    : pequiv_pmap_bg_pmap_x_bg h = equiv_map_bg X G h
    := idpath.

  (** The fundamental group of [X -> B G] at the adjunct of [v] is the
      centralizer of the image of [v]. *)
  Definition grp_iso_pi1_map_x_bg_centralizer : GroupIso (Pi1 pmap_x_bg) ZG
    := group_iso_compose (grp_iso_pi1_map_bg_centralizer v)
         (group_iso_inverse (grp_iso_pi1_pequiv pequiv_pmap_bg_pmap_x_bg)).

  Example grp_iso_pi1_map_x_bg_centralizer_apply (a : Pi1 pmap_x_bg)
    : grp_iso_pi1_map_x_bg_centralizer a
      = grp_iso_pi1_map_bg_centralizer v ((grp_iso_pi1_pequiv pequiv_pmap_bg_pmap_x_bg)^-1 a)
    := idpath.

End MapsAdjoint.
