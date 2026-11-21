(** The fundamental group of the mapping space [B G -> B H] at [B v].
    Under univalence it is the centralizer in [H] of the image of
    [v]. A loop at [B v] is a self-homotopy of [B v]; at the base point
    it is a loop of [B H], an element [k] of [H], and its naturality
    along [bloop g] says that [k] commutes with [v g]. Conversely an
    element [k] commuting with the image gives, through [B] of the
    commuting pair (inclusion, [v]), a loop at [B v] whose value at the
    base point is [bloop k].

    Re-proved from Coq-HoTT Homotopy.ClassifyingSpace.Maps
    ([b_centralizer_grp_image_to_map_bg],
    [centralizer_grp_image_to_loops_map_bg],
    [centralizer_grp_image_to_pi1_map_bg],
    [pi1_map_bg_to_centralizer_group_image],
    [isequiv_pi1_map_bg_to_centralizer_group_image],
    [equiv_pi1_map_bg_to_centralizer_group_image]) onto Quince's
    [Group], [Pi1], [GroupIso], Algebra/Centralizer's
    [subset_centralizer], Algebra/KernelImage's [image] and
    Algebra/Subgroup's [subgroup_group]: upstream builds the
    homomorphism to [H] through its [LoopGroup] and [subgroup_corec];
    here it is [bloop⁻¹] of the value at the base point, with
    SyntheticHomotopy/ClassifyingSpaceHom's [bloop_inv_pp].

    Contents:
    1. From loops at [B v] to the centralizer
    2. From the centralizer to loops at [B v]
    3. The isomorphism

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.ClassifyingSpace.Maps
    (b_centralizer_grp_image_to_map_bg, centralizer_grp_image_to_loops_map_bg,
    centralizer_grp_image_to_pi1_map_bg,
    pi1_map_bg_to_centralizer_group_image,
    isequiv_pi1_map_bg_to_centralizer_group_image,
    equiv_pi1_map_bg_to_centralizer_group_image); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 241 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core Pointed.Loops.
From HoTT Require Import Truncations.Core.
From Quince.Hierarchy Require Import Monoid AlgebraStructures.
From Quince.Algebra Require Import GroupHom Subgroup Centralizer KernelImage SubgroupFactor.
From Quince.SyntheticHomotopy Require Import ClassifyingSpace ClassifyingSpaceLoops
  ClassifyingSpaceFunctor ClassifyingSpaceHom ClassifyingSpaceRec2 Pi1.

Local Open Scope pointed_scope.

Section Pi1Maps.

  Context `{ua : Univalence} {G H : Group} (v : G -> H)
    `{!IsGroupHom (group_op G) (group_op H) v}.

  (** The elements of [H] commuting with the image of [v], and their
      group. *)
  Local Notation Z := (subset_centralizer (op := group_op H) (image v)).
  Local Notation ZH
    := (subgroup_group (op := group_op H) (e := group_unit H) (inv := group_inv H) Z).

  (** The mapping space, pointed at [B v]. *)
  Definition pmap_bg : pType
    := Build_pType (ClassifyingSpace G -> ClassifyingSpace H) (bg_fmap v).

  Example pmap_bg_point : point pmap_bg = pointed_fun (bg_fmap v) := idpath.

  (** * 1. From loops at [B v] to the centralizer *)

  Definition loops_map_bg_value (p : loops pmap_bg) : H := bloop^-1 (ap10 p bbase).

  Example loops_map_bg_value_bloop (p : loops pmap_bg)
    : bloop (loops_map_bg_value p) = bloop (bloop^-1 (ap10 p bbase))
    := idpath.

  Lemma loops_map_bg_centralizer (p : loops pmap_bg) : Z (loops_map_bg_value p).
  Proof.
    intros h ih. strip_truncations. destruct ih as [g []].
    unfold centralizer. apply (equiv_inj bloop).
    refine ((bloop_pp _ _)^ @ _ @ bloop_pp _ _).
    refine (whiskerL _ (eisretr bloop _) @ _ @ whiskerR (eisretr bloop _)^ _).
    refine (whiskerR (ap_bg_fmap_bloop v g)^ _ @ _ @ whiskerL _ (ap_bg_fmap_bloop v g)).
    exact (concat_Ap (ap10 p) (bloop g)).
  Qed.

  Definition pi1_map_bg_to_centralizer : Pi1 pmap_bg -> ZH
    := Trunc_rec (fun p => (loops_map_bg_value p; loops_map_bg_centralizer p)).

  Example pi1_map_bg_to_centralizer_tr (p : loops pmap_bg)
    : (pi1_map_bg_to_centralizer (tr p)).1 = loops_map_bg_value p
    := idpath.

  Global Instance isgrouphom_pi1_map_bg_to_centralizer
    : IsGroupHom (group_op (Pi1 pmap_bg)) (group_op ZH) pi1_map_bg_to_centralizer.
  Proof.
    constructor. intros a b. strip_truncations. apply path_sigma_hprop. cbn.
    unfold loops_map_bg_value.
    refine (ap bloop^-1 (ap10_pp a b bbase) @ _).
    apply bloop_inv_pp.
  Qed.

  (** * 2. From the centralizer to loops at [B v] *)

  (** [B] of the commuting pair: the inclusion of [Z] and [v]. *)
  Definition bg_centralizer_to_map_bg
    : ClassifyingSpace ZH -> ClassifyingSpace G -> ClassifyingSpace H
    := bg_fmap11 (pr1 : ZH -> H) v (fun c g => (c.2 (v g) (image_in v g))^).

  Example bg_centralizer_to_map_bg_bbase
    : bg_centralizer_to_map_bg bbase = pointed_fun (bg_fmap v)
    := idpath.

  Definition centralizer_to_loops_map_bg (c : ZH) : loops pmap_bg
    := ap bg_centralizer_to_map_bg (bloop c).

  Definition centralizer_to_loops_map_bg_bbase (c : ZH)
    : ap10 (centralizer_to_loops_map_bg c) bbase = bloop c.1
    := ClassifyingSpace_rec2_beta_bloop1_bbase _ _ _ _ _ _ _ c.

  Definition centralizer_to_pi1_map_bg (c : ZH) : Pi1 pmap_bg
    := tr (centralizer_to_loops_map_bg c).

  Example centralizer_to_pi1_map_bg_apply (c : ZH)
    : centralizer_to_pi1_map_bg c = tr (ap bg_centralizer_to_map_bg (bloop c))
    := idpath.

  (** * 3. The isomorphism *)

  Global Instance isequiv_pi1_map_bg_to_centralizer : IsEquiv pi1_map_bg_to_centralizer.
  Proof.
    snapply (isequiv_adjointify _ centralizer_to_pi1_map_bg).
    - intro c. apply path_sigma_hprop. cbn. unfold loops_map_bg_value.
      refine (ap bloop^-1 (centralizer_to_loops_map_bg_bbase c) @ _).
      apply eissect.
    - intro t. strip_truncations. unfold centralizer_to_pi1_map_bg. apply (ap tr).
      apply (equiv_inj apD10). apply path_forall.
      snapply ClassifyingSpace_ind_hprop; [exact _ |].
      refine (centralizer_to_loops_map_bg_bbase _ @ _).
      apply eisretr.
  Qed.

  (** The fundamental group of [B G -> B H] at [B v] is the centralizer
      of the image of [v]. *)
  Definition grp_iso_pi1_map_bg_centralizer : GroupIso (Pi1 pmap_bg) ZH
    := (Build_Equiv _ _ pi1_map_bg_to_centralizer _; isgrouphom_pi1_map_bg_to_centralizer).

  Example grp_iso_pi1_map_bg_centralizer_tr (p : loops pmap_bg)
    : (grp_iso_pi1_map_bg_centralizer (tr p)).1 = bloop^-1 (ap10 p bbase)
    := idpath.

End Pi1Maps.
