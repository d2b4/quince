(** Pointed maps of Eilenberg–Mac Lane spaces. For abelian groups [A]
    and [B], every pointed map [K(A, n+1) ->* K(B, n+1)] is [K(f, n+1)]
    for a unique homomorphism [f] ([isequiv_em_fmap], [equiv_em_fmap]),
    extending SyntheticHomotopy/ClassifyingSpaceHom's
    [equiv_grouphom_pmap_bg] to every level: at [n + 2] the pointed
    maps out of the truncated suspension are the pointed maps out of
    the suspension, which are the pointed maps into the loop space,
    which is [K(B, n+1)]. So two such maps acting alike on [π_(n+1)]
    are equal ([path_em_pmap_pi]), and so are two pointed maps of
    [n+1]-connected [n+2]-types acting alike on [π_(n+2)]
    ([path_pmap_pi_connected]), these being Eilenberg–Mac Lane spaces
    by SyntheticHomotopy/EMSpaceUnique.

    Re-proved from Coq-HoTT (commit fd312335), module Homotopy.EMSpace,
    lines 270–323 and 351–380; the Coq-HoTT contributors. A homomorphism
    is a pair [(f; hf)], as in SyntheticHomotopy/ClassifyingSpaceHom;
    [fmap (K' n.+1)] on such pairs is [em_fmap_hom]. Upstream's
    [loop_susp_adjoint] is SyntheticHomotopy/LoopSuspAdjoint's;
    [equiv_path_grouphomomorphism] is [path_sigma_hprop] with
    [path_forall]; the abelian group [Build_AbGroup (Pi n.+2 X) _] is
    SyntheticHomotopy/HomotopyGroup's [pi_abgroup n X], identified with
    [pi_group (S n) X] by the identity ([grp_iso_pi_abgroup]).

    Contents:
    1. Homomorphisms as pointed maps
    2. Maps determined by homotopy groups

    Layer: SyntheticHomotopy.
    Dependencies: SyntheticHomotopy EMSpace, EMSpaceFunctor,
    EMSpaceNatural, EMSpaceUnique, ClassifyingSpaceHom,
    ClassifyingSpaceHSpace, PointedSusp, LoopSuspAdjoint, LoopsFunctor,
    HomotopyGroup; Algebra GroupHom, SubgroupFactor; Hierarchy
    PointedTrunc, Monoid, AlgebraStructures; HoTT Basics, Types, Pointed
    (Core, Loops, pEquiv), Truncations (Core, Connectedness).

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From HoTT Require Import Pointed.Core Pointed.Loops Pointed.pEquiv.
From HoTT Require Import Truncations.Core Truncations.Connectedness.
From Quince.Hierarchy Require Import PointedTrunc.
From Quince.Hierarchy Require Import Monoid AlgebraStructures.
From Quince.Algebra Require Import GroupHom SubgroupFactor.
From Quince.SyntheticHomotopy Require Import ClassifyingSpaceHom ClassifyingSpaceHSpace PointedSusp
  LoopSuspAdjoint LoopsFunctor HomotopyGroup EMSpace EMSpaceFunctor EMSpaceNatural EMSpaceUnique.

Local Open Scope pointed_scope.

(** * 1. Homomorphisms as pointed maps *)

Section HomPMap.

  Context `{ua : Univalence} (A B : AbGroup).

  Local Notation G := (group_of_abgroup A).
  Local Notation G' := (group_of_abgroup B).
  Local Notation grouphom := {f : G -> G' & IsGroupHom (group_op G) (group_op G') f}.

  Definition em_fmap_hom (n : nat) (f : grouphom) : K(G, n) ->* K(G', n)
    := em_fmap n f.1 (IsGroupHom0 := f.2).

  Example em_fmap_hom_apply (n : nat) (f : G -> G')
    `{hf : !IsGroupHom (group_op G) (group_op G') f}
    : em_fmap_hom n (f; hf) = em_fmap n f := idpath.

  (** [K(f, n+1)] is the loops of [K(f, n+2)] after the truncation
      map, read through the loop identifications. *)
  Local Definition em_fmap_adjoint (n : nat) (f : grouphom)
    : em_fmap_hom (S n) f
      ==* (pequiv_loops_em_em B (S n))^-1*
          o* (ploops_fun (em_fmap_hom (S (S n)) f o* ptr) o* loop_susp_unit K(G, S n)).
  Proof.
    destruct f as [f hf]; cbn [em_fmap_hom pr1 pr2].
    napply moveL_pequiv_Vf.
    refine (pmap_prewhisker _ (loops_em_em_ptr_unit B n) @* _).
    refine (pmap_compose_assoc _ _ _ @* _).
    refine (pmap_postwhisker _ (loop_susp_unit_natural _) @* _).
    refine ((pmap_compose_assoc _ _ _)^* @* _).
    refine (pmap_prewhisker _ (phomotopy_path (ploops_fun_compose _ _))^* @* _).
    exact (pmap_prewhisker _ (ploops_fun_homotopic (ptr_natural _ _))^*).
  Defined. (* data: a pointed homotopy *)

  Global Instance isequiv_em_fmap (n : nat) : IsEquiv (em_fmap_hom (S n)).
  Proof.
    induction n as [|n IH].
    - refine (isequiv_homotopic (equiv_grouphom_pmap_bg (G := G) (H := G')) _).
      intros [f hf]. reflexivity.
    - pose (L := ((Build_Equiv _ _ _ IH)^-1%equiv)
        oE (pequiv_pequiv_postcompose (pequiv_loops_em_em B (S n))^-1*
            : (K(G, S n) ->** loops K(G', S (S n))) <~> _)
        oE (loop_susp_adjoint K(G, S n) K(G', S (S n))
            : (psusp K(G, S n) ->** _) <~> _)
        oE (pequiv_ptr_rec
            : (K(G, S (S n)) ->** K(G', S (S n))) <~> _)).
      napply (isequiv_homotopic' L^-1%equiv).
      intro f.
      apply moveR_equiv_V; symmetry.
      unfold L; clear L.
      apply moveR_equiv_V; unfold equiv_fun.
      apply path_pforall.
      exact (em_fmap_adjoint n f)^*.
  Defined. (* data: the inverse, used by equiv_em_fmap *)

  (** Homomorphisms [A -> B] are the pointed maps
      [K(A, n+1) ->* K(B, n+1)]. *)
  Definition equiv_em_fmap (n : nat) : grouphom <~> (K(G, S n) ->* K(G', S n))
    := Build_Equiv _ _ _ (isequiv_em_fmap n).

  Example equiv_em_fmap_apply (n : nat) (f : grouphom)
    : equiv_em_fmap n f = em_fmap_hom (S n) f := idpath.

  (** * 2. Maps determined by homotopy groups *)

  Definition path_em_pmap_pi (n : nat) (phi psi : K(G, S n) ->* K(G', S n))
    (h : pi_group_fmap n phi == pi_group_fmap n psi)
    : phi = psi.
  Proof.
    pose (e := equiv_em_fmap n).
    apply (equiv_inj e^-1).
    apply path_sigma_hprop; apply path_forall; intro g.
    apply (equiv_inj (grp_iso_g_pi_em B n)).
    refine ((pi_em_fmap (e^-1 phi).1 (IsGroupHom0 := (e^-1 phi).2) n g)^ @ _
            @ pi_em_fmap (e^-1 psi).1 (IsGroupHom0 := (e^-1 psi).2) n g).
    refine (ap (fun m => pi_group_fmap n m _) (eisretr e phi) @ _).
    refine (_ @ ap (fun m => pi_group_fmap n m _) (eisretr e psi)^).
    apply h.
  Qed.

End HomPMap.

(** [π_(n+2) X] as an abelian group is [π_(n+2) X] as a group. *)
Definition grp_iso_pi_abgroup (n : nat) (X : pType)
  : GroupIso (group_of_abgroup (pi_abgroup n X)) (pi_group (S n) X)
  := (equiv_idmap _; isgrouphom_id _).

Example grp_iso_pi_abgroup_apply (n : nat) (X : pType) (a : pi_group (S n) X)
  : grp_iso_pi_abgroup n X a = a := idpath.

(** An [n+1]-connected [n+2]-type as [K(π_(n+2) X, n+2)] on the abelian
    group. *)
Definition pequiv_em_connected_truncated_ab `{Univalence} (X : pType) (n : nat)
  `{IsConnected (S n) X} `{IsTrunc (S (S n)) X}
  : K(group_of_abgroup (pi_abgroup n X), S (S n)) <~>* X
  := pequiv_em_connected_truncated X (S n) o*E pequiv_em_fmap (S (S n)) (grp_iso_pi_abgroup n X).

Definition path_pmap_pi_connected `{Univalence} (n : nat) {X Y : pType}
  `{IsConnected (S n) X} `{IsTrunc (S (S n)) X}
  `{IsConnected (S n) Y} `{IsTrunc (S (S n)) Y}
  (phi psi : X ->* Y)
  (h : pi_group_fmap (S n) phi == pi_group_fmap (S n) psi)
  : phi = psi.
Proof.
  pose (eX := pequiv_em_connected_truncated_ab X n).
  pose (eY := pequiv_em_connected_truncated_ab Y n).
  apply (equiv_inj (pequiv_pequiv_precompose eX)).
  change (phi o* eX = psi o* eX).
  apply (equiv_inj (pequiv_pequiv_postcompose eY^-1*)).
  change (eY^-1* o* (phi o* eX) = eY^-1* o* (psi o* eX)).
  napply (path_em_pmap_pi (pi_abgroup n X) (pi_abgroup n Y) (S n)).
  intro x.
  refine (pi_group_fmap_compose _ _ _ x @ _ @ (pi_group_fmap_compose _ _ _ x)^).
  refine (ap _ (pi_group_fmap_compose _ phi _ x) @ _
          @ (ap _ (pi_group_fmap_compose _ psi _ x))^).
  exact (ap _ (h _)).
Qed.
