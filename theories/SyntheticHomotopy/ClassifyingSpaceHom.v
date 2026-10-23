(** Homomorphisms as pointed maps between classifying spaces. Under
    univalence every pointed map [B G ->* B H] is [B] of a unique
    homomorphism: its action on loops, read through [bloop], is a
    homomorphism [G -> H], and the type of homomorphisms is equivalent
    to the type of pointed maps. A pointed 0-connected 1-type [X] is the
    classifying space of its fundamental group, [B (π_1 X) ≃ X], and
    the classifying space of a contractible group is contractible. On
    the ∞-groups of Algebra/OoGroup, [B] of a homomorphism is a
    homomorphism of ∞-groups acting on elements as the homomorphism
    does, and every homomorphism of the ∞-groups of [G] and [H] is one
    of these.

    Re-proved from Coq-HoTT Homotopy.ClassifyingSpace.Core
    ([isequiv_fmap_pclassifyingspace], [equiv_grp_homo_pmap_bg],
    [pequiv_pclassifyingspace_pi1], [contr_pclassifyingspace]) onto
    Quince's [Group], [IsGroupHom] and [Pi1]: upstream inverts [fmap B]
    through [grp_homo_loops] and its [LoopGroup]; here the inverse is
    [bg_unfmap], the loop action [loops_fun] read through [bloop], and
    the equivalences on loops are Quince's
    [isequiv_is0connected_isequiv_loops]. The ∞-group statements are
    original.

    Contents:
    1. Homomorphisms as pointed maps
    2. A pointed connected 1-type as [B (π_1 X)]
    3. The ∞-groups of groups

    Layer: SyntheticHomotopy.
    Dependencies: SyntheticHomotopy ClassifyingSpace,
    ClassifyingSpaceLoops, ClassifyingSpaceFunctor, Pi1,
    WhiteheadsPrinciple, LoopsFunctor; Algebra GroupHom, OoGroup;
    Hierarchy Monoid, AlgebraStructures; HoTT Basics, Types, Pointed,
    Truncations.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core Pointed.pMap Pointed.Loops.
From HoTT Require Import Truncations.Core Truncations.Connectedness.
From Quince.Hierarchy Require Import Monoid AlgebraStructures.
From Quince.Algebra Require Import GroupHom OoGroup.
From Quince.SyntheticHomotopy Require Import ClassifyingSpace ClassifyingSpaceLoops Pi1
  LoopsFunctor WhiteheadsPrinciple ClassifyingSpaceFunctor.

Local Open Scope pointed_scope.

(** * 1. Homomorphisms as pointed maps *)

Section HomPMap.

  Context `{ua : Univalence} {G H : Group}.

  Local Notation grouphom := {f : G -> H & IsGroupHom (group_op G) (group_op H) f}.

  (** The homomorphism of a pointed map: its action on loops, read
      through [bloop]. *)
  Definition bg_unfmap (φ : pClassifyingSpace G ->* pClassifyingSpace H) (g : G) : H
    := bloop^-1 (loops_fun φ (bloop g)).

  Example bg_unfmap_apply (φ : pClassifyingSpace G ->* pClassifyingSpace H) (g : G)
    : bloop (bg_unfmap φ g) = bloop (bloop^-1 (loops_fun φ (bloop g)))
    := idpath.

  Lemma bloop_inv_pp (p q : loops (pClassifyingSpace H))
    : bloop^-1 (p @ q) = group_op H (bloop^-1 p) (bloop^-1 q).
  Proof.
    apply (equiv_inj bloop).
    refine (eisretr bloop _ @ _ @ bloop_pp _ _).
    exact (ap011 concat (eisretr bloop p)^ (eisretr bloop q)^).
  Qed.

  Global Instance isgrouphom_bg_unfmap (φ : pClassifyingSpace G ->* pClassifyingSpace H)
    : IsGroupHom (group_op G) (group_op H) (bg_unfmap φ).
  Proof.
    constructor. intros g h. unfold bg_unfmap.
    refine (ap (fun r => bloop^-1 (loops_fun φ r)) (bloop_pp g h)^ @ _).
    refine (ap bloop^-1 (loops_fun_pp φ _ _) @ _).
    apply bloop_inv_pp.
  Qed.

  Definition bg_unfmap_bg_fmap (f : G -> H) `{!IsGroupHom (group_op G) (group_op H) f}
    : bg_unfmap (bg_fmap f) == f.
  Proof.
    intro g. unfold bg_unfmap.
    refine (ap bloop^-1 (bg_fmap_loops f g) @ _).
    apply eissect.
  Qed.

  Definition bg_fmap_bg_unfmap (φ : pClassifyingSpace G ->* pClassifyingSpace H)
    : bg_fmap (bg_unfmap φ) ==* φ.
  Proof.
    snapply Build_pHomotopy.
    - snapply ClassifyingSpace_homotopy; [exact _ | exact (point_eq φ)^ |].
      intro g. refine (ap (fun r => r @ _) (ap_bg_fmap_bloop _ g) @ _).
      refine (ap (fun r => r @ _) (eisretr bloop _) @ _).
      unfold loops_fun. cbn.
      refine (concat_pp_p _ _ _ @ _). apply whiskerL.
      refine (concat_pp_p _ _ _ @ _). refine (ap (concat _) (concat_pV _) @ _).
      exact (concat_p1 _).
    - exact (concat_1p _)^.
  Defined. (* data: a pointed homotopy *)

  (** Homomorphisms [G -> H] are the pointed maps [B G ->* B H]. *)
  Definition equiv_grouphom_pmap_bg
    : grouphom <~> (pClassifyingSpace G ->* pClassifyingSpace H).
  Proof.
    snapply equiv_adjointify.
    - intros [f hf]. exact (bg_fmap f).
    - intro φ. exact (bg_unfmap φ; isgrouphom_bg_unfmap φ).
    - intro φ. apply path_pforall. apply bg_fmap_bg_unfmap.
    - intros [f hf]. apply path_sigma_hprop. cbn.
      apply path_forall. apply bg_unfmap_bg_fmap.
  Defined. (* data: an equivalence, computed with *)

  Example equiv_grouphom_pmap_bg_apply (f : G -> H)
    `{hf : !IsGroupHom (group_op G) (group_op H) f}
    : equiv_grouphom_pmap_bg (f; hf) = bg_fmap f
    := idpath.

End HomPMap.

(** * 2. A pointed connected 1-type as [B (π_1 X)] *)

Section Pi1Delooping.

  Context `{Univalence} (X : pType) `{IsConnected 0 X} `{IsTrunc 1 X}.

  (** The adjunct of the inverse of [tr : loops X -> π_1 X]. *)
  Definition pclassifyingspace_pi1_map : pClassifyingSpace (Pi1 X) ->* X.
  Proof.
    refine (pClassifyingSpace_rec (G := Pi1 X) X (equiv_tr 0 (loops X))^-1 _).
    intros a b. strip_truncations. reflexivity.
  Defined. (* data: a pointed map, computing on bbase *)

  Example pclassifyingspace_pi1_map_bbase : pclassifyingspace_pi1_map bbase = point X
    := idpath.

  Definition pequiv_pclassifyingspace_pi1 : pClassifyingSpace (Pi1 X) <~>* X.
  Proof.
    snapply (Build_pEquiv pclassifyingspace_pi1_map).
    apply isequiv_is0connected_isequiv_loops.
    refine (isequiv_homotopic
              ((equiv_tr 0 (loops X))^-1 oE (equiv_g_loops_bg (G := Pi1 X))^-1) _).
    intro p. cbn.
    refine (_ @ ap (loops_fun pclassifyingspace_pi1_map) (eisretr bloop p)).
    exact (pClassifyingSpace_rec_beta_bloop X _ _ (bloop^-1 p))^.
  Defined. (* data: a pointed equivalence *)

  Example pequiv_pclassifyingspace_pi1_apply (b : pClassifyingSpace (Pi1 X))
    : pequiv_pclassifyingspace_pi1 b = pclassifyingspace_pi1_map b
    := idpath.

End Pi1Delooping.

(** The classifying space of a contractible group is contractible. *)
Global Instance contr_pclassifyingspace `{Univalence} (G : Group) `{Contr G}
  : Contr (pClassifyingSpace G).
Proof.
  pose (c := Build_pMap (fun _ : Unit => bbase) idpath : pUnit ->* pClassifyingSpace G).
  refine (contr_equiv' pUnit (Build_Equiv _ _ c _)).
  apply isequiv_is0connected_isequiv_loops.
  pose proof (contr_equiv' G equiv_g_loops_bg).
  exact _.
Qed.

(** * 3. The ∞-groups of groups *)

Section OoGroups.

  Context {G H : Group}.

  (** [B] of a homomorphism is a homomorphism of ∞-groups, acting on
      the elements of [G] as the homomorphism. *)
  Definition group_to_oogroup_fmap (f : G -> H) `{!IsGroupHom (group_op G) (group_op H) f}
    : ooGroupHom (group_to_oogroup G) (group_to_oogroup H)
    := bg_fmap f.

  Example group_to_oogroup_fmap_map (f : G -> H)
    `{!IsGroupHom (group_op G) (group_op H) f}
    : (group_to_oogroup_fmap f : pClassifyingSpace G ->* pClassifyingSpace H) = bg_fmap f
    := idpath.

  Definition group_to_oogroup_fmap_apply `{Univalence} (f : G -> H)
    `{!IsGroupHom (group_op G) (group_op H) f} (g : G)
    : group_to_oogroup_fmap f (equiv_group_to_oogroup G g)
      = equiv_group_to_oogroup H (f g)
    := bg_fmap_loops f g.

  (** Every homomorphism of these ∞-groups is one of them. *)
  Definition equiv_grouphom_oogrouphom `{Univalence}
    : {f : G -> H & IsGroupHom (group_op G) (group_op H) f}
      <~> ooGroupHom (group_to_oogroup G) (group_to_oogroup H)
    := equiv_grouphom_pmap_bg.

  Example equiv_grouphom_oogrouphom_apply `{Univalence} (f : G -> H)
    `{hf : !IsGroupHom (group_op G) (group_op H) f}
    : equiv_grouphom_oogrouphom (f; hf) = group_to_oogroup_fmap f
    := idpath.

End OoGroups.
