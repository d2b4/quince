(** The classifying space as the right adjoint of the fundamental group.
    For a pointed 0-connected type [X] and a group [G], homomorphisms
    [π_1 X -> G] are the pointed maps [X ->* B G], and the maps
    [B (π_1 X) -> B G] are the maps [X -> B G]. Both go through the
    1-truncation: [B (π_1 X)] is [Tr 1 X] as a pointed type, and a
    pointed map out of [Tr 1 X] into a 1-type is a pointed map out of
    [X]. Also: the naturality of [G ≃ Ω (B G)] read through the inverse
    of [bloop], and [B] of a surjective homomorphism a 0-connected map.

    Re-proved from Coq-HoTT Homotopy.ClassifyingSpace.Core
    ([pbloop_natural], [isconnmap_fmap_pclassifyingspace],
    [natequiv_bg_pi1_adjoint], [equiv_bg_pi1_adjoint], [natequiv_map_bg],
    [equiv_map_bg]) onto Quince's [Group], [IsGroupHom] and [Pi1]:
    upstream composes natural equivalences of WildCat's [opyon] through
    [pequiv_pclassifyingspace_pi1] at [pTr 1 X], [grp_iso_pi_Tr] and
    [pequiv_ptr_rec]; here the equivalence [B (π_1 X) ≃* Tr 1 X] is built
    directly by the pointed recursion on [path_Tr], and the precomposition
    equivalences are proved here, so the adjunction is stated on the
    functions it acts on, without upstream's naturality in [G]
    (section 31's Homotopy groups (b4b), absent); the forward
    naturality square is SyntheticHomotopy/ClassifyingSpaceFunctor's
    [bg_fmap_loops].

    Contents:
    1. Naturality of [G ≃ Ω (B G)]; [B] of a surjection
    2. [B (π_1 X)] as the 1-truncation of [X]
    3. Precomposition with a pointed equivalence and with [tr]
    4. The adjunction

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.ClassifyingSpace.Core
    (bloop_natural, pbloop_natural, isconnmap_fmap_pclassifyingspace,
    natequiv_bg_pi1_adjoint, equiv_bg_pi1_adjoint, natequiv_map_bg,
    equiv_map_bg), HoTT.Homotopy.HomotopyGroup (grp_iso_pi_Tr),
    HoTT.Pointed.pTrunc (pequiv_ptr_rec), HoTT.Pointed.pEquiv
    (pequiv_pequiv_precompose); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 773 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core Pointed.pEquiv Pointed.Loops.
From HoTT Require Import Truncations.Core Truncations.SeparatedTrunc Truncations.Connectedness.
From Quince.Hierarchy Require Import PointedTrunc AlgebraStructures.
From Quince.Algebra Require Import GroupHom OoGroup.
From Quince.SyntheticHomotopy Require Import ClassifyingSpace ClassifyingSpaceLoops Pi1
  LoopsFunctor WhiteheadsPrinciple ClassifyingSpaceFunctor ClassifyingSpaceHom.

Local Open Scope pointed_scope.

(** * 1. Naturality of [G ≃ Ω (B G)]; [B] of a surjection *)

Section Natural.

  Context `{ua : Univalence} {G H : Group} (f : G -> H)
    `{!IsGroupHom (group_op G) (group_op H) f}.

  (** The naturality square of [bloop], read through its inverse. *)
  Lemma bloop_inv_natural (p : loops (pClassifyingSpace G))
    : bloop^-1 (loops_fun (bg_fmap f) p) = f (bloop^-1 p).
  Proof.
    apply (equiv_inj bloop).
    refine (eisretr bloop _ @ _).
    refine (ap (loops_fun (bg_fmap f)) (eisretr bloop p)^ @ _).
    exact (bg_fmap_loops f _).
  Qed.

  (** [B] of a surjective homomorphism is a 0-connected map: it is
      surjective, and so are its actions on paths. *)
  Global Instance isconnmap_bg_fmap_surj `{!IsSurjection f}
    : IsConnMap 0 (bg_fmap f).
  Proof.
    snapply isconnmap_isconnmap_ap_surj.
    - exact (isconnmap_isconnected (-1) _ _ _).
    - rapply (conn_point_elim (-1) (A := pClassifyingSpace G)).
      rapply (conn_point_elim (-1) (A := pClassifyingSpace G)).
      intro q. rapply contr_inhabited_hprop.
      pose proof (m := center (Tr (-1) (hfiber f (bloop^-1 q)))).
      strip_truncations. destruct m as [g p].
      refine (tr (bloop g; ap_bg_fmap_bloop f g @ ap bloop p @ eisretr bloop q)).
  Qed.

End Natural.

(** * 2. [B (π_1 X)] as the 1-truncation of [X] *)

Section Pi1Trunc.

  Context `{ua : Univalence} (X : pType) `{IsConnected 0 X}.

  Local Notation T := [Tr 1 X, tr (point X)].

  (** [π_1 X] acts on the loops of [Tr 1 X] through [path_Tr]. *)
  Definition pclassifyingspace_pi1_tr : pClassifyingSpace (Pi1 X) ->* T.
  Proof.
    refine (pClassifyingSpace_rec (G := Pi1 X) T path_Tr _).
    intros a b. strip_truncations. exact (ap_pp tr a b)^.
  Defined. (* data: a pointed map, computing on bbase *)

  Example pclassifyingspace_pi1_tr_bbase : pclassifyingspace_pi1_tr bbase = tr (point X)
    := idpath.

  Definition pequiv_pclassifyingspace_pi1_tr : pClassifyingSpace (Pi1 X) <~>* T.
  Proof.
    snapply (Build_pEquiv pclassifyingspace_pi1_tr).
    apply isequiv_is0connected_isequiv_loops.
    refine (isequiv_homotopic
              (equiv_path_Tr (point X) (point X) oE (equiv_g_loops_bg (G := Pi1 X))^-1) _).
    intro p. cbn.
    refine (_ @ ap (loops_fun pclassifyingspace_pi1_tr) (eisretr bloop p)).
    exact (pClassifyingSpace_rec_beta_bloop T _ _ (bloop^-1 p))^.
  Defined. (* data: a pointed equivalence *)

  Example pequiv_pclassifyingspace_pi1_tr_apply (b : pClassifyingSpace (Pi1 X))
    : pequiv_pclassifyingspace_pi1_tr b = pclassifyingspace_pi1_tr b
    := idpath.

End Pi1Trunc.

(** * 3. Precomposition with a pointed equivalence and with [tr] *)

Section Precompose.

  Context `{Funext}.

  Definition equiv_pmap_precompose {A B Y : pType} (e : A <~>* B)
    : (B ->* Y) <~> (A ->* Y).
  Proof.
    snapply equiv_adjointify.
    - exact (fun φ => φ o* e).
    - exact (fun ψ => ψ o* e^-1*).
    - intro ψ. apply path_pforall.
      refine (pmap_compose_assoc _ _ _ @* _).
      refine (pmap_postwhisker ψ (peissect e) @* _).
      apply pmap_precompose_idmap.
    - intro φ. apply path_pforall.
      refine (pmap_compose_assoc _ _ _ @* _).
      refine (pmap_postwhisker φ (peisretr e) @* _).
      apply pmap_precompose_idmap.
  Defined. (* data: an equivalence, computed with *)

  Example equiv_pmap_precompose_apply {A B Y : pType} (e : A <~>* B) (φ : B ->* Y)
    : equiv_pmap_precompose e φ = φ o* e
    := idpath.

  (** A map out of [X] into a 1-type extends along [tr]. *)
  Definition equiv_map_tr_precompose (X Y : Type) `{IsTrunc 1 Y}
    : (Tr 1 X -> Y) <~> (X -> Y).
  Proof.
    snapply equiv_adjointify.
    - exact (fun φ => φ o tr).
    - exact (Trunc_rec (n := 1)).
    - intro ψ. reflexivity.
    - intro φ. apply path_forall. intro t. strip_truncations. reflexivity.
  Defined. (* data: an equivalence, computed with *)

  Example equiv_map_tr_precompose_apply (X Y : Type) `{IsTrunc 1 Y} (φ : Tr 1 X -> Y) (x : X)
    : equiv_map_tr_precompose X Y φ x = φ (tr x)
    := idpath.

  Context (X Y : pType) `{IsTrunc 1 Y}.

  Local Notation T := [Tr 1 X, tr (point X)].

  (** A pointed map out of [X] into a 1-type extends along [tr],
      Hierarchy/PointedTrunc's [pTr_rec 1]. *)
  Definition equiv_pmap_tr_precompose : (T ->* Y) <~> (X ->* Y).
  Proof.
    snapply equiv_adjointify.
    - exact (fun φ => Build_pMap (φ o tr) (point_eq φ)).
    - exact (pTr_rec 1).
    - intro ψ. apply path_pforall.
      snapply Build_pHomotopy.
      + intro x. reflexivity.
      + exact (concat_pV _)^.
    - intro φ. apply path_pforall.
      snapply Build_pHomotopy.
      + intro t. strip_truncations. reflexivity.
      + exact (concat_pV _)^.
  Defined. (* data: an equivalence, computed with *)

  Example equiv_pmap_tr_precompose_apply (φ : T ->* Y) (x : X)
    : equiv_pmap_tr_precompose φ x = φ (tr x)
    := idpath.

End Precompose.

(** * 4. The adjunction *)

Section Adjoint.

  Context `{ua : Univalence} (X : pType) `{IsConnected 0 X} (G : Group).

  Local Notation grouphom
    := {f : Pi1 X -> G & IsGroupHom (group_op (Pi1 X)) (group_op G) f}.

  (** The map from [X] to [B (π_1 X)]: [tr], then the inverse of
      [B (π_1 X) ≃* Tr 1 X]. *)
  Definition pmap_to_pclassifyingspace_pi1 : X ->* pClassifyingSpace (Pi1 X)
    := equiv_pmap_tr_precompose X _ (pequiv_inverse (pequiv_pclassifyingspace_pi1_tr X)).

  Example pmap_to_pclassifyingspace_pi1_apply (x : X)
    : pmap_to_pclassifyingspace_pi1 x = (pequiv_pclassifyingspace_pi1_tr X)^-1 (tr x)
    := idpath.

  (** Homomorphisms [π_1 X -> G] are the pointed maps [X ->* B G]. *)
  Definition equiv_bg_pi1_adjoint : grouphom <~> (X ->* pClassifyingSpace G)
    := equiv_pmap_tr_precompose X _
         oE equiv_pmap_precompose (pequiv_inverse (pequiv_pclassifyingspace_pi1_tr X))
         oE equiv_grouphom_pmap_bg.

  Example equiv_bg_pi1_adjoint_apply (f : Pi1 X -> G)
    `{hf : !IsGroupHom (group_op (Pi1 X)) (group_op G) f} (x : X)
    : equiv_bg_pi1_adjoint (f; hf) x = bg_fmap f (pmap_to_pclassifyingspace_pi1 x)
    := idpath.

  (** The maps [B (π_1 X) -> B G] are the maps [X -> B G]. *)
  Definition equiv_map_bg
    : (ClassifyingSpace (Pi1 X) -> ClassifyingSpace G) <~> (X -> ClassifyingSpace G)
    := equiv_map_tr_precompose X (ClassifyingSpace G)
         oE equiv_precompose' (pequiv_inverse (pequiv_pclassifyingspace_pi1_tr X)).

  (** On [B] of a homomorphism it computes as the adjunction. *)
  Example equiv_map_bg_bg_fmap (f : Pi1 X -> G)
    `{hf : !IsGroupHom (group_op (Pi1 X)) (group_op G) f}
    : equiv_map_bg (bg_fmap f) = equiv_bg_pi1_adjoint (f; hf)
    := idpath.

End Adjoint.
