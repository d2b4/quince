(** Bouquets of circles. The bouquet on a type [S] is the suspension
    of [S + Unit], pointed at [North]: one loop
    [merid (inl s) @ (merid (inr tt))^] for each [s : S]. It is
    0-connected, and a pointed map out of it is the same as an
    [S]-indexed family of loops in the target, which is the
    loop–suspension adjunction for the pointification of [S]. Through
    SyntheticHomotopy/ClassifyingSpaceAdjoint's
    [(π_1 X -> G) ≃ (X ->* B G)] and [Ω (B G) ≃ G], homomorphisms
    [π_1 (Bouquet S) -> G] are the maps [S -> G], naturally in [G];
    so [π_1 (Bouquet S)] has the universal property of the free group
    on [S] and is isomorphic to Algebra/FreeGroup's [free_group S].

    Re-proved from Coq-HoTT Homotopy.Bouquet ([Bouquet],
    [isconnected_bouquet], [natequiv_pi1bouquet_rec],
    [equiv_pi1bouquet_rec], [pi1bouquet_incl],
    [isfreegroupon_pi1bouquet]) and, for the adjunction at the
    pointification, Pointed.pSusp ([loop_susp_adjoint]) and
    Pointed.Core ([equiv_pointify_map]); the module names no author.
    Upstream states naturality as WildCat's [NatEquiv] and freeness as
    [IsFreeGroupOn]; here naturality is the pointwise
    [equiv_pi1bouquet_rec_natural] and freeness the isomorphism with
    [free_group S]. The equivalence of section 2 is proved directly by
    suspension recursion rather than composed from the adjunction's
    unit and counit.

    Contents:
    1. The bouquet
    2. Pointed maps out of a bouquet
    3. The fundamental group

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.Bouquet (Bouquet,
    isconnected_bouquet, natequiv_pi1bouquet_rec, equiv_pi1bouquet_rec,
    is1natural_equiv_pi1bouquet_rec, pi1bouquet_incl,
    isfreegroupon_pi1bouquet), HoTT.Pointed.pSusp (loop_susp_adjoint, at a
    pointified type), HoTT.Pointed.Core (equiv_pointify_map); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 89 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core Pointed.pEquiv Pointed.Loops.
From HoTT Require Import Truncations.Core Truncations.Connectedness.
From Quince.Hierarchy Require Import Suspension.
From Quince.SyntheticHomotopy Require Import SuspensionFunctor.
From Quince.Hierarchy Require Import Monoid AlgebraStructures.
From Quince.Algebra Require Import GroupHom OoGroup FreeGroup SubgroupFactor.
From Quince.SyntheticHomotopy Require Import ClassifyingSpace ClassifyingSpaceLoops Pi1
  ClassifyingSpaceFunctor ClassifyingSpaceHom ClassifyingSpaceAdjoint.

Local Open Scope pointed_scope.

(** * 1. The bouquet *)

Definition Bouquet (S : Type) : pType := [Susp (S + Unit), North].

Example Bouquet_point (S : Type) : point (Bouquet S) = North := idpath.

Global Instance isconnected_bouquet (S : Type) : IsConnected 0 (Bouquet S).
Proof.
  rapply isconnected_susp. apply contr_inhabited_hprop; [exact _ | exact (tr (inr tt))].
Qed.

Definition bouquet_loop {S : Type} (s : S) : loops (Bouquet S)
  := merid (inl s) @ (merid (inr tt))^.

Example bouquet_loop_unfold {S : Type} (s : S)
  : bouquet_loop s = merid (inl s) @ (merid (inr tt))^ := idpath.

(** * 2. Pointed maps out of a bouquet *)

(** The path algebra of the merid case below. *)
Lemma path_cancel_loop {A : Type} {n y z : A} (p : n = z) (a b : n = y)
  : ((p^ @ ((a @ b^) @ p))^ @ p^) @ a = p^ @ b.
Proof. destruct b, p. cbn. rewrite !concat_p1, concat_1p. apply concat_Vp. Qed.

Section Maps.

  Context `{Funext} (S : Type) (Y : pType).

  Definition bouquet_loops (g : Bouquet S ->* Y) (s : S) : loops Y
    := loops_fun g (bouquet_loop s).

  Example bouquet_loops_apply (g : Bouquet S ->* Y) (s : S)
    : bouquet_loops g s = (point_eq g)^ @ (ap g (bouquet_loop s) @ point_eq g) := idpath.

  Definition bouquet_rec (l : S -> loops Y) : Bouquet S ->* Y
    := Build_pMap (Susp_rec (point Y) (point Y)
                     (fun a => match a with inl s => l s | inr _ => idpath end))
         idpath.

  Example bouquet_rec_south (l : S -> loops Y) : bouquet_rec l South = point Y := idpath.

  Lemma bouquet_loops_rec (l : S -> loops Y) (s : S) : bouquet_loops (bouquet_rec l) s = l s.
  Proof.
    unfold bouquet_loops, loops_fun, bouquet_loop; cbn.
    refine (concat_1p _ @ concat_p1 _ @ _).
    refine (ap_pp _ (merid (inl s)) _ @ _).
    rewrite ap_V, !Susp_rec_beta_merid. apply concat_p1.
  Qed.

  Lemma bouquet_rec_loops (g : Bouquet S ->* Y) : bouquet_rec (bouquet_loops g) = g.
  Proof.
    apply path_pforall. snapply Build_pHomotopy.
    - snapply Susp_ind.
      + exact (point_eq g)^.
      + exact ((point_eq g)^ @ ap g (merid (inr tt))).
      + intro a. refine (transport_paths_FlFr _ _ @ _). rewrite Susp_rec_beta_merid.
        destruct a as [s | []]; cbn.
        * unfold bouquet_loops, loops_fun, bouquet_loop. rewrite ap_pp, ap_V.
          apply path_cancel_loop.
        * apply whiskerR. apply concat_1p.
    - exact (concat_1p _)^.
  Qed.

  Definition equiv_bouquet_loops : (Bouquet S ->* Y) <~> (S -> loops Y)
    := equiv_adjointify bouquet_loops bouquet_rec
         (fun l => path_forall _ _ (bouquet_loops_rec l)) bouquet_rec_loops.

  Example equiv_bouquet_loops_apply (g : Bouquet S ->* Y) (s : S)
    : equiv_bouquet_loops g s = loops_fun g (bouquet_loop s) := idpath.

End Maps.

(** * 3. The fundamental group *)

Section Pi1Bouquet.

  Context `{ua : Univalence} (S : Type).

  Local Notation grouphom G H
    := {f : group_carrier G -> group_carrier H & IsGroupHom (group_op G) (group_op H) f}.

  (** Homomorphisms out of [π_1 (Bouquet S)] are the maps out of [S]. *)
  Definition equiv_pi1bouquet_rec (G : Group) : grouphom (Pi1 (Bouquet S)) G <~> (S -> G)
    := equiv_postcompose' (equiv_g_loops_bg (G := G))^-1
         oE equiv_bouquet_loops S (pClassifyingSpace G)
         oE equiv_bg_pi1_adjoint (Bouquet S) G.

  (** The adjunct of [f] is [B f] after the unit [X ->* B (π_1 X)]. *)
  Lemma equiv_bg_pi1_adjoint_bouquet {G : Group} (f : grouphom (Pi1 (Bouquet S)) G)
    : equiv_bg_pi1_adjoint (Bouquet S) G f
      = bg_fmap f.1 (IsGroupHom0 := f.2) o* pmap_to_pclassifyingspace_pi1 (Bouquet S).
  Proof. destruct f as [f hf]. reflexivity. Qed.

  (** Naturality in [G]: the adjunct of [k o f] is [B k] after that of [f]. *)
  Lemma equiv_bg_pi1_adjoint_compose {G K : Group} (f : grouphom (Pi1 (Bouquet S)) G)
    (k : G -> K) `{!IsGroupHom (group_op G) (group_op K) k}
    : equiv_bg_pi1_adjoint (Bouquet S) K (k o f.1; isgrouphom_compose f.1 k (IsGroupHom0 := f.2))
      = bg_fmap k o* equiv_bg_pi1_adjoint (Bouquet S) G f.
  Proof.
    refine (equiv_bg_pi1_adjoint_bouquet _ @ _
            @ ap (fun h => bg_fmap k o* h) (equiv_bg_pi1_adjoint_bouquet f)^).
    refine (ap (fun h => h o* _) (path_pforall (bg_fmap_compose f.1 k (IsGroupHom0 := f.2))) @ _).
    apply path_pforall. apply pmap_compose_assoc.
  Qed.

  Example equiv_pi1bouquet_rec_apply {G : Group} (f : grouphom (Pi1 (Bouquet S)) G) (s : S)
    : equiv_pi1bouquet_rec G f s
      = bloop^-1 (bouquet_loops S _ (equiv_bg_pi1_adjoint (Bouquet S) G f) s)
    := idpath.

  Lemma equiv_pi1bouquet_rec_natural {G K : Group} (f : grouphom (Pi1 (Bouquet S)) G)
    (k : G -> K) `{!IsGroupHom (group_op G) (group_op K) k} (s : S)
    : equiv_pi1bouquet_rec K (k o f.1; isgrouphom_compose f.1 k (IsGroupHom0 := f.2)) s
      = k (equiv_pi1bouquet_rec G f s).
  Proof.
    refine (equiv_pi1bouquet_rec_apply _ s @ _ @ ap k (equiv_pi1bouquet_rec_apply f s)^).
    unfold bouquet_loops.
    refine (ap (fun g : Bouquet S ->* pClassifyingSpace K => bloop^-1 (loops_fun g (bouquet_loop s)))
              (equiv_bg_pi1_adjoint_compose f k) @ _).
    refine (ap (@bloop K)^-1 (loops_fun_compose (bg_fmap k)
              (equiv_bg_pi1_adjoint (Bouquet S) G f) (bouquet_loop s)) @ _).
    apply bloop_inv_natural.
  Qed.

  (** The generators: the images of the identity of [π_1]. *)
  Definition pi1bouquet_incl : S -> Pi1 (Bouquet S)
    := equiv_pi1bouquet_rec (Pi1 (Bouquet S)) (idmap; isgrouphom_id _).

  Example pi1bouquet_incl_apply (s : S)
    : pi1bouquet_incl s
      = bloop^-1 (loops_fun (equiv_bg_pi1_adjoint (Bouquet S) (Pi1 (Bouquet S))
                               (idmap; isgrouphom_id _)) (bouquet_loop s))
    := idpath.

  (** So every homomorphism out of [π_1 (Bouquet S)] is determined by
      its values on the generators. *)
  Lemma equiv_pi1bouquet_rec_incl {G : Group} (f : grouphom (Pi1 (Bouquet S)) G)
    : equiv_pi1bouquet_rec G f = f.1 o pi1bouquet_incl.
  Proof.
    apply path_forall. intro s.
    refine (_ @ equiv_pi1bouquet_rec_natural (idmap; isgrouphom_id _) f.1 (IsGroupHom0 := f.2) s).
    apply (ap (fun h => equiv_pi1bouquet_rec G h s)). apply path_sigma_hprop. reflexivity.
  Qed.

  (** The fundamental group of the bouquet is the free group on [S]. *)
  Theorem grp_iso_free_group_pi1_bouquet : GroupIso (free_group S) (Pi1 (Bouquet S)).
  Proof.
    pose (phi := fg_rec (eB := group_unit (Pi1 (Bouquet S)))
                   (invB := group_inv (Pi1 (Bouquet S))) pi1bouquet_incl).
    pose (psi := (equiv_pi1bouquet_rec (free_group S))^-1 (@fg_gen S)).
    pose proof psi.2.
    assert (psi_incl : forall s, psi.1 (pi1bouquet_incl s) = fg_gen s).
    { intro s. exact (ap10 (equiv_pi1bouquet_rec_incl psi)^ s
                      @ ap10 (eisretr (equiv_pi1bouquet_rec (free_group S)) (@fg_gen S)) s). }
    (* [psi o phi] fixes the generators, so it is the identity. *)
    assert (psi_phi : forall q, psi.1 (phi q) = q).
    { intro q.
      refine (fg_rec_unique (eB := group_unit (free_group S)) (invB := group_inv (free_group S))
                (@fg_gen S) (fun q => psi.1 (phi q)) _ q
              @ (fg_rec_unique (eB := group_unit (free_group S)) (invB := group_inv (free_group S))
                   (@fg_gen S) idmap (fun _ => idpath) q)^).
      intro s. exact (ap psi.1 (fg_rec_gen _ s) @ psi_incl s). }
    (* [phi o psi] fixes [pi1bouquet_incl], so it is the identity. *)
    assert (phi_psi : forall a, phi (psi.1 a) = a).
    { pose (h := (fun a => phi (psi.1 a); isgrouphom_compose psi.1 phi)
                 : grouphom (Pi1 (Bouquet S)) (Pi1 (Bouquet S))).
      assert (p : h = (idmap; isgrouphom_id _)).
      { apply (equiv_inj (equiv_pi1bouquet_rec (Pi1 (Bouquet S)))).
        refine (equiv_pi1bouquet_rec_incl h @ _ @ (equiv_pi1bouquet_rec_incl _)^).
        apply path_forall. intro s. exact (ap phi (psi_incl s) @ fg_rec_gen _ s). }
      intro a. exact (ap10 (ap pr1 p) a). }
    exact (equiv_adjointify phi psi.1 phi_psi psi_phi; isgrouphom_fg_rec _).
  Defined. (* data: an isomorphism, computed with *)

  Lemma grp_iso_free_group_pi1_bouquet_gen (s : S)
    : grp_iso_free_group_pi1_bouquet (fg_gen s) = pi1bouquet_incl s.
  Proof. exact (fg_rec_gen _ s). Qed.

  Example grp_iso_free_group_pi1_bouquet_unit
    : grp_iso_free_group_pi1_bouquet (group_unit (free_group S)) = group_unit (Pi1 (Bouquet S))
    := idpath.

End Pi1Bouquet.
