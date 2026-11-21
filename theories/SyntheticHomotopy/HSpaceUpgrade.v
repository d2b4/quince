(** Coherent H-space structures as pointed actions, and upgrading an
    H-space to a coherent one. A coherent H-space structure on [A] is a
    family of pointed maps [A ->* [A, a]] whose value at the base point
    is pointed-homotopic to the identity ([equiv_iscohhspace_ptd_action]).
    So every homogeneous type is a coherent H-space
    ([iscohhspace_homogeneous], and directly, without [Funext],
    [iscoherent_homogeneous]), and every left-invertible H-space
    structure is upgraded to a coherent one: through homogeneity, with
    a homotopic operation ([iscohhspace_hspace'],
    [iscohhspace_hspace'_beta_mu]), or keeping the operation and the
    left identity and changing the right identity
    ([iscohhspace_hspace]).

    Adapted from Coq-HoTT (commit fd312335), module
    Homotopy.HSpace.Moduli (lines 138–226 of 226); the Coq-HoTT
    contributors. The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), so it is re-proved here, with
    upstream's proofs, over HSpace's [IsHSpace] and
    [IsHomogeneousType] (upstream's [IsHomogeneous]). HSpaceModuli has
    the first part of the module.

    Contents:
    1. Coherent H-space structures as pointed actions
    2. Upgrading H-space structures
    3. Examples

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.HSpace.Moduli (lines 138–226:
    equiv_iscohhspace_ptd_action, iscohhspace_homogeneous,
    iscoherent_homogeneous, iscohhspace_hspace', iscohhspace_hspace'_beta_mu,
    iscohhspace_hspace); commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 83
    upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.SyntheticHomotopy Require Import HSpace HSpaceCoherent.

Local Open Scope pointed_scope.
Local Open Scope path_scope.
Local Open Scope hierarchy_scope.

(** * 1. Coherent H-space structures as pointed actions *)

(** A third characterization of the type of coherent H-space
    structures, shuffling the data around and using [Funext]. *)
Definition equiv_iscohhspace_ptd_action `{Funext} (A : pType)
  : IsCohHSpace A <~> { act : forall a, A ->* [A, a] & act pt ==* pmap_idmap }.
Proof.
  refine (_ oE (issig_iscohhspace A)^-1).
  unfold IsPointed.
  (* First the data on the left is shuffled into this form. *)
  equiv_via {s : {act : A -> (A -> A) & forall a, act a pt = a}
             & {h : s.1 pt == idmap & h pt = s.2 pt}}.
  1: make_equiv.
  (* Then [->*] and [==*] on the right are broken up, and a trailing
     [@ 1] handled. *)
  snapply equiv_functor_sigma'.
  - refine (equiv_functor_forall_id (fun a => issig_pmap A [A, a]) oE _).
    unfold IsPointed.
    napply equiv_sig_coind.
  - cbn.
    intros [act p]; simpl.
    refine (issig_phomotopy _ _ oE _); cbn.
    apply equiv_functor_sigma_id; intro q.
    apply equiv_concat_r; symmetry; apply concat_p1.
Defined. (* data: an equivalence, used by iscohhspace_homogeneous *)

(** Any homogeneous type is a coherent H-space. This generalizes
    [ishspace_homogeneous]. *)
Definition iscohhspace_homogeneous `{Funext} {A : pType} `{IsHomogeneousType A}
  : IsCohHSpace A.
Proof.
  apply (equiv_iscohhspace_ptd_action A)^-1.
  exists homogeneous_pt_id.
  exact homogeneous_pt_id_beta.
Defined. (* data: an H-space structure *)

(** The H-space structure of [ishspace_homogeneous] is coherent, shown
    directly and without [Funext]. *)
Definition iscoherent_homogeneous {A : pType} `{IsHomogeneousType A}
  : @IsCoherent A (ishspace_homogeneous).
Proof.
  unfold IsCoherent; cbn.
  set (f := ishomogeneous pt).
  change (eisretr f pt = ap f (moveR_equiv_V pt pt (point_eq f)^) @ point_eq f).
  rewrite <- (point_eq f).
  unfold moveR_equiv_V; simpl.
  rhs napply concat_p1.
  lhs napply (eisadj f).
  apply ap.
  symmetry; apply concat_1p.
Defined. (* data: a coherence, used by iscohhspace_hspace' *)

(** * 2. Upgrading H-space structures *)

(** Any left-invertible H-space structure, upgraded to a coherent one
    through homogeneity. This one has a prime because the direct proof
    below computes better. *)
Definition iscohhspace_hspace' (A : pType)
  `{IsHSpace A} `{forall a, IsEquiv (mult a)}
  : IsCohHSpace A.
Proof.
  snapply Build_IsCohHSpace.
  { napply ishspace_homogeneous.
    exact ishomogeneous_hspace. }
  exact iscoherent_homogeneous.
Defined. (* data: an H-space structure *)

(** The new multiplication is homotopic to the original one. *)
Definition iscohhspace_hspace'_beta_mu `{Funext} (A : pType)
  {m : IsHSpace A} `{forall a, IsEquiv (mult a)}
  : @hspace_op A (@ishspace_cohhspace A (iscohhspace_hspace' A)) = @hspace_op A m.
Proof.
  cbn.
  funext a b.
  refine (ap (mult a) _).
  apply moveR_equiv_V.
  symmetry; apply hspace_left_identity.
Defined. (* data: a path *)

(** A direct upgrade, keeping the multiplication and the left identity
    definitionally the same and changing the right identity. *)
Definition iscohhspace_hspace (A : pType)
  {m : IsHSpace A} `{forall a, IsEquiv (mult a)}
  : IsCohHSpace A.
Proof.
  snapply Build_IsCohHSpace.
  1: snapply Build_IsHSpace.
  - exact (@hspace_op A m).
  - exact (@hspace_left_identity A m).
  - intro a.
    lhs exact (ap (mult a) (hspace_right_identity pt))^.
    lhs exact (ap (mult a) (hspace_left_identity pt)).
    exact (hspace_right_identity a).
  - unfold IsCoherent; cbn.
    apply moveL_Vp.
    lhs napply concat_A1p.
    refine (_ @@ 1).
    apply (cancelR _ _ (hspace_left_identity pt)).
    symmetry; apply concat_A1p.
Defined. (* computes: the Example below reduces through it *)

(** * 3. Examples *)

(** The direct upgrade keeps the operation. *)
Example iscohhspace_hspace_op (A : pType) {m : IsHSpace A}
  `{forall a, IsEquiv (mult a)} (a b : A)
  : @mult A (@hspace_op A (ishspace_cohhspace A (iscohhspace_hspace A))) a b
    = @mult A (@hspace_op A m) a b
  := idpath.

(** The upgrade through homogeneity multiplies [a] by the preimage of
    [b] under left multiplication by the base point. *)
Example iscohhspace_hspace'_op (A : pType) {m : IsHSpace A}
  `{forall a, IsEquiv (mult a)} (a b : A)
  : @mult A (@hspace_op A (ishspace_cohhspace A (iscohhspace_hspace' A))) a b
    = a * (mult (point A))^-1 b
  := idpath.
