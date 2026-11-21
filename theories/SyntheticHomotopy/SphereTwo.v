(** The 2-sphere as an iterated suspension is the kernel's [TwoSphere],
    the higher inductive type with a point [base] and a 2-loop [surf]
    ([equiv_S2_TwoSphere]). The map [S2_to_TwoSphere] suspends twice,
    sending the inner meridian over [North] to [surf]; its inverse sends
    [surf] to the 2-loop of the meridians. The section proof is the
    longer of the two: it moves [surf] through [ap] of both maps with
    the naturality of [concat_Ap] and the beta rules of both
    suspensions.

    Re-proved from Coq-HoTT (commit fd312335), module Spaces.Spheres,
    lines 120–244; the Coq-HoTT contributors. The module is outside the
    closed core of Coq-HoTT (docs/standards/kernel.md).

    Contents:
    1. The two maps
    2. The equivalence

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Spaces.Spheres (lines 120–244:
    S2_to_TwoSphere, TwoSphere_to_S2, issect_TwoSphere_to_S2,
    issect_S2_to_TwoSphere, equiv_S2_TwoSphere); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 114 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Spaces.TwoSphere.
From Quince.Hierarchy Require Import Suspension.
From Quince.SyntheticHomotopy Require Import Spheres.

Local Open Scope path_scope.

(** * 1. The two maps *)

Definition S2_to_TwoSphere : (Sphere 2) -> TwoSphere.
Proof.
  apply (Susp_rec base base).
  apply (Susp_rec (idpath base) (idpath base)).
  apply (Susp_rec surf (idpath (idpath base))).
  exact Empty_rec.
Defined. (* computes: S2_to_TwoSphere_South reduces through it *)

Definition TwoSphere_to_S2 : TwoSphere -> (Sphere 2).
Proof.
  apply (TwoSphere_rec (Sphere 2) North).
  refine (transport (fun x => x = x) (concat_pV (merid North)) _).
  exact (((ap (fun u => merid u @ (merid North)^)
               (merid North @ (merid South)^)))).
Defined. (* computes: TwoSphere_to_S2_base reduces through it *)

Example TwoSphere_to_S2_base : TwoSphere_to_S2 base = North
  := idpath.

Example S2_to_TwoSphere_South : S2_to_TwoSphere South = base
  := idpath.

(** * 2. The equivalence *)

Definition issect_TwoSphere_to_S2 : S2_to_TwoSphere o TwoSphere_to_S2 == idmap.
Proof.
  refine (TwoSphere_ind _ 1 _).
  rhs_V rapply concat_p1.
  rhs exact (@concat_Ap (base = base) _ _
                          (fun p => (p^ @ ap S2_to_TwoSphere (ap TwoSphere_to_S2 p))^)
                          (fun x =>
                             (transport_paths_FFlr x 1)
                               @ ap (fun u => u @ x) (concat_p1 _)
                               @ ap (fun w => _ @ w) (inv_V x)^
                               @ (inv_pp _ _)^)
                          1 1 surf).
  rhs rapply concat_1p.
  rhs exact (ap_compose (fun p => p^ @ ap S2_to_TwoSphere (ap TwoSphere_to_S2 p))
                          inverse
                          surf).
  refine (@ap _ _ (ap inverse) 1 _ _).
  rhs_V rapply concat2_ap_ap.
  rhs exact (ap (fun w => inverse2 surf @@ w)
                  (ap_compose (ap TwoSphere_to_S2) (ap S2_to_TwoSphere) surf)).
  lhs_V exact (concat_Vp_inverse2 _ _ surf).
  lhs rapply concat_p1.
  refine (ap (fun p : 1 = 1 => inverse2 surf @@ p) _).

  symmetry. lhs refine ((ap (ap (ap S2_to_TwoSphere))
                        (TwoSphere_rec_beta_surf (Sphere 2) North _))).
  lhs refine (ap_transport (concat_pV (merid North))
                        (fun z => @ap _ _ _ z z)
                        (ap (fun u => merid u @ (merid North)^)
                            (merid North @ (merid South)^))).

  lhs_V exact (ap (transport (fun z => ap S2_to_TwoSphere z = ap S2_to_TwoSphere z)
                      (concat_pV (merid North)))
               (ap_compose (fun u => merid u @ (merid North)^) (ap S2_to_TwoSphere)
                           (merid North @ (merid South)^))).
  transport_paths FlFr; symmetry.
  lhs_V refine (1 @@ ap_ap_concat_pV _ _ _ (Susp_rec_beta_merid North)).
  simpl.
  lhs exact (concat_Ap (fun x => ap_pV S2_to_TwoSphere (merid x) (merid North)
                                  @ ((Susp_rec_beta_merid x
                                        @@ inverse2 (Susp_rec_beta_merid North))
                                       @ 1))
               (merid North @ (merid South)^)).
  f_ap.
  1: exact (ap_ap_concat_pV _ _ _ (Susp_rec_beta_merid North)).
  lhs_V exact (concat2_ap_ap (Susp_rec 1 1 (Susp_rec surf 1 Empty_rec))
                         (fun _ => 1)
                         (merid North @ (merid South)^)).
  lhs nrefine (ap (fun w => _ @@ w) (ap_const _ _)).
  lhs napply whiskerR_p1_1.
  rhs_V napply concat_p1.
  napply Susp_rec_beta_zigzag.
Defined. (* data: a homotopy, the section of the equivalence *)

Definition issect_S2_to_TwoSphere : TwoSphere_to_S2 o S2_to_TwoSphere == idmap.
Proof.
  intro x.
  refine ((Susp_rec_eta_homotopic (TwoSphere_to_S2 o S2_to_TwoSphere) x) @ _). symmetry.
  generalize dependent x.
  refine (Susp_ind _ 1 (merid North)^ _).
  intro x.
  refine ((transport_paths_FlFr (f := fun y => y) _ _) @ _).
  rewrite_moveR_Vp_p. refine ((concat_1p _) @ _).
  refine (_ @ (ap (fun w => w @ _) (ap_idmap _)^)).
  refine ((Susp_rec_beta_merid _) @ _).
  path_via (ap TwoSphere_to_S2 (ap S2_to_TwoSphere (merid x))).
  { exact (ap_compose S2_to_TwoSphere TwoSphere_to_S2 (merid x)). }
  path_via (ap TwoSphere_to_S2
               (Susp_rec 1 1 (Susp_rec surf 1 Empty_rec) x)).
  { repeat f_ap. apply Susp_rec_beta_merid. }
  symmetry. generalize dependent x.

  simple refine (Susp_ind _ (concat_pV (merid North)) _ _).
  - refine (_ @ (concat_pV (merid North))).
    exact (ap (fun w => merid w @ (merid North)^) (merid South)^).
  - intro x.
    refine ((transport_paths_FlFr (merid x) (concat_pV (merid North))) @ _).
    rewrite_moveR_Vp_p. symmetry. refine ((dpath_path_lr _ _ _)^-1 _).
    refine ((ap (transport _ _) (ap_pp _ (merid x) (merid South)^)^) @ _).
    refine (_ @ (ap_compose (Susp_rec 1 1
                              (Susp_rec surf 1
                                Empty_rec))
                            (ap TwoSphere_to_S2) (merid x))^).
    refine (_ @ (ap (ap02 TwoSphere_to_S2) (Susp_rec_beta_merid _)^)).
    symmetry. generalize dependent x.

    simple refine (Susp_ind _ _ _ _).
    + exact (TwoSphere_rec_beta_surf _ _ _).
    + refine (_ @ (ap (fun w => transport _ _ (ap _ w))
                      (concat_pV (merid South))^)).
      refine (_ @ (transport_paths_lr _ _)^).
      refine (_ @ (ap (fun w => w @ _) (concat_p1 _)^)).
      refine (concat_Vp _)^.
    + apply Empty_ind.
Defined. (* data: a homotopy, the retraction of the equivalence *)

Instance isequiv_S2_to_TwoSphere : IsEquiv (S2_to_TwoSphere) | 0.
Proof.
  apply isequiv_adjointify with TwoSphere_to_S2.
  - exact issect_TwoSphere_to_S2.
  - exact issect_S2_to_TwoSphere.
Defined. (* data: an equivalence, computed with *)

Definition equiv_S2_TwoSphere : Sphere 2 <~> TwoSphere
  := Build_Equiv _ _ _ isequiv_S2_to_TwoSphere.

(** ** Truncation and connectedness of spheres. *)


Example equiv_S2_TwoSphere_inv_base : equiv_S2_TwoSphere^-1 base = North
  := idpath.
