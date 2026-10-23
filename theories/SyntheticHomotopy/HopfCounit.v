(** The fibre of the loop–suspension counit. Since [loops X] is an
    H-space under concatenation, its Hopf construction has total space
    [loops X * loops X]; the fibre of
    [loop_susp_counit X : psusp (loops X) ->* X] over the point is that
    total space, up to the automorphism of [psusp (loops X)] that
    inverts loops ([pequiv_pfiber_loops_susp_counit_join]). So for an
    [n+1]-connected [X] the counit is [n +2+ n]-connected
    ([conn_map_loop_susp_counit]), and an equivalence on
    [n+2]-truncations ([pequiv_ptr_psusp_loops]).

    Re-proved from Coq-HoTT (commit fd312335), module Homotopy.Hopf,
    lines 138–198; the Coq-HoTT contributors. Upstream's
    [emap psusp (equiv_path_inverse _ _)] is SyntheticHomotopy/JoinSusp's
    [equiv_functor_susp] of the inversion, and [fmap (pTr _)] is
    [Trunc_functor] with its pointing path, as in
    SyntheticHomotopy/PointedSusp; the fibre is Hierarchy/PointedFiber's
    [pfiber].

    Contents:
    1. The fibre of the counit as a join
    2. The connectivity of the counit

    Layer: SyntheticHomotopy.
    Dependencies: SyntheticHomotopy SuspensionFunctor, Hopf, HSpace,
    HSpaceHomotopy, PointedSusp, JoinCore, JoinTrunc, JoinSusp;
    Hierarchy Suspension, PointedTrunc, Operations, Notations,
    PointedFiber; HoTT Basics, Types, Pointed (Core, Loops, pEquiv),
    Truncations (Core, Connectedness).

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From HoTT Require Import Pointed.Core Pointed.Loops Pointed.pEquiv.

From HoTT Require Import Truncations.Core Truncations.Connectedness.
From Quince.Hierarchy Require Import Suspension.
From Quince.SyntheticHomotopy Require Import SuspensionFunctor.
From Quince.Hierarchy Require Import PointedTrunc.
From Quince.Hierarchy Require Import Operations Notations PointedFiber.
From Quince.SyntheticHomotopy Require Import HSpace HSpaceHomotopy PointedSusp JoinCore JoinTrunc
  JoinSusp Hopf.

Local Open Scope pointed_scope.
Local Open Scope trunc_scope.

(** * 1. The fibre of the counit as a join *)

Definition pequiv_pfiber_loops_susp_counit_join `{Univalence} (X : pType)
  : pfiber (loop_susp_counit X) <~>* pjoin (loops X) (loops X).
Proof.
  snrefine (pequiv_hopf_total_join (loops X) o*E _).
  2: exact ishspace_loops.
  2,3: exact _.
  snapply Build_pEquiv'.
  { snapply equiv_functor_sigma'.
    1: exact (equiv_functor_susp (equiv_path_inverse _ _)).
    snapply Susp_ind; hnf.
    1,2: reflexivity.
    intros p.
    napply path_equiv.
    funext q.
    simpl.
    lhs rapply (transport_equiv (merid p) _ q).
    simpl.
    lhs napply ap.
    { lhs napply transport_paths_Fl.
      napply whiskerR.
      { lhs napply (ap inverse (ap_V _ _)).
        lhs rapply inv_V.
        apply Susp_rec_beta_merid. } }
    lhs napply (transport_idmap_ap _ (merid p)).
    lhs napply (transport2 idmap).
    { lhs napply ap_compose.
      lhs napply ap.
      1: apply functor_susp_beta_merid.
      apply Susp_rec_beta_merid. }
    lhs napply transport_path_universe.
    apply concat_V_pp. }
  reflexivity.
Defined. (* data: a pointed equivalence *)

(** * 2. The connectivity of the counit *)

(** For an [n+1]-connected [X] the counit is [n +2+ n]-connected, its
    fibres being joins of [n]-connected loop spaces. *)
Global Instance conn_map_loop_susp_counit `{Univalence}
  {n : trunc_index} (X : pType) `{IsConnected n.+1 X}
  : IsConnMap (n +2+ n) (loop_susp_counit X).
Proof.
  destruct n.
  - intro x; hnf; exact _.
  - snapply (conn_point_elim (-1)).
    + exact (isconnected_pred_add' n 0 _).
    + exact _.
    + napply (isconnected_equiv' _ _ (pequiv_pfiber_loops_susp_counit_join X)^-1).
      napply isconnected_join; exact _.
Defined. (* data: connectivity, used by instance search *)

(** So the counit is an equivalence on [n+2]-truncations, as
    [n.+2 <= n +2+ n]. *)
Definition pequiv_ptr_psusp_loops `{Univalence} (X : pType) (n : nat) `{IsConnected n.+1 X}
  : pTr n.+2 (psusp (loops X)) <~>* pTr n.+2 X.
Proof.
  snapply Build_pEquiv.
  1: exact (Build_pMap (Trunc_functor _ (loop_susp_counit X))
             (ap tr (point_eq (loop_susp_counit X)))).
  napply O_inverts_conn_map.
  napply (isconnmap_pred_add n.-2).
  rewrite 2 trunc_index_add_succ.
  exact (conn_map_loop_susp_counit X).
Defined. (* data: the equivalence *)

(** On the truncation of a point it is the truncation of the counit. *)
Example pequiv_ptr_psusp_loops_tr `{Univalence} (X : pType) (n : nat) `{IsConnected n.+1 X}
  (s : psusp (loops X))
  : pequiv_ptr_psusp_loops X n (tr s) = tr (loop_susp_counit X s) := idpath.
