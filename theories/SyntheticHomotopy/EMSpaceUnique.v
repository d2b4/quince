(** Uniqueness of Eilenberg–Mac Lane spaces. A pointed type [X] that is
    [n]-connected and [n+1]-truncated is [K(π_(n+1) X, n+1)]
    ([pequiv_em_connected_truncated]). At [n = 0] this is
    SyntheticHomotopy/ClassifyingSpaceHom's [B (π_1 X) ≃ X]. Above, the
    loop space of [X] is [K(π_(n+1) (loops X), n+1)] by induction, and
    [π_(n+1) (loops X)] is [π_(n+2) X], so [K(π_(n+2) X, n+2)], the
    truncated suspension of [K(π_(n+2) X, n+1)], is the truncated
    suspension of [loops X], which is the truncation of [X] by
    SyntheticHomotopy/HopfCounit's [pequiv_ptr_psusp_loops], which is
    [X].

    Re-proved from Coq-HoTT (commit fd312335), module Homotopy.EMSpace,
    lines 324–350 ([pequiv_em_connected_truncated]); the Coq-HoTT
    contributors. Upstream's [emap (pTr n.+2 o psusp)] is
    [pequiv_ptr_psusp_fun] here, and [emap (K' n.+1)] of
    [groupiso_pi_loops] is SyntheticHomotopy/EMSpaceFunctor's
    [pequiv_em_fmap] of SyntheticHomotopy/PiSpheres' [grp_iso_pi1_pequiv]
    at SyntheticHomotopy/LoopsFunctor's [pequiv_iloops_unfold].
    [path_pmap_pi_connected], which needs that pointed maps of
    Eilenberg–Mac Lane spaces are homomorphisms, is section 31's
    Homotopy groups (d2b).

    Contents:
    1. Truncated suspensions of equivalences
    2. Uniqueness

    Layer: SyntheticHomotopy.
    Dependencies: SyntheticHomotopy SuspensionFunctor, EMSpace,
    EMSpaceFunctor, ClassifyingSpaceHom, HopfCounit, PointedSusp,
    JoinSusp, LoopsFunctor, HomotopyGroup, PiSpheres; Hierarchy
    Suspension, PointedTrunc, AlgebraStructures; HoTT Basics, Types,
    Pointed (Core, Loops, pEquiv), Truncations (Core, Connectedness).

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From HoTT Require Import Pointed.Core Pointed.Loops Pointed.pEquiv.
From HoTT Require Import Truncations.Core Truncations.Connectedness.
From Quince.Hierarchy Require Import Suspension.
From Quince.SyntheticHomotopy Require Import SuspensionFunctor.
From Quince.Hierarchy Require Import PointedTrunc.
From Quince.Hierarchy Require Import AlgebraStructures.
From Quince.SyntheticHomotopy Require Import ClassifyingSpaceHom PointedSusp JoinSusp HopfCounit
  LoopsFunctor HomotopyGroup PiSpheres EMSpace EMSpaceFunctor.

Local Open Scope pointed_scope.

(** * 1. Truncated suspensions of equivalences *)

Definition pequiv_ptr_psusp_fun (k : trunc_index) {X Y : pType} (e : X <~>* Y)
  : pTr k (psusp X) <~>* pTr k (psusp Y).
Proof.
  snapply (Build_pEquiv (ptr_fmap k (psusp_fun e))).
  pose proof (equiv_isequiv (equiv_functor_susp e)).
  exact _.
Defined. (* data: the equivalence *)

Example pequiv_ptr_psusp_fun_tr (k : trunc_index) {X Y : pType} (e : X <~>* Y)
  (s : psusp X)
  : pequiv_ptr_psusp_fun k e (tr s) = tr (functor_susp e s) := idpath.

(** * 2. Uniqueness *)

Definition pequiv_em_connected_truncated `{Univalence} (X : pType) (n : nat)
  `{isC : IsConnected n X} `{isT : IsTrunc n.+1 X}
  : K(pi_group n X, S n) <~>* X.
Proof.
  revert X isC isT; induction n as [|n IH]; intros X isC isT.
  1: exact (pequiv_pclassifyingspace_pi1 X).
  refine ((pequiv_ptr (n := n.+2))^-1* o*E _).
  refine (pequiv_ptr_psusp_loops X n o*E _).
  refine (pequiv_ptr_psusp_fun _ _).
  refine (IH (loops X) _ _ o*E _).
  exact (pequiv_em_fmap (S n) (grp_iso_pi1_pequiv (pequiv_iloops_unfold n X))).
Defined. (* data: the equivalence *)

(** At [n = 0] it is [B (π_1 X) ≃ X]. *)
Example pequiv_em_connected_truncated_zero `{Univalence} (X : pType)
  `{IsConnected 0 X} `{IsTrunc 1 X} (b : K(pi_group 0 X, 1))
  : pequiv_em_connected_truncated X 0 b = pequiv_pclassifyingspace_pi1 X b := idpath.
