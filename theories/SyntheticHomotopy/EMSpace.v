(** Eilenberg–Mac Lane spaces. For a group [G], [K(G, 0)] is [G]
    pointed at its unit, [K(G, 1)] is the classifying space [B G], and
    [K(G, n+2)] is the [n+2]-truncation of the suspension of
    [K(G, n+1)] ([EilenbergMacLane]). [K(G, n)] is [n]-truncated and
    [n-1]-connected. For an abelian group [A], [K(A, n)] is the loop
    space of [K(A, n+1)] ([pequiv_loops_em_em]): at [n = 0] by
    [B]'s defining property, at [n = 1] by Licata–Finster for the
    H-space [B A], and above by Freudenthal. So [A] is the [n]-fold loop
    space of [K(A, n)] ([pequiv_loops_em_g]), [A] is [π_(n+1)] of
    [K(A, n+1)] as a group ([grp_iso_g_pi_em]), and [K(A, n)] is a
    coherent H-space ([iscohhspace_em]).

    Re-proved from Coq-HoTT (commit fd312335), module Homotopy.EMSpace,
    lines 1–110; the Coq-HoTT contributors. Upstream's [fmap (pTr _)] is
    [Trunc_functor] with its pointing path, as in
    SyntheticHomotopy/PointedSusp; [Pi n.+1 X] is
    SyntheticHomotopy/HomotopyGroup's [pi_group n X]; the abelian group
    is SyntheticHomotopy/ClassifyingSpaceHSpace's [group_of_abgroup];
    [unfold_iterated_loops'] is SyntheticHomotopy/LoopsFunctor's
    [pequiv_iloops_unfold] and [groupiso_pi_functor] is
    SyntheticHomotopy/PiSpheres' [grp_iso_pi1_pequiv].

    Contents:
    1. The spaces
    2. Truncation and connectivity
    3. Loops
    4. Homotopy groups and the H-space structure

    Layer: SyntheticHomotopy.
    Dependencies: SyntheticHomotopy SuspensionFunctor,
    PointedTruncLoops, ClassifyingSpace, ClassifyingSpaceLoops,
    ClassifyingSpaceHSpace, PointedSusp, Hopf, HSpace, HSpaceCoherent,
    LoopsFunctor, Pi1, HomotopyGroup, PiSpheres; Algebra GroupHom,
    SubgroupFactor; Hierarchy Suspension, PointedTrunc, Operations,
    Notations, Monoid, AlgebraStructures; HoTT Basics, Types, Pointed
    (Core, Loops, pEquiv), Truncations (Core, Connectedness).

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From HoTT Require Import Pointed.Core Pointed.Loops Pointed.pEquiv.
From HoTT Require Import Truncations.Core Truncations.Connectedness.
From Quince.Hierarchy Require Import Suspension.
From Quince.SyntheticHomotopy Require Import SuspensionFunctor.
From Quince.Hierarchy Require Import PointedTrunc.
From Quince.SyntheticHomotopy Require Import PointedTruncLoops.
From Quince.Hierarchy Require Import Operations Notations Monoid AlgebraStructures.
From Quince.Algebra Require Import GroupHom SubgroupFactor.
From Quince.SyntheticHomotopy Require Import ClassifyingSpace ClassifyingSpaceLoops
  ClassifyingSpaceHSpace PointedSusp HSpace HSpaceCoherent Hopf LoopsFunctor Pi1
  HomotopyGroup PiSpheres.

Local Open Scope pointed_scope.

(** * 1. The spaces *)

Fixpoint EilenbergMacLane (G : Group) (n : nat) : pType
  := match n with
     | O => [G, group_unit G]
     | S O => pClassifyingSpace G
     | S m => pTr (S m) (psusp (EilenbergMacLane G m))
     end.

Notation "'K(' G , n )" := (EilenbergMacLane G n).

Example em_two (G : Group) : K(G, 2) = pTr 2 (psusp (pClassifyingSpace G)) := idpath.

(** * 2. Truncation and connectivity *)

Global Instance istrunc_em {G : Group} {n : nat} : IsTrunc n K(G, n).
Proof.
  destruct n as [|[]]; exact _.
Defined. (* data: truncation, used by instance search *)

Global Instance isconnected_em `{Univalence} {G : Group} (n : nat)
  : IsConnected n K(G, S n).
Proof.
  induction n; exact _.
Defined. (* data: connectivity, used by instance search *)

Global Instance isconnected_em' `{Univalence} {G : Group} (n : nat)
  : IsConnected (trunc_index_pred n) K(G, n).
Proof.
  destruct n.
  - exact (is_minus_one_connected_pointed _).
  - exact (isconnected_em n).
Defined. (* data: connectivity, used by instance search *)

Global Instance is0connected_em `{Univalence} {G : Group} (n : nat)
  : IsConnected 0 K(G, S n).
Proof.
  rapply (is0connected_isconnected (trunc_index_pred (trunc_index_pred n))).
Defined. (* data: connectivity, used by instance search *)

(** * 3. Loops *)

Local Open Scope trunc_scope.

(** A variant of PointedSusp's [pequiv_ptr_loop_psusp]: only
    [n+2 <= n +2+ n] is used. *)
Local Definition pequiv_ptr_loop_psusp' `{Univalence} (X : pType) (n : nat)
  `{IsConnected n.+1 X}
  : pTr n.+2 X <~>* pTr n.+2 (loops (psusp X)).
Proof.
  snapply Build_pEquiv.
  1: exact (Build_pMap (Trunc_functor _ (loop_susp_unit X))
             (ap tr (point_eq (loop_susp_unit X)))).
  napply O_inverts_conn_map.
  napply (isconnmap_pred_add n.-2).
  rewrite 2 trunc_index_add_succ.
  exact (conn_map_loop_susp_unit n X).
Defined. (* data: the equivalence *)

(** [B G]'s defining property, pointed. *)
Definition pequiv_g_loops_bg `{Univalence} (G : Group)
  : K(G, 0) <~>* loops (pClassifyingSpace G)
  := Build_pEquiv' equiv_g_loops_bg bloop_id.

Example pequiv_g_loops_bg_apply `{Univalence} (G : Group) (g : G)
  : pequiv_g_loops_bg G g = bloop g := idpath.

Definition pequiv_loops_em_em `{Univalence} (A : AbGroup) (n : nat)
  : K(group_of_abgroup A, n) <~>* loops K(group_of_abgroup A, S n).
Proof.
  destruct n.
  1: exact (pequiv_g_loops_bg _).
  refine (ptr_loops _ _ o*E _).
  destruct n.
  1: exact (licata_finster (m := -2) (pClassifyingSpace (group_of_abgroup A))).
  refine (_ o*E pequiv_ptr (n := n.+2)).
  exact (pequiv_ptr_loop_psusp' _ _).
Defined. (* data: the equivalence *)

Example pequiv_loops_em_em_zero `{Univalence} (A : AbGroup) (a : group_of_abgroup A)
  : pequiv_loops_em_em A 0 a = bloop a := idpath.

(** Iterated loops of a pointed equivalence. *)
Definition pequiv_iloops_fun (n : nat) {X Y : pType} (e : X <~>* Y)
  : iterated_loops n X <~>* iterated_loops n Y.
Proof.
  snapply (Build_pEquiv (iloops_fun n e)).
  induction n as [|n IH]; [exact _ |].
  exact (isequiv_loops_fun (iloops_fun n e)).
Defined. (* data: the equivalence *)

Example pequiv_iloops_fun_zero {X Y : pType} (e : X <~>* Y) (x : X)
  : pequiv_iloops_fun 0 e x = e x := idpath.

Definition pequiv_loops_em_g `{Univalence} (A : AbGroup) (n : nat)
  : K(group_of_abgroup A, 0) <~>* iterated_loops n K(group_of_abgroup A, n).
Proof.
  induction n as [|n IH].
  - exact pequiv_pmap_idmap.
  - refine ((pequiv_iloops_unfold n _)^-1* o*E _ o*E IH).
    exact (pequiv_iloops_fun n (pequiv_loops_em_em A n)).
Defined. (* data: the equivalence *)

Example pequiv_loops_em_g_zero `{Univalence} (A : AbGroup) (a : group_of_abgroup A)
  : pequiv_loops_em_g A 0 a = a := idpath.

(** * 4. Homotopy groups and the H-space structure *)

(** [A] is [π_(n+1) K(A, n+1)] as a group. *)
Definition grp_iso_g_pi_em `{Univalence} (A : AbGroup) (n : nat)
  : GroupIso (group_of_abgroup A) (pi_group n K(group_of_abgroup A, S n)).
Proof.
  induction n as [|n IH].
  - exact grp_iso_g_pi1_bg.
  - refine (group_iso_compose _ IH).
    refine (group_iso_compose (grp_iso_pi1_pequiv (pequiv_iloops_unfold n _)^-1*) _).
    exact (grp_iso_pi1_pequiv (pequiv_iloops_fun n (pequiv_loops_em_em A (S n)))).
Defined. (* data: an isomorphism, computed with *)

Example grp_iso_g_pi_em_zero `{Univalence} (A : AbGroup) (a : group_of_abgroup A)
  : grp_iso_g_pi_em A 0 a = tr (bloop a) := idpath.

Definition iscohhspace_em `{Univalence} {A : AbGroup} (n : nat)
  : IsCohHSpace K(group_of_abgroup A, n).
Proof.
  napply iscohhspace_equiv_cohhspace.
  2: apply pequiv_loops_em_em.
  exact iscohhspace_loops.
Defined. (* data: the coherent H-space structure *)
