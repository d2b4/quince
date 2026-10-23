(** The loop identification of Eilenberg–Mac Lane spaces is natural.
    At positive levels [pequiv_loops_em_em], built from Licata–Finster
    and Freudenthal, is the loop–suspension unit followed by the loops
    of the truncation map ([loops_em_em_ptr_unit]), which makes its
    naturality in the group visible: [K(f, n+1)] on loops is [K(f, n)]
    under the identifications ([em_fmap_loops_natural]). Hence [K(f, n+1)]
    acts on [π_(n+1)] as [f] under [grp_iso_g_pi_em] ([pi_em_fmap]).

    Re-proved from Coq-HoTT (commit fd312335), module Homotopy.EMSpace,
    lines 156–222; the Coq-HoTT contributors. Upstream's
    [ptr_loops_commutes] is stated for the kernel's [fmap loops];
    [ptr_loops_ploops] states it for SyntheticHomotopy/LoopsFunctor's
    [ploops_fun], and [ptr_natural] is [ptr_fmap_ptr] for
    SyntheticHomotopy/EMSpaceFunctor's [ptr_fmap]; [fmap2 loops] is
    [ploops_fun_homotopic]; [pbloop_natural] is
    SyntheticHomotopy/ClassifyingSpaceFunctor's [bg_fmap_loops] pointed
    in a set; [fmap_pi_loops] is [iloops_unfold_inv_natural] here, from
    LoopsFunctor's [iloops_unfold_natural].

    Contents:
    1. Truncation maps and loops
    2. The loop identification, natural
    3. Homotopy groups of [K(f, n+1)]

    Layer: SyntheticHomotopy.
    Dependencies: SyntheticHomotopy EMSpace, EMSpaceFunctor,
    ClassifyingSpaceFunctor, ClassifyingSpaceHSpace, PointedSusp,
    LoopsFunctor, Pi1, HomotopyGroup, PiSpheres; Algebra GroupHom,
    SubgroupFactor; Hierarchy Monoid, AlgebraStructures; HoTT Basics, Types, Pointed
    (Core, Loops, pEquiv, pTrunc), Truncations.Core.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From HoTT Require Import Pointed.Core Pointed.Loops Pointed.pEquiv Pointed.pTrunc.
From HoTT Require Import Truncations.Core.
From Quince.Hierarchy Require Import Monoid AlgebraStructures.
From Quince.Algebra Require Import GroupHom SubgroupFactor.
From Quince.SyntheticHomotopy Require Import ClassifyingSpaceFunctor ClassifyingSpaceHSpace
  PointedSusp LoopsFunctor Pi1 HomotopyGroup PiSpheres EMSpace EMSpaceFunctor.

Local Open Scope pointed_scope.

(** * 1. Truncation maps and loops *)

Definition ptr_loops_ploops `{Univalence} (k : trunc_index) (Y : pType)
  : ptr_loops k Y o* ptr ==* ploops_fun (@ptr k.+1 Y).
Proof.
  snapply Build_pHomotopy.
  - intro p. exact (path_Tr_commutes _ _ _ _ p @ (concat_1p _ @ concat_p1 _)^).
  - reflexivity.
Defined. (* data: a pointed homotopy *)

Definition ptr_fmap_ptr (k : trunc_index) {X Y : pType} (g : X ->* Y)
  : ptr_fmap k g o* ptr ==* ptr o* g.
Proof.
  snapply Build_pHomotopy.
  - reflexivity.
  - pointed_reduce. reflexivity.
Defined. (* data: a pointed homotopy *)

Example ptr_fmap_ptr_apply (k : trunc_index) {X Y : pType} (g : X ->* Y) (x : X)
  : ptr_fmap_ptr k g x = idpath := idpath.

Definition ploops_fun_homotopic `{Funext} {X Y : pType} {f g : X ->* Y} (h : f ==* g)
  : ploops_fun f ==* ploops_fun g
  := phomotopy_path (ap ploops_fun (path_pforall h)).

(** * 2. The loop identification, natural *)

(** At positive levels the loop identification is the unit followed by
    the loops of the truncation map. *)

Definition loops_em_em_ptr_unit `{Univalence} (A : AbGroup) (n : nat)
  : pequiv_loops_em_em A (S n)
    ==* ploops_fun ptr o* loop_susp_unit K(group_of_abgroup A, S n).
Proof.
  refine (_ @* pmap_prewhisker _ (ptr_loops_ploops _ _)).
  refine (_ @* (pmap_compose_assoc _ _ _)^*).
  napply pmap_postwhisker.
  destruct n; exact (ptr_fmap_ptr _ _).
Defined. (* data: a pointed homotopy *)

(** [K(f, n+1)] on loops is [K(f, n)]: a map of spectra. *)
Definition em_fmap_loops_natural `{Univalence} {A B : AbGroup}
  (f : group_of_abgroup A -> group_of_abgroup B)
  `{!IsGroupHom (group_op (group_of_abgroup A)) (group_op (group_of_abgroup B)) f} (n : nat)
  : ploops_fun (em_fmap (S n) f) o* pequiv_loops_em_em A n
    ==* pequiv_loops_em_em B n o* em_fmap n f.
Proof.
  destruct n as [|n].
  - snapply Build_pHomotopy.
    + exact (bg_fmap_loops f).
    + apply path_ishprop.
  - refine (pmap_postwhisker _ (loops_em_em_ptr_unit A n) @* _).
    refine (_ @* pmap_prewhisker _ (loops_em_em_ptr_unit B n)^*).
    refine ((pmap_compose_assoc _ _ _)^* @* _).
    refine (pmap_prewhisker _ (phomotopy_path (ploops_fun_compose _ _))^* @* _).
    refine (pmap_prewhisker _ (ploops_fun_homotopic (ptr_fmap_ptr _ _)) @* _).
    refine (pmap_prewhisker _ (phomotopy_path (ploops_fun_compose _ _)) @* _).
    refine (pmap_compose_assoc _ _ _ @* _).
    refine (pmap_postwhisker _ (loop_susp_unit_natural _)^* @* _).
    exact (pmap_compose_assoc _ _ _)^*.
Defined. (* data: a pointed homotopy *)

(** * 3. Homotopy groups of [K(f, n+1)] *)


Local Definition grp_iso_g_pi_em_succ `{Univalence} (A : AbGroup) (n : nat)
  (x : group_of_abgroup A)
  : grp_iso_g_pi_em A (S n) x
    = pi1_fmap (pequiv_iloops_unfold n K(group_of_abgroup A, S (S n)))^-1*
        (pi1_fmap (pequiv_iloops_fun n (pequiv_loops_em_em A (S n))) (grp_iso_g_pi_em A n x))
  := idpath.

(** The unfolding of iterated loops, inverted, is natural. *)
Local Definition iloops_unfold_inv_natural `{Funext} (n : nat) {X Y : pType} (f : X ->* Y)
  : iloops_fun (S n) f o* (pequiv_iloops_unfold n X)^-1*
    ==* (pequiv_iloops_unfold n Y)^-1* o* iloops_fun n (ploops_fun f).
Proof.
  napply moveL_pequiv_Vf.
  refine ((pmap_compose_assoc _ _ _)^* @* _).
  napply moveR_pequiv_fV.
  exact (phomotopy_path (iloops_unfold_natural n f)).
Defined. (* data: a pointed homotopy *)

Definition pi_em_fmap `{Univalence} {A B : AbGroup}
  (f : group_of_abgroup A -> group_of_abgroup B)
  `{!IsGroupHom (group_op (group_of_abgroup A)) (group_op (group_of_abgroup B)) f} (n : nat)
  : pi_group_fmap n (em_fmap (S n) f) o grp_iso_g_pi_em A n == grp_iso_g_pi_em B n o f.
Proof.
  induction n as [|n IH]; intro x.
  - exact (ap tr (bg_fmap_loops f x)).
  - lhs napply (ap _ (grp_iso_g_pi_em_succ A n x)).
    rhs napply (grp_iso_g_pi_em_succ B n (f x)).
    rhs_V napply (ap (fun y => pi1_fmap _ (pi1_fmap _ y)) (IH x)).
    generalize (grp_iso_g_pi_em A n x); intro y.
    unfold pi_group_fmap.
    lhs_V napply (ap _ (pi1_fmap_compose _ _ y)).
    lhs_V napply pi1_fmap_compose.
    rhs_V napply (ap _ (pi1_fmap_compose _ _ y)).
    rhs_V napply pi1_fmap_compose.
    napply (ap (fun h => pi1_fmap h y)).
    apply path_pforall.
    refine ((pmap_compose_assoc _ _ _)^* @* _).
    refine (pmap_prewhisker _ (iloops_unfold_inv_natural n _) @* _).
    refine (pmap_compose_assoc _ _ _ @* _).
    napply pmap_postwhisker.
    refine (phomotopy_path ((iloops_fun_compose n _ _)^
      @ ap (iloops_fun n) (path_pforall (em_fmap_loops_natural f (S n)))
      @ iloops_fun_compose n _ _)).
Defined. (* data: a homotopy *)

(** At [n = 0] it is [B f] on [bloop]. *)
Example pi_em_fmap_zero `{Univalence} {A B : AbGroup}
  (f : group_of_abgroup A -> group_of_abgroup B)
  `{!IsGroupHom (group_op (group_of_abgroup A)) (group_op (group_of_abgroup B)) f}
  (x : group_of_abgroup A)
  : pi_em_fmap f 0 x = ap tr (bg_fmap_loops f x) := idpath.
