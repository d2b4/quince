(** [K(f, n+1)] of a surjective homomorphism is an [n]-connected map
    ([isconnmap_em_fmap]): surjective, and so are its actions on paths,
    which are [K(f, n)] under the loop identifications. And pointed maps
    [K(B, n+3) ->* K(A, n+4)] are the pointed maps
    [K(B, n+2) ->* K(A, n+3)] ([equiv_deloop_em_pmap]), by looping
    ([equiv_deloop_em_pmap_unfold]): the [(n+4)]-truncated suspension of
    [K(B, n+2)] is already [(n+3)]-truncated, its [π_(n+4)] vanishing
    because the loop–suspension unit is surjective on [π_(n+3)], so maps
    out of [K(B, n+3)] are maps out of the suspension, which are maps
    into the loop space [K(A, n+3)]. Upstream calls this an instance of
    the stabilization theorem of Buchholtz, van Doorn and Rijke.

    Re-proved from Coq-HoTT (commit fd312335), module Homotopy.EMSpace,
    lines 246–269 and 384–468; the Coq-HoTT contributors. Upstream's
    [fmap (K' n.+1)] is SyntheticHomotopy/EMSpaceFunctor's [em_fmap],
    [isconnmap_fmap_pclassifyingspace] is
    SyntheticHomotopy/ClassifyingSpaceAdjoint's [isconnmap_bg_fmap_surj],
    [groupiso_pi_loops] is SyntheticHomotopy/WhiteheadsPrinciple's
    [pi_pset_unfold], and the homotopy groups along connected maps are
    SyntheticHomotopy/HomotopyGroupConnMap's; [ptr_natural] with
    [cate_moveR_Ve] is the kernel's [moveR_pequiv_Vf] and a pointwise
    reflexivity; [fmap2 loops] is [ploops_fun_homotopic].

    Contents:
    1. [K(f, n+1)] of a surjection
    2. Delooping pointed maps of Eilenberg–Mac Lane spaces

    Layer: SyntheticHomotopy.
    Dependencies: SyntheticHomotopy SuspensionFunctor, EMSpace,
    EMSpaceFunctor, EMSpaceNatural, HomotopyGroupConnMap, HomotopyGroup,
    WhiteheadsPrinciple, ClassifyingSpaceAdjoint,
    ClassifyingSpaceHSpace, PointedSusp, LoopSuspAdjoint, LoopsFunctor;
    Algebra GroupHom; Hierarchy Suspension, PointedTrunc, Monoid,
    AlgebraStructures; HoTT Basics, Types, Pointed (Core, Loops,
    pEquiv), Truncations (Core, Connectedness, SeparatedTrunc),
    Modalities (ReflectiveSubuniverse, Descent).

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From HoTT Require Import Pointed.Core Pointed.Loops Pointed.pEquiv.
From HoTT Require Import Truncations.Core Truncations.Connectedness Truncations.SeparatedTrunc.
From HoTT Require Import Modalities.ReflectiveSubuniverse Modalities.Descent.
From Quince.Hierarchy Require Import Suspension.
From Quince.SyntheticHomotopy Require Import SuspensionFunctor.
From Quince.Hierarchy Require Import PointedTrunc.
From Quince.Hierarchy Require Import Monoid AlgebraStructures.
From Quince.Algebra Require Import GroupHom.
From Quince.SyntheticHomotopy Require Import ClassifyingSpaceAdjoint ClassifyingSpaceHSpace
  PointedSusp LoopSuspAdjoint LoopsFunctor HomotopyGroup WhiteheadsPrinciple
  HomotopyGroupConnMap EMSpace EMSpaceFunctor EMSpaceNatural.

Local Open Scope pointed_scope.

(** * 1. [K(f, n+1)] of a surjection *)

Section Surj.

  Context `{Univalence} {A B : AbGroup}.

  Local Notation G := (group_of_abgroup A).
  Local Notation G' := (group_of_abgroup B).

  (** Surjectivity of the map and of its [ap]s reduce to the level
      below through the loop identifications. *)
  Global Instance isconnmap_em_fmap (f : G -> G')
    `{!IsGroupHom (group_op G) (group_op G') f} `{!IsSurjection f} (n : nat)
    : IsConnMap n (em_fmap (S n) f).
  Proof.
    induction n as [|n IHn].
    - exact (isconnmap_bg_fmap_surj f).
    - snapply isconnmap_isconnmap_ap_surj.
      + rapply (isconnmap_isconnected (-1)).
      + assert (c : IsConnMap n (ploops_fun (em_fmap (S (S n)) f))).
        { refine (conn_map_homotopic _
            ((pequiv_loops_em_em B (S n) o* em_fmap (S n) f)
             o* (pequiv_loops_em_em A (S n))^-1*) _
            (fun p => (moveL_pequiv_fV _ _ _ (em_fmap_loops_natural f (S n)))^* p) _). }
        rapply (conn_point_elim (-1) (A:=K(G, S (S n)))).
        rapply (conn_point_elim (-1) (A:=K(G, S (S n)))).
        intro q.
        pose (e2 := equiv_concat_l (point_eq (em_fmap (S (S n)) f))^ _
                    oE equiv_concat_r (point_eq (em_fmap (S (S n)) f)) _).
        exact (isconnected_equiv' n _
                 (equiv_functor_sigma_id (fun p => equiv_ap e2 _ _))^-1%equiv
                 (c _)).
  Qed.

End Surj.

(** * 2. Delooping pointed maps of Eilenberg–Mac Lane spaces *)

Section Deloop.

  Context `{Univalence} (B A : AbGroup) (n : nat).

  Local Notation G := (group_of_abgroup B).
  Local Notation G' := (group_of_abgroup A).

  (** [π_(n+4)] of the suspension of [K(B, n+2)] vanishes: it is
      [π_(n+3)] of the loop space, the image of the trivial
      [π_(n+3) K(B, n+2)] under a surjection. *)
  Local Instance contr_pi_psusp_em : Contr (pi_pset (S (S (S (S n)))) (psusp K(G, S (S n)))).
  Proof.
    nrefine (contr_equiv' (pi_pset (S (S (S n))) (loops (psusp K(G, S (S n))))) _).
    1: exact (Build_Equiv _ _ (pi_pset_unfold _ _) _)^-1%equiv.
    napply (contr_trunc_conn 0); only 1: exact _.
    pose (fu := pi_fmap (S (S (S n))) (loop_susp_unit K(G, S (S n)))).
    napply (OO_isconnected_from_conn_map 0 (Tr (-1)) fu).
    1, 2: exact _.
    - napply isconnected_contr.
      rapply contr_pi_succ_istrunc.
    - apply (issurj_pi_connmap (S (S n))).
      napply (isconnmap_pred_add n.-2).
      rewrite 2 trunc_index_add_succ.
      exact (@conn_map_loop_susp_unit _ n K(G, S (S n)) (isconnected_em (S n))).
  Qed.

  (** So the [(n+4)]-truncated suspension is [(n+3)]-truncated. *)
  Local Instance istrunc_ptr_psusp_em
    : IsTrunc (S (S (S n))) (pTr (S (S (S (S n)))) (psusp K(G, S (S n)))).
  Proof.
    napply (istrunc_contr_pi (S (S (S n)))).
    1: rapply isconnected_trunc; rapply isconnected_susp.
    1: exact _.
    exact (contr_equiv' _ (pequiv_pi_Tr (S (S (S (S n)))) (psusp K(G, S (S n))))).
  Qed.

  (** [K(B, n+3)] is its [(n+3)]-truncation. *)
  Local Definition pequiv_ptr_ptr_psusp_em
    : K(G, S (S (S n))) <~>* pTr (S (S (S n))) (pTr (S (S (S (S n)))) (psusp K(G, S (S n)))).
  Proof.
    snapply Build_pEquiv'.
    - rapply equiv_O_functor_to_O_O_leq.
    - reflexivity.
  Defined. (* data: the equivalence *)

  Example pequiv_ptr_ptr_psusp_em_tr (x : psusp K(G, S (S n)))
    : pequiv_ptr_ptr_psusp_em (tr x) = tr (tr x) := idpath.

  Local Definition pequiv_ptr_psusp_em
    : pTr (S (S (S (S n)))) (psusp K(G, S (S n))) <~>* K(G, S (S (S n)))
    := pequiv_ptr_ptr_psusp_em^-1* o*E pequiv_ptr.

  (** The comparison commutes with the truncation maps. *)
  Local Definition tau_ptr_psusp_em
    : pequiv_ptr_psusp_em o* ptr ==* ptr.
  Proof.
    unfold pequiv_ptr_psusp_em.
    refine (pmap_compose_assoc _ _ _ @* _).
    apply moveR_pequiv_Vf.
    snapply Build_pHomotopy; reflexivity.
  Qed.

  (** Pointed maps [K(B, n+3) ->* K(A, n+4)] are pointed maps
      [K(B, n+2) ->* K(A, n+3)]. *)
  Definition equiv_deloop_em_pmap
    : (K(G, S (S (S n))) ->* K(G', S (S (S (S n)))))
      <~> (K(G, S (S n)) ->* K(G', S (S (S n))))
    := pequiv_pequiv_postcompose (pequiv_loops_em_em A (S (S (S n))))^-1*
       oE loop_susp_adjoint K(G, S (S n)) K(G', S (S (S (S n))))
       oE pequiv_ptr_rec
       oE pequiv_pequiv_precompose pequiv_ptr_psusp_em.

  Example equiv_deloop_em_pmap_apply (psi : K(G, S (S (S n))) ->* K(G', S (S (S (S n)))))
    : equiv_deloop_em_pmap psi
      = (pequiv_loops_em_em A (S (S (S n))))^-1*
          o* (ploops_fun (psi o* pequiv_ptr_psusp_em o* ptr) o* loop_susp_unit K(G, S (S n)))
    := idpath.

  (** The equivalence is looping, read through the loop
      identifications. *)
  Definition equiv_deloop_em_pmap_unfold (psi : K(G, S (S (S n))) ->* K(G', S (S (S (S n)))))
    : equiv_deloop_em_pmap psi
      ==* (pequiv_loops_em_em A (S (S (S n))))^-1*
          o* (ploops_fun psi o* pequiv_loops_em_em B (S (S n))).
  Proof.
    rewrite equiv_deloop_em_pmap_apply.
    napply pmap_postwhisker.
    refine (_ @* pmap_postwhisker _ (loops_em_em_ptr_unit B (S n))^*).
    refine (_ @* pmap_compose_assoc _ _ _).
    refine (pmap_prewhisker _ (_ @* phomotopy_path (ploops_fun_compose _ _))).
    apply ploops_fun_homotopic.
    exact (pmap_compose_assoc psi _ ptr @* pmap_postwhisker psi tau_ptr_psusp_em).
  Qed.

End Deloop.
