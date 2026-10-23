(** The loop–suspension adjunction. The unit and counit of
    SyntheticHomotopy/PointedSusp satisfy the triangle identities up to
    pointed homotopy, so [f ↦ ploops_fun f o* loop_susp_unit A] is a
    pointed equivalence [(psusp A ->** B) <~>* (A ->** loops B)], with
    inverse [g ↦ loop_susp_counit B o* psusp_fun g], natural in [A] and
    in [B].

    Re-proved from Coq-HoTT (commit fd312335), module Pointed.pSusp,
    lines 198–end ([loop_susp_triangle1] to
    [natequiv_loop_susp_adjoint_r]); the Coq-HoTT contributors. The
    module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), loaded by the kernel and not importable.
    Upstream's naturality in [B] is also WildCat's [Is1Natural] and
    [NatEquiv] over [opyon], which are re-prove names; here it is the
    pointed homotopy [loop_susp_adjoint_nat_r], and the functor laws are
    SyntheticHomotopy/LoopsFunctor's [ploops_fun_compose] and
    PointedSusp's [psusp_fun_compose].

    Contents:
    1. The triangle identities
    2. The adjunction
    3. Its naturality

    Layer: SyntheticHomotopy.
    Dependencies: Hierarchy Suspension; SyntheticHomotopy
    SuspensionFunctor, PointedSusp, LoopsFunctor; HoTT Basics, Types,
    Pointed (Core, Loops, pEquiv).

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From HoTT Require Import Pointed.Core Pointed.Loops Pointed.pEquiv.
From Quince.Hierarchy Require Import Suspension.
From Quince.SyntheticHomotopy Require Import SuspensionFunctor.

From Quince.SyntheticHomotopy Require Import LoopsFunctor PointedSusp.

Local Open Scope path_scope.
Local Open Scope pointed_scope.

(** * 1. The triangle identities *)

Definition loop_susp_triangle1 (X : pType)
  : ploops_fun (loop_susp_counit X) o* loop_susp_unit (loops X)
  ==* pmap_idmap.
Proof.
  snapply Build_pHomotopy.
  - intros p; cbn.
    lhs napply concat_1p; lhs napply concat_p1.
    lhs napply (ap_pV _ (merid p) _).
    lhs napply (Susp_rec_beta_merid _ @@ inverse2 (Susp_rec_beta_merid _)).
    apply concat_p1.
  - simpl.
    do 2 rhs napply concat_p1.
    rhs napply (ap_compose (fun p => ap _ p @ 1) _ (concat_pV _)).
    rhs_V napply (concat_1p_1 _ _).
    apply whiskerL.
    rhs napply (ap_compose _ (fun q => q @ 1) (concat_pV _)).
    rhs_V napply concat_p1_1.
    apply whiskerL.
    exact (ap_ap_concat_pV _ _ _ (Susp_rec_beta_merid pt)).
Defined. (* data: a pointed homotopy *)

Definition loop_susp_triangle2 (X : pType)
  : loop_susp_counit (psusp X) o* psusp_fun (loop_susp_unit X)
  ==* pmap_idmap.
Proof.
  simple refine (Build_pHomotopy _ _);
  [ simple refine (Susp_ind _ _ _ _) | ]; try reflexivity; cbn.
  - exact (merid (point X)).
  - intros x.
    rewrite transport_paths_FlFr, ap_idmap, ap_compose.
    rewrite Susp_rec_beta_merid.
    apply moveR_pM; rewrite concat_p1.
    refine (inverse2 (Susp_rec_beta_merid _) @ _).
    rewrite inv_pp, inv_V; reflexivity.
Qed.

(** * 2. The adjunction *)

Section Adjunction.

  Context `{Funext}.

  Local Definition ploops_fun_compose' {X Y Z : pType} (g : Y ->* Z) (f : X ->* Y)
    : ploops_fun (g o* f) ==* ploops_fun g o* ploops_fun f
    := phomotopy_path (ploops_fun_compose g f).

  Lemma ploops_fun_pconst {X Y : pType}
    : ploops_fun (@pconst X Y) ==* pconst.
  Proof.
    snapply Build_pHomotopy.
    - intro p; cbn.
      exact (concat_1p _ @ concat_p1 _ @ ap_const p _).
    - reflexivity.
  Qed.

  Lemma pconst_compose {X Y Z : pType} (f : X ->* Y)
    : (@pconst Y Z) o* f ==* pconst.
  Proof.
    snapply Build_pHomotopy.
    - reflexivity.
    - cbn. exact (concat_p1 _ @ concat_p1 _ @ ap_const _ _)^.
  Qed.

  Definition loop_susp_adjoint (A B : pType)
    : (psusp A ->** B) <~>* (A ->** loops B).
  Proof.
    snapply Build_pEquiv'.
    - refine (equiv_adjointify
                (fun f => ploops_fun f o* loop_susp_unit A)
                (fun g => loop_susp_counit B o* psusp_fun g) _ _).
      + intros g. apply path_pforall.
        lhs' exact (pmap_prewhisker _ (ploops_fun_compose' _ _)).
        lhs' apply pmap_compose_assoc.
        lhs' exact (pmap_postwhisker _ (loop_susp_unit_natural g)^* ).
        lhs_V' apply pmap_compose_assoc.
        lhs' exact (pmap_prewhisker g (loop_susp_triangle1 B)).
        apply pmap_postcompose_idmap.
      + intros f. apply path_pforall.
        lhs' exact (pmap_postwhisker _ (psusp_fun_compose _ _)).
        lhs_V' apply pmap_compose_assoc.
        lhs' exact (pmap_prewhisker _ (loop_susp_counit_natural f)^* ).
        lhs' apply pmap_compose_assoc.
        lhs' exact (pmap_postwhisker f (loop_susp_triangle2 A)).
        apply pmap_precompose_idmap.
    - apply path_pforall.
      unfold equiv_adjointify, equiv_fun.
      lhs' exact (pmap_prewhisker _ ploops_fun_pconst).
      apply pconst_compose.
  Defined. (* computes: in loop_susp_adjoint_apply *)

  Example loop_susp_adjoint_apply (A B : pType) (f : psusp A ->* B)
    : loop_susp_adjoint A B f = ploops_fun f o* loop_susp_unit A := idpath.

  (** * 3. Its naturality *)

  Definition loop_susp_adjoint_nat_r (A B B' : pType)
    (f : psusp A ->* B) (g : B ->* B')
    : loop_susp_adjoint A B' (g o* f)
      ==* ploops_fun g o* loop_susp_adjoint A B f.
  Proof.
    cbn.
    rhs_V' apply pmap_compose_assoc.
    apply pmap_prewhisker.
    exact (ploops_fun_compose' g f).
  Defined. (* data: a pointed homotopy *)

  Definition loop_susp_adjoint_nat_l (A A' B : pType)
    (f : A ->* loops B) (g : A' ->* A)
    : (loop_susp_adjoint A' B)^-1 (f o* g)
      ==* (loop_susp_adjoint A B)^-1 f o* psusp_fun g.
  Proof.
    cbn.
    rhs' apply pmap_compose_assoc.
    apply pmap_postwhisker.
    exact (psusp_fun_compose f g).
  Defined. (* data: a pointed homotopy *)

End Adjunction.
