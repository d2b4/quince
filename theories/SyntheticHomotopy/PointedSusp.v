(** Pointed suspensions and the unit and counit of the loop–suspension
    adjunction. The suspension of a type is pointed at [North]; a map
    acts on it by [functor_susp], up to pointed homotopy functorially.
    Pointed maps out of [psusp A] are pointed maps [A ->* loops B] (the
    HoTT Book, first edition, Lemma 6.5.4, p. 193, by its proof); the unit
    [loop_susp_unit X : X ->* loops (psusp X)] sends [x] to
    [merid x @ (merid pt)^], the counit
    [loop_susp_counit X : psusp (loops X) ->* X] sends a meridian to its
    loop, and both are natural. By the Freudenthal suspension theorem
    (the Book's Theorem 8.6.4, p. 287) the unit is [n +2+ n]-connected
    when [X] is [n+1]-connected, so it is an equivalence on
    [n +2+ n]-truncations.

    Re-proved from Coq-HoTT (commit fd312335), module Pointed.pSusp,
    lines 1–197 (to [loop_susp_counit_natural]); the Coq-HoTT
    contributors. The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), loaded by the kernel and not importable.
    Upstream states the action on maps as WildCat's [Is0Functor] and
    [Is1Functor] instances for pointed maps, which are re-prove names;
    here it is [psusp_fun] on any map, with its laws as pointed
    homotopies, and the loops functor is SyntheticHomotopy/LoopsFunctor's
    [ploops_fun]. The triangle identities and the adjunction are
    SyntheticHomotopy/LoopSuspAdjoint.

    Contents:
    1. The pointed suspension
    2. Its action on maps
    3. The book's adjunction
    4. The unit and its connectivity
    5. The counit

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Pointed.pSusp (lines 1–197:
    ispointed_susp, ispointed_path_susp, ispointed_path_susp', psusp,
    is0functor_psusp, is1functor_psusp,
    Book_Loop_Susp_Adjunction.loop_susp_adjoint, loop_susp_unit,
    conn_map_loop_susp_unit, pequiv_ptr_loop_psusp, loop_susp_unit_natural,
    loop_susp_counit, loop_susp_counit_natural); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 176 upstream lines; adapted.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From HoTT Require Import Pointed.Core Pointed.Loops.

From HoTT Require Import Truncations.Core Truncations.Connectedness.
From Quince.Hierarchy Require Import Suspension.
From Quince.SyntheticHomotopy Require Import SuspensionFunctor.
From Quince.Hierarchy Require Import PointedTrunc.
From Quince.SyntheticHomotopy Require Import LoopsFunctor BlakersMassey.

Local Open Scope path_scope.
Local Open Scope pointed_scope.

(** * 1. The pointed suspension *)

(** [North] is the point, an arbitrary choice. *)
Global Instance ispointed_susp {X : Type} : IsPointed (Susp X) | 0
  := North.

Global Instance ispointed_path_susp {X : Type} `{IsPointed X}
  : IsPointed (North = South :> Susp X) | 0 := merid (point X).

Global Instance ispointed_path_susp' {X : Type} `{IsPointed X}
  : IsPointed (South = North :> Susp X) | 0 := (merid (point X))^.

Definition psusp (X : Type) : pType
  := [Susp X, _].

Example psusp_point (X : Type) : point (psusp X) = North := idpath.

(** * 2. Its action on maps *)

Definition psusp_fun {X Y : Type} (f : X -> Y) : psusp X ->* psusp Y
  := Build_pMap (functor_susp f) 1.

Example psusp_fun_south {X Y : Type} (f : X -> Y)
  : psusp_fun f South = South := idpath.

(** Homotopic maps act by homotopic pointed maps. *)
Definition psusp_fun_homotopic {X Y : Type} {f g : X -> Y} (p : f == g)
  : psusp_fun f ==* psusp_fun g.
Proof.
  srapply Build_pHomotopy.
  - srapply Susp_ind.
    1,2: reflexivity.
    intro x; cbn.
    rewrite transport_paths_FlFr.
    rewrite concat_p1.
    rewrite 2 Susp_rec_beta_merid.
    destruct (p x).
    apply concat_Vp.
  - reflexivity.
Defined. (* data: a pointed homotopy *)

Definition psusp_fun_idmap (X : Type)
  : psusp_fun (idmap : X -> X) ==* pmap_idmap.
Proof.
  srapply Build_pHomotopy.
  - srapply Susp_ind; try reflexivity.
    intro x.
    refine (transport_paths_FFlr _ _ @ _).
    by rewrite ap_idmap, Susp_rec_beta_merid, concat_p1, concat_Vp.
  - reflexivity.
Defined. (* data: a pointed homotopy *)

Definition psusp_fun_compose {X Y Z : Type} (g : Y -> Z) (f : X -> Y)
  : psusp_fun (g o f) ==* psusp_fun g o* psusp_fun f.
Proof.
  srapply Build_pHomotopy.
  - srapply Susp_ind; try reflexivity; cbn.
    intros x.
    refine (transport_paths_FlFr _ _ @ _).
    rewrite concat_p1; apply moveR_Vp.
    by rewrite concat_p1, ap_compose, !Susp_rec_beta_merid.
  - reflexivity.
Defined. (* data: a pointed homotopy *)

(** * 3. The book's adjunction *)

(** The HoTT Book's proof of Lemma 6.5.4 (first edition, p. 193),
    through the recursion principle of the suspension and contractible
    based path spaces.
    Its naturality is hard to see from this proof, so the adjunction of
    SyntheticHomotopy/LoopSuspAdjoint is built from the unit and counit
    instead, as upstream's is. *)
Definition loop_susp_adjoint_book `{Funext} (A B : pType)
  : (psusp A ->* B) <~> (A ->* loops B).
Proof.
  refine (_ oE (issig_pmap (psusp A) B)^-1).
  refine (_ oE (equiv_functor_sigma_pb
               (Q := fun NSm => fst NSm.1 = point B)
               (equiv_Susp_rec A B))).
  transitivity {bp : {b:B & b = point B} & {b:B & A -> bp.1 = b} }.
  1: make_equiv.
  refine (_ oE equiv_contr_sigma _); simpl.
  refine (_ oE (equiv_sigma_contr
                 (A := {p : B & A -> point B = p})
                 (fun pm => { q : point B = pm.1 & pm.2 (point A) = q }))^-1).
  make_equiv_contr_basedpaths.
Defined. (* data: the equivalence *)

(** * 4. The unit and its connectivity *)

Definition loop_susp_unit (X : pType) : X ->* loops (psusp X)
  := Build_pMap (fun x => merid x @ (merid (point X))^) (concat_pV _).

Example loop_susp_unit_apply (X : pType) (x : X)
  : loop_susp_unit X x = merid x @ (merid pt)^ := idpath.

(** By Freudenthal the unit is [n +2+ n]-connected when [X] is
    [n+1]-connected: the HoTT Book, first edition, Theorem 8.6.4,
    p. 287, at [n+1], whose [2(n+1)] is [n +2+ n]. *)
Global Instance conn_map_loop_susp_unit `{Univalence} (n : trunc_index)
  (X : pType) `{IsConnected n.+1 X}
  : IsConnMap (n +2+ n) (loop_susp_unit X).
Proof.
  exact (conn_map_compose _ merid (equiv_concat_r (merid pt)^ _)).
Qed.

(** So it is an equivalence on [n +2+ n]-truncations. *)
Definition pequiv_ptr_loop_psusp `{Univalence} (X : pType) n `{IsConnected n.+1 X}
  : pTr (n +2+ n) X <~>* pTr (n +2+ n) (loops (psusp X)).
Proof.
  snapply Build_pEquiv.
  1: exact (ptr_fmap _ (loop_susp_unit X)).
  rapply O_inverts_conn_map.
Defined. (* data: the equivalence *)

Definition loop_susp_unit_natural {X Y : pType} (f : X ->* Y)
  : loop_susp_unit Y o* f
  ==* ploops_fun (psusp_fun f) o* loop_susp_unit X.
Proof.
  pointed_reduce.
  snapply Build_pHomotopy; cbn.
  - intros x; symmetry.
    lhs napply concat_1p; lhs napply concat_p1.
    lhs napply (ap_pV _ (merid x) (merid point0)).
    exact (Susp_rec_beta_merid _ @@ inverse2 (Susp_rec_beta_merid _)).
  - cbn. apply moveL_pV.
    rhs napply concat_1p.
    apply moveR_Vp.
    lhs napply concat_p1.
    lhs napply (ap_compose (fun p => ap _ p @ 1) _ (concat_pV _)).
    lhs_V napply concat_1p_1.
    rhs napply concat_pp_p.
    apply whiskerL.
    lhs napply (ap_compose _ (fun q => q @ 1) (concat_pV _)).
    lhs_V napply concat_p1_1.
    rhs napply concat_pp_p.
    apply whiskerL.
    symmetry.
    lhs napply concat_pp_p.
    exact (ap_ap_concat_pV _ _ _ (Susp_rec_beta_merid point0)).
Defined. (* data: a pointed homotopy *)

(** * 5. The counit *)

Definition loop_susp_counit (X : pType) : psusp (loops X) ->* X
  := Build_pMap (Susp_rec (point X) (point X) idmap) 1.

Example loop_susp_counit_south (X : pType)
  : loop_susp_counit X South = point X := idpath.

Definition loop_susp_counit_natural {X Y : pType} (f : X ->* Y)
  : f o* loop_susp_counit X
  ==* loop_susp_counit Y o* psusp_fun (ploops_fun f).
Proof.
  pointed_reduce.
  simple refine (Build_pHomotopy _ _); simpl.
  - simple refine (Susp_ind _ _ _ _); cbn; try reflexivity; intros p.
    rewrite transport_paths_FlFr, ap_compose, concat_p1.
    apply moveR_Vp.
    refine (ap_compose
              (Susp_rec North South (fun x0 => merid (1^ @ (ap f x0 @ 1))))
              (Susp_rec (point Y) (point Y) idmap) (merid p) @ _).
    do 2 rewrite Susp_rec_beta_merid.
    refine (concat_1p _ @ _). f_ap. f_ap. symmetry.
    exact (Susp_rec_beta_merid _).
  - reflexivity.
Qed.
