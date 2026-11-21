(** The wild category of successor structures. Its morphisms are the
    maps commuting with the successors ([ssForall] of a constant
    family), its 2-cells their homotopies commuting with the successor
    paths ([ssHomotopy]), all the way up; the sections of any family
    over a successor structure form a wild 0-groupoid, and successor
    structures a wild 1-category.

    Re-proved from Coq-HoTT (commit fd312335), module
    Homotopy.SuccessorStructure, lines 111–end; the Coq-HoTT
    contributors. The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md). Upstream's instances of Coq-HoTT's
    WildCat (above the kernel line) are instances of Quince's
    Categories/WildCore ([isgraph_ss], [isgraph_ssforall] are [hom_ss],
    [hom_ssforall]; [is01cat_ss], [is01cat_ssforall] are [catid_ss] with
    [catcomp_ss], [catid_ssforall] with [catcomp_ssforall]), whose
    composition is diagrammatic, so every composite is written in the
    other order. Upstream's Ltac [sselim],
    which generalizes a successor path to eliminate it, is replaced by
    path algebra on the successor paths.

    Contents:
    1. The 2-graph of successor structures
    2. Identities and composites
    3. The wild 1-category

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.SuccessorStructure (lines
    111–end: isgraph_ss, isgraph_ssforall, is2graph_ssforall, is2graph_ss,
    is3graph_ss, is01cat_ss, is01cat_ssforall, is0gpd_ssforall, is1cat_ss; the
    Ltac sselim); commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 137
    upstream lines; adapted.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category WildCore.
From Quince.SyntheticHomotopy Require Import SuccessorStructure.

Local Open Scope succ_scope.
Local Open Scope wild_scope.

(** * 1. The 2-graph of successor structures *)

Global Instance hom_ss : Hom SuccStr
  := fun X Y => @ssForall X (ssfam_const Y).

Global Instance hom_ssforall {A : SuccStr} (P : ssFam A) : Hom (ssForall P)
  := ssHomotopy.

Global Instance is2graph_ssforall {A : SuccStr} (P : ssFam A)
  : Is2Graph (ssForall P)
  := fun f g => hom_ssforall _.

Global Instance is2graph_ss : Is2Graph SuccStr
  := fun X Y => hom_ssforall _.

Global Instance is3graph_ss : Is3Graph SuccStr
  := fun X Y => is2graph_ssforall _.

(** * 2. Identities and composites *)

Global Instance catid_ss : CatId SuccStr
  := fun X => Build_ssForall X (ssfam_const X) (fun x => x) (fun x => idpath).

(** The composite of [g : X $-> Y] and then [f : Y $-> Z]. *)
Global Instance catcomp_ss : CatComp SuccStr
  := fun X Y Z g f => Build_ssForall X (ssfam_const Z) (fun x => f (g x))
       (fun x => ap f (ss_fun_succ g x) @ ss_fun_succ f (g x)).

Global Instance catid_ssforall {A : SuccStr} (P : ssFam A) : CatId (ssForall P)
  := fun f => Build_ssForall A (ssfam_sshomotopy f f) (fun x => idpath)
       (fun x => (whiskerR (concat_p1 (ss_fun_succ f x)) _ @ concat_pV _)^).

(** The composite of [p : f $== g] and then [q : g $== h]. *)
Global Instance catcomp_ssforall {A : SuccStr} (P : ssFam A) : CatComp (ssForall P).
Proof.
  intros f g h p q.
  snapply Build_ssForall.
  - exact (fun x => p x @ q x).
  - intro x; cbn.
    refine ((ss_fun_succ p x @@ ss_fun_succ q x) @ _); cbn.
    refine (_ @ whiskerR (whiskerL _ (ap_pp dss_succ (p x) (q x))^) _).
    rewrite !concat_pp_p.
    apply whiskerL.
    rewrite concat_V_pp.
    rewrite !concat_p_pp.
    reflexivity.
Defined. (* data: the composite homotopy *)

Global Instance is0gpd_ssforall {A : SuccStr} (P : ssFam A) : Is0Gpd (ssForall P).
Proof.
  intros f g p.
  snapply Build_ssForall.
  - exact (fun x => (p x)^).
  - intro x; cbn.
    refine (inverse2 (ss_fun_succ p x) @ _); cbn.
    rewrite !inv_pp, inv_V, ap_V.
    rewrite !concat_p_pp.
    reflexivity.
Defined. (* data: the reversed homotopy *)

(** * 3. The wild 1-category *)

Global Instance is1cat_ss : Is1Cat SuccStr.
Proof.
  snapply Build_Is1Cat'.
  1-3: exact _.
  - (* postcomposition with [h : Y $-> Z] acts on homotopies *)
    intros X Y Z h f g p.
    snapply Build_ssForall.
    + exact (fun x => ap h (p x)).
    + intro x; cbn.
      refine (ap (ap h) (ss_fun_succ p x) @ _); cbn.
      rewrite !ap_pp, ap_V.
      rewrite <- (ap_compose h ss_succ), <- (ap_compose ss_succ h).
      rewrite inv_pp.
      rewrite !concat_pp_p; apply whiskerL.
      rewrite !concat_p_pp; apply whiskerR.
      apply moveL_pV.
      exact (concat_Ap (ss_fun_succ h) (p x)).
  - (* precomposition with [h : X $-> Y] acts on homotopies *)
    intros X Y Z h f g p.
    snapply Build_ssForall.
    + exact (fun x => p (h x)).
    + intro x; cbn.
      refine (moveL_pV _ _ _ (concat_Ap (ss_fun p) (ss_fun_succ h x))^ @ _).
      refine (whiskerR (whiskerL _ (ss_fun_succ p (h x))) _ @ _); cbn.
      rewrite inv_pp, !concat_p_pp.
      reflexivity.
  - (* associativity *)
    intros W X Y Z f g h.
    snapply Build_ssForall.
    + intro x; reflexivity.
    + intro x; cbn.
      rewrite ap_pp, ap_compose, concat_p_pp.
      exact (whiskerR (concat_p1 _) _ @ concat_pV _)^.
  - (* left unit *)
    intros X Y f.
    snapply Build_ssForall.
    + intro x; reflexivity.
    + intro x; cbn.
      exact (whiskerR (concat_p1 _ @ concat_1p _) _ @ concat_pV _)^.
  - (* right unit *)
    intros X Y f.
    snapply Build_ssForall.
    + intro x; reflexivity.
    + intro x; cbn.
      exact (whiskerR (concat_p1 _ @ concat_p1 _ @ ap_idmap _) _ @ concat_pV _)^.
Defined. (* data: the wild 1-category *)

(** * 4. Examples *)

Example catcomp_ss_apply {X Y Z : SuccStr} (g : X $-> Y) (f : Y $-> Z) (x : X)
  : (cat_comp g f : X $-> Z) x = f (g x)
  := idpath.

Example catid_ssforall_apply {A : SuccStr} {P : ssFam A} (f : ssForall P) (x : A)
  : (cat_id f : f $-> f) x = idpath
  := idpath.
