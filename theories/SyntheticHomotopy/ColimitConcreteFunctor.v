(** Functoriality of the concrete colimit. A map of diagrams
    [m : D1 => D2] induces a map from [Colimit D1] to the vertex of any
    cocone under [D2] ([functor_Colimit_half]), and so a map of colimits
    ([functor_Colimit]); homotopic maps of diagrams induce homotopic
    maps, and the map of a composite is the composite of the maps
    ([functor_Colimit_half_compose]). These are proved directly, without
    the [Funext] that SyntheticHomotopy/ColimitFunctor's abstract
    colimits need.

    Adapted from Coq-HoTT (commit fd312335), module Colimits.Colimit
    (lines 201–280); the Coq-HoTT contributors. The module is outside
    the closed core of Coq-HoTT (docs/standards/kernel.md), so it is
    re-proved here, over Combinatorics/Graph's [PreGraph].

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Colimits.Colimit (lines 201–280:
    functor_Colimit_half, functor_Colimit, their homotopies and composition);
    commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 368 upstream lines;
    adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Diagrams.CommutativeSquares.
From Quince.Combinatorics Require Import Graph.
From Quince.SyntheticHomotopy Require Import Diagram Cocone CoconeFunctor Colimit.

Local Open Scope path_scope.
Local Open Scope diagram_scope.

(** ** Functoriality of concrete colimits *)

(** We will capitalize [Colimit] in the identifiers to indicate that these definitions relate to the concrete colimit of SyntheticHomotopy/Colimit. SyntheticHomotopy/ColimitFunctor gives functoriality for abstract colimits, without the capital C. However, to apply those results to the concrete colimit uses [iscolimit_colimit], which requires [Funext], so it is also useful to give direct proofs of some facts. *)

(** We first work in a more general situation. Any diagram map [m : D1 => D2] induces a map between the canonical colimit of [D1] and any cocone over [D2]. We use "half" to indicate this situation. *)

Definition functor_Colimit_half {G : PreGraph} {D1 D2 : Diagram G}
  (m : DiagramMap D1 D2) {Q} (HQ : Cocone D2 Q)
  : Colimit D1 -> Q.
Proof.
  apply Colimit_rec.
  exact (cocone_precompose m HQ).
Defined. (* data: a map of colimits; it computes on [colim] *)

Definition functor_Colimit_half_beta_colimp {G : PreGraph} {D1 D2 : Diagram G}
  (m : DiagramMap D1 D2) {Q} (HQ : Cocone D2 Q) (i j : G) (g : edge G i j) (x : D1 i)
  : ap (functor_Colimit_half m HQ) (colimp i j g x)
    = legs_comm (cocone_precompose m HQ) i j g x
  := Colimit_rec_beta_colimp _ _ _ _ _ _.

(** The step of [functor_Colimit_half_homotopy] at an edge. *)

Local Definition functor_Colimit_half_homotopy_comm {G : PreGraph}
  {D1 D2 : Diagram G} {m1 m2 : DiagramMap D1 D2}
  (h_obj : forall i, m1 i == m2 i)
  (h_comm : forall i j (g : edge G i j) x,
    DiagramMap_comm m1 g x @ h_obj j (D1 _f g x)
    = ap (D2 _f g) (h_obj i x) @ DiagramMap_comm m2 g x)
  {Q} (HQ : Cocone D2 Q) (i j : G) (g : edge G i j) (x : D1 i)
  : legs_comm (cocone_precompose m1 HQ) i j g x @ ap (HQ i) (h_obj i x)
    = ap (HQ j) (h_obj j (D1 _f g x)) @ legs_comm (cocone_precompose m2 HQ) i j g x.
Proof.
  simpl.
  Open Scope long_path_scope.
  rewrite ap_V.
  lhs napply concat_pp_p.
  apply moveR_Vp.
  rewrite ! concat_p_pp.
  rewrite <- 2 ap_pp.
  rewrite h_comm.
  rewrite concat_pp_V.
  rewrite <- ap_compose.
  exact (concat_Ap (legs_comm HQ i j g) (h_obj i x))^.
  Close Scope long_path_scope.
Qed.

(** Homotopic diagram maps induce homotopic maps. *)

Definition functor_Colimit_half_homotopy {G : PreGraph} {D1 D2 : Diagram G}
  {m1 m2 : DiagramMap D1 D2} (h : DiagramMap_homotopy m1 m2)
  {Q} (HQ : Cocone D2 Q)
  : functor_Colimit_half m1 HQ == functor_Colimit_half m2 HQ.
Proof.
  destruct h as [h_obj h_comm].
  snapply Colimit_rec_homotopy'.
  - intros i x; cbn. apply ap, h_obj.
  - exact (functor_Colimit_half_homotopy_comm h_obj h_comm HQ).
Defined. (* computes: on [colim] it is [ap (HQ i) (h_obj i x)] *)

(** Now we specialize to the case where the second cone is a colimiting cone. *)

Definition functor_Colimit {G : PreGraph} {D1 D2 : Diagram G} (m : DiagramMap D1 D2)
  : Colimit D1 -> Colimit D2
  := functor_Colimit_half m (cocone_colimit D2).

(** A homotopy between diagram maps [m1, m2 : D1 => D2] gives a homotopy between the induced maps. *)

Definition functor_Colimit_homotopy {G : PreGraph} {D1 D2 : Diagram G}
  {m1 m2 : DiagramMap D1 D2} (h : DiagramMap_homotopy m1 m2)
  : functor_Colimit m1 == functor_Colimit m2
  := functor_Colimit_half_homotopy h _.

(** Composition of diagram maps commutes with [functor_Colimit_half], provided the first map uses [functor_Colimit]. *)

Definition functor_Colimit_half_compose {G : PreGraph} {A B C : Diagram G}
  (f : DiagramMap A B) (g : DiagramMap B C) {Q} (HQ : Cocone C Q)
  : functor_Colimit_half (diagram_comp g f) HQ == functor_Colimit_half g HQ o functor_Colimit f.
Proof.
  snapply Colimit_rec_homotopy.
  - reflexivity.
  - intros i j k x; cbn.
    apply equiv_p1_1q.
    unfold comm_square_comp.
    Open Scope long_path_scope.
    lhs napply (ap_V _ _ @@ 1).
    lhs napply (inverse2 (ap_pp (HQ j) _ _) @@ 1).
    lhs napply (inv_pp _ _ @@ 1).
    symmetry.
    lhs napply (ap_compose (functor_Colimit f)).
    lhs napply (ap _ (Colimit_rec_beta_colimp _ _ _ _ _ _)).
    (* [legs_comm] unfolds to a composite of paths, but the next line works best without unfolding it. *)
    lhs napply ap_pp.
    lhs nrefine (1 @@ _). 1: napply functor_Colimit_half_beta_colimp.
    simpl.
    lhs napply concat_p_pp.
    nrefine (_ @@ 1).
    apply ap011.
    2: napply ap_V.
    lhs_V napply (ap_compose (colim j)); simpl.
    lhs napply (ap_V (HQ j o g j) _).
    apply ap, ap_compose.
    Close Scope long_path_scope.
Defined. (* computes: on [colim] it is the identity path *)

(** A map of diagrams sends [colim i x] to [colim i (m i x)]. *)
Example functor_Colimit_colim {G : PreGraph} {D1 D2 : Diagram G}
  (m : DiagramMap D1 D2) (i : G) (x : D1 i)
  : functor_Colimit m (colim i x) = colim i (m i x)
  := idpath.
