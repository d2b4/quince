(** Functoriality of cocones. Composing a cocone with maps out of its
    vertex is unital and associative, and so is precomposing it with
    maps of diagrams; the two commute. Precomposing with an equivalence
    of diagrams, and composing with an equivalence of vertices, are
    equivalences of cocone types and preserve universality.

    Adapted from Coq-HoTT (commit fd312335), module Diagrams.Cocone,
    lines 93–258 (section [FunctorialityCocone]); the Coq-HoTT
    contributors. The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), so it is re-proved here, over
    Combinatorics/Graph's [PreGraph].

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Diagrams.Cocone (lines 93–258: section
    FunctorialityCocone); commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 258
    upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Combinatorics Require Import Graph.
From Quince.SyntheticHomotopy Require Import Diagram DiagramEquiv Cocone.

Local Open Scope path_scope.
Local Open Scope diagram_scope.

Section FunctorialityCocone.

  Context `{Funext} {G : PreGraph}.

  (** ** Postcomposition for cocones *)

  (** Identity and associativity for the postcomposition of a cocone with a map. *)

  Definition cocone_postcompose_identity {D : Diagram G} {X : Type} (C : Cocone D X)
    : cocone_postcompose C idmap = C.
  Proof.
    srapply path_cocone; intro i.
    1: reflexivity.
    intros j g x; simpl.
    apply equiv_p1_1q, ap_idmap.
  Qed.

  Definition cocone_postcompose_comp {D : Diagram G}
             {X Y Z : Type} (f : X -> Y) (g : Y -> Z) (C : Cocone D X)
    : cocone_postcompose C (g o f)
      = cocone_postcompose (cocone_postcompose C f) g.
  Proof.
    srapply path_cocone; intro i.
    1: reflexivity.
    intros j h x; simpl.
    apply equiv_p1_1q, ap_compose.
  Qed.

  (** ** Precomposition for cocones *)

  (** Given a cocone over [D2] and a Diagram map [m] : [D1] => [D2], one can precompose each map of the cocone by the corresponding one of [m] to get a cocone over [D1]. *)

  Definition cocone_precompose {D1 D2: Diagram G} (m : DiagramMap D1 D2) {X}
    : (Cocone D2 X) -> (Cocone D1 X).
  Proof.
    intro C.
    srapply Build_Cocone; intro i.
    1: exact (C i o m i).
    intros j g x; simpl.
    etransitivity.
    + apply ap.
      symmetry.
      apply DiagramMap_comm.
    + apply legs_comm.
  Defined. (* data: a cocone; its legs are computed with *)

  (** Identity and associativity for the precomposition of a cocone with a diagram map. *)

  Definition cocone_precompose_identity (D : Diagram G) (X : Type)
    : cocone_precompose (X:=X) (diagram_idmap D) == idmap.
  Proof.
    intro C; srapply path_cocone; simpl.
    1: reflexivity.
    intros; simpl.
    apply concat_p1.
  Qed.

  Definition cocone_precompose_comp {D1 D2 D3 : Diagram G}
    (m2 : DiagramMap D2 D3) (m1 : DiagramMap D1 D2) (X : Type)
    : (cocone_precompose (X:=X) m1) o (cocone_precompose m2)
      == cocone_precompose (diagram_comp m2 m1).
  Proof.
    intro C; simpl.
    srapply path_cocone.
    1: reflexivity.
    intros i j g x; simpl.
    apply equiv_p1_1q.
    unfold CommutativeSquares.comm_square_comp.
    refine (concat_p_pp _ _ _ @ _).
    apply ap10, ap.
    rewrite 3 ap_V.
    refine ((inv_pp _ _)^ @ _).
    apply inverse2.
    rewrite ap_pp.
    apply ap.
    by rewrite ap_compose.
  Qed.

  (** Associativity of a precomposition and a postcomposition. *)

  Definition cocone_precompose_postcompose {D1 D2 : Diagram G}
             (m : DiagramMap D1 D2) {X Y : Type} (f : X -> Y) (C : Cocone D2 X)
    : cocone_postcompose (cocone_precompose m C) f
      = cocone_precompose m (cocone_postcompose C f).
  Proof.
    srapply path_cocone; intro i.
    1: reflexivity.
    intros j g x; simpl.
    apply equiv_p1_1q.
    etransitivity.
    + apply ap_pp.
    + apply ap10, ap.
      symmetry.
      apply ap_compose.
  Qed.

  (** The precomposition with a diagram equivalence is an equivalence. *)

  #[export] Instance cocone_precompose_equiv {D1 D2 : Diagram G}
    (m : D1 ~d~ D2) (X : Type) : IsEquiv (cocone_precompose (X:=X) m).
  Proof.
    srapply isequiv_adjointify.
    1: exact (cocone_precompose (diagram_equiv_inv m)).
    + intros C.
      etransitivity.
      - apply cocone_precompose_comp.
      - rewrite diagram_inv_is_retraction.
        apply cocone_precompose_identity.
    + intros C.
      etransitivity.
      - apply cocone_precompose_comp.
      - rewrite diagram_inv_is_section.
        apply cocone_precompose_identity.
  Defined. (* data: its inverse precomposes with the inverse map *)

  (** The postcomposition with an equivalence is an equivalence. *)

  #[export] Instance cocone_postcompose_equiv {D : Diagram G} {X Y : Type} (f : X <~> Y)
    : IsEquiv (fun C : Cocone D X => cocone_postcompose C f).
  Proof.
    srapply isequiv_adjointify.
    1: exact (fun C => cocone_postcompose C f^-1).
    + intros C.
      etransitivity.
      - symmetry.
        apply cocone_postcompose_comp.
      - etransitivity.
        2: apply cocone_postcompose_identity.
        apply ap.
        funext x; apply eisretr.
    + intros C.
      etransitivity.
      - symmetry.
        apply cocone_postcompose_comp.
      - etransitivity.
        2: apply cocone_postcompose_identity.
        apply ap.
        funext x; apply eissect.
  Defined. (* data: its inverse composes with the inverse equivalence *)

  (** ** Universality preservation *)

  (** Universality of a cocone is preserved by composition with a (diagram) equivalence. *)

  #[export] Instance cocone_precompose_equiv_universality {D1 D2 : Diagram G}
    (m: D1 ~d~ D2) {X} (C : Cocone D2 X) (_ : UniversalCocone C)
    : UniversalCocone (cocone_precompose (X:=X) m C).
  Proof.
    srapply Build_UniversalCocone; intro.
    rewrite (path_forall _ _ (fun f => cocone_precompose_postcompose m f C)).
    rapply isequiv_compose.
  Defined. (* data: an instance of IsEquiv, whose inverse is computed with *)

  #[export] Instance cocone_postcompose_equiv_universality {D : Diagram G} {X Y : Type} (f : X <~> Y)
    (C : Cocone D X) (_ : UniversalCocone C)
    : UniversalCocone (cocone_postcompose C f).
  Proof.
    snapply Build_UniversalCocone; intro.
    rewrite <- (path_forall _ _ (fun g => cocone_postcompose_comp f g C)).
    rapply isequiv_compose.
  Defined. (* data: an instance of IsEquiv, whose inverse is computed with *)

End FunctorialityCocone.

(** Precomposing with a diagram map precomposes each leg with it. *)
Example cocone_precompose_legs `{Funext} {G : PreGraph} {D1 D2 : Diagram G}
  (m : DiagramMap D1 D2) {X : Type} (C : Cocone D2 X) (i : G) (x : D1 i)
  : cocone_precompose m C i x = C i (m i x)
  := idpath.
