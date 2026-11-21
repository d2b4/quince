(** Functoriality of cones. Precomposing a cone with maps into its
    vertex is unital and associative, and so is composing it with maps
    of diagrams; the two commute. Composing with an equivalence of
    diagrams, and precomposing with an equivalence of vertices, are
    equivalences of cone types and preserve universality. Dual to
    SyntheticHomotopy/CoconeFunctor.

    Adapted from Coq-HoTT (commit fd312335), module Diagrams.Cone,
    lines 92–246 (section [FunctorialityCone]); the Coq-HoTT
    contributors. The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), so it is re-proved here, over
    Combinatorics/Graph's [PreGraph]. Upstream names the two [IsEquiv]
    instances the other way round, [cone_precompose_equiv] for the
    composite with a diagram equivalence; here each is named after the
    map it is about.

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Diagrams.Cone (lines 92–246: section
    FunctorialityCone); commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 133
    upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Combinatorics Require Import Graph.
From Quince.SyntheticHomotopy Require Import Diagram DiagramEquiv Cone.

Local Open Scope path_scope.
Local Open Scope diagram_scope.

Section FunctorialityCone.

  Context `{Funext} {G : PreGraph}.

  (** ** Precomposition for cones *)

  (** Identity and associativity for the precomposition of a cone with a map. *)

  Definition cone_precompose_identity {D : Diagram G} {X : Type} (C : Cone X D)
    : cone_precompose C idmap = C.
  Proof.
    srapply path_cone; intro i.
    1: reflexivity.
    intros j g x; simpl.
    apply concat_p1_1p.
  Qed.

  Definition cone_precompose_comp {D : Diagram G}
    {X Y Z : Type} (f : Z -> Y) (g : Y -> X) (C : Cone X D)
    : cone_precompose C (g o f)
    = cone_precompose (cone_precompose C g) f.
  Proof.
    srapply path_cone; intro i.
    1: reflexivity.
    intros j h x; simpl.
    apply concat_p1_1p.
  Qed.

  (** ** Postcomposition for cones *)

  (** Given a cone over [D1] and a Diagram map [m] : [D1] => [D2], one can postcompose each map of the cone by the corresponding one of [m] to get a cone over [D2]. *)

  Definition cone_postcompose {D1 D2 : Diagram G} (m : DiagramMap D1 D2) {X}
    : (Cone X D1) -> (Cone X D2).
  Proof.
    intro C.
    srapply Build_Cone; intro i.
    1: exact (m i o C i).
    intros j g x; simpl.
    etransitivity.
    1: apply DiagramMap_comm.
    apply ap, legs_comm.
  Defined. (* data: a cone; its legs are computed with *)

  (** Identity and associativity for the postcomposition of a cone with a diagram map. *)

  Definition cone_postcompose_identity (D : Diagram G) (X : Type)
    : cone_postcompose (X:=X) (diagram_idmap D) == idmap.
  Proof.
    intro C; srapply path_cone; simpl.
    1: reflexivity.
    intros; simpl.
    refine (_ @ (concat_1p _)^).
    exact (concat_p1 _ @ concat_1p _ @ ap_idmap _).
  Qed.

  Definition cone_postcompose_comp {D1 D2 D3 : Diagram G}
    (m2 : DiagramMap D2 D3) (m1 : DiagramMap D1 D2) (X : Type)
    : (cone_postcompose (X:=X) m2) o (cone_postcompose m1)
      == cone_postcompose (diagram_comp m2 m1).
  Proof.
    intro C; simpl.
    srapply path_cone.
    1: reflexivity.
    intros i j g x; simpl.
    apply equiv_p1_1q.
    unfold CommutativeSquares.comm_square_comp.
    refine (_ @ concat_p_pp _ _ _).
    apply ap.
    rewrite ap_pp.
    apply ap.
    symmetry.
    by apply ap_compose.
  Qed.

  (** Associativity of a postcomposition and a precomposition. *)

  Definition cone_postcompose_precompose {D1 D2 : Diagram G}
    (m : DiagramMap D1 D2) {X Y : Type} (f : Y -> X) (C : Cone X D1)
    : cone_precompose (cone_postcompose m C) f
      = cone_postcompose m (cone_precompose C f).
  Proof.
    srapply path_cone; intro i.
    1: reflexivity.
    intros j g x; simpl.
    apply concat_p1_1p.
  Qed.

  (** The postcomposition with a diagram equivalence is an equivalence. *)

  #[export] Instance cone_postcompose_equiv {D1 D2 : Diagram G}
    (m : D1 ~d~ D2) (X : Type) : IsEquiv (cone_postcompose (X:=X) m).
  Proof.
    srapply isequiv_adjointify.
    1: exact (cone_postcompose (diagram_equiv_inv m)).
    + intros C.
      etransitivity.
      - apply cone_postcompose_comp.
      - rewrite diagram_inv_is_section.
        apply cone_postcompose_identity.
    + intros C.
      etransitivity.
      - apply cone_postcompose_comp.
      - rewrite diagram_inv_is_retraction.
        apply cone_postcompose_identity.
  Defined. (* data: its inverse composes with the inverse map *)

  (** The precomposition with an equivalence is an equivalence. *)

  #[export] Instance cone_precompose_equiv {D : Diagram G} {X Y : Type} (f : Y <~> X)
    : IsEquiv (fun C : Cone X D => cone_precompose C f).
  Proof.
    srapply isequiv_adjointify.
    1: exact (fun C => cone_precompose C f^-1).
    + intros C.
      etransitivity.
      - symmetry.
        apply cone_precompose_comp.
      - etransitivity.
        2: apply cone_precompose_identity.
        apply ap.
        funext x; apply eissect.
    + intros C.
      etransitivity.
      - symmetry.
        apply cone_precompose_comp.
      - etransitivity.
        2: apply cone_precompose_identity.
        apply ap.
        funext x; apply eisretr.
  Defined. (* data: its inverse precomposes with the inverse equivalence *)

  (** ** Universality preservation *)

  (** Universality of a cone is preserved by composition with a (diagram) equivalence. *)

  #[export] Instance cone_postcompose_equiv_universality {D1 D2 : Diagram G}
    (m: D1 ~d~ D2) {X} (C : Cone X D1) (_ : UniversalCone C)
    : UniversalCone (cone_postcompose (X:=X) m C).
  Proof.
    srapply Build_UniversalCone; intro.
    rewrite (path_forall _ _ (fun f => cone_postcompose_precompose m f C)).
    rapply isequiv_compose.
  Defined. (* data: an instance of IsEquiv, whose inverse is computed with *)

  #[export] Instance cone_precompose_equiv_universality {D : Diagram G} {X Y : Type} (f : Y <~> X)
    (C : Cone X D) (_ : UniversalCone C)
    : UniversalCone (cone_precompose C f).
  Proof.
    srapply Build_UniversalCone; intro.
    rewrite <- (path_forall _ _ (fun g => cone_precompose_comp g f C)).
    rapply isequiv_compose.
  Defined. (* data: an instance of IsEquiv, whose inverse is computed with *)

End FunctorialityCone.

(** Composing with a diagram map composes each leg with it. *)
Example cone_postcompose_legs `{Funext} {G : PreGraph} {D1 D2 : Diagram G}
  (m : DiagramMap D1 D2) {X : Type} (C : Cone X D1) (i : G) (x : X)
  : cone_postcompose m C i x = m i (C i x)
  := idpath.
