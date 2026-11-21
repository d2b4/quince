(** The constant diagram on a type, over any graph: every vertex is [C]
    and every edge the identity. A map of types gives a map of constant
    diagrams, functorially and judgmentally so. Maps of diagrams from a
    diagram [D] to the constant diagram on [X] are cocones over [D] with
    vertex [X], and maps from the constant diagram on [X] to [D] are
    cones over [D] with vertex [X].

    Adapted from Coq-HoTT (commit fd312335), module
    Diagrams.ConstantDiagram (lines 1–71); the Coq-HoTT contributors.
    The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), so it is re-proved here, over
    Combinatorics/Graph's [PreGraph].

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Diagrams.ConstantDiagram; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 71 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.Paths.
From Quince.Combinatorics Require Import Graph.
From Quince.SyntheticHomotopy Require Import Diagram Cone Cocone.

Local Open Scope path_scope.
Local Open Scope diagram_scope.

(** * Constant diagram *)

Section ConstantDiagram.

  Context {G : PreGraph}.

  Definition diagram_const (C : Type) : Diagram G.
  Proof.
    srapply Build_Diagram.
    1: exact (fun _ => C).
    intros i j k.
    exact idmap.
  Defined. (* data: a diagram; its types and functions are computed with *)

  Definition diagram_const_functor {A B : Type} (f : A -> B)
    : DiagramMap (diagram_const A) (diagram_const B).
  Proof.
    srapply Build_DiagramMap.
    1: intro i; exact f.
    reflexivity.
  Defined. (* data: a diagram map; its components are computed with *)

  Definition diagram_const_functor_comp {A B C : Type}
    (f : A -> B) (g : B -> C)
    : diagram_const_functor (g o f)
      = diagram_comp (diagram_const_functor g) (diagram_const_functor f)
    := idpath.

  Definition diagram_const_functor_idmap {A : Type}
    : diagram_const_functor (idmap : A -> A) = diagram_idmap (diagram_const A)
    := idpath.

  Definition equiv_diagram_const_cocone `{Funext} (D : Diagram G) (X : Type)
    : DiagramMap D (diagram_const X) <~> Cocone D X.
  Proof.
    srapply equiv_adjointify.
    (* The two functions are defined in parallel: *)
    1,2: intros [? w]; econstructor.
    (* This reversal is a defect in the definition of [Cocone]. *)
    1,2: intros x y z z'; symmetry; revert x y z z'.
    1,2: exact w.
    (* The two homotopies are proved in parallel: *)
    1,2: intros [].
    1: srapply path_cocone; cbn.
    3: srapply path_DiagramMap; snrefine (_; _); cbn.
    1,3: reflexivity.
    1,2: intros; cbn.
    1,2: apply equiv_p1_1q.
    1,2: apply inv_V.
  Defined. (* data: an equivalence; its maps are computed with *)

  Definition equiv_diagram_const_cone `{Funext} (X : Type) (D : Diagram G)
    : DiagramMap (diagram_const X) D <~> Cone X D.
  Proof.
    srapply equiv_adjointify.
    1,2: intros [? w]; econstructor.
    1,2: exact w.
    1,2: intros[].
    1: srapply path_cone.
    3: srapply path_DiagramMap.
    1,3: reflexivity.
    all: cbn; intros; hott_simpl.
  Defined. (* data: an equivalence; its maps are computed with *)

End ConstantDiagram.

(** Every function of a constant diagram is the identity. *)
Example diagram_const_arr {G : PreGraph} (C : Type) {i j : G} (g : edge G i j) (c : C)
  : (diagram_const (G:=G) C) _f g c = c
  := idpath.

(** A map of constant diagrams is the map at every vertex. *)
Example diagram_const_functor_obj {G : PreGraph} {A B : Type} (f : A -> B) (i : G) (a : A)
  : diagram_const_functor (G:=G) f i a = f a
  := idpath.

(** The cocone of a map to a constant diagram has that map's components as legs. *)
Example equiv_diagram_const_cocone_legs `{Funext} {G : PreGraph} (D : Diagram G) (X : Type)
  (m : DiagramMap D (diagram_const X)) (i : G) (x : D i)
  : equiv_diagram_const_cocone D X m i x = m i x
  := idpath.

(** The cone of a map from a constant diagram has that map's components as legs. *)
Example equiv_diagram_const_cone_legs `{Funext} {G : PreGraph} (X : Type) (D : Diagram G)
  (m : DiagramMap (diagram_const X) D) (i : G) (x : X)
  : equiv_diagram_const_cone X D m i x = m i x
  := idpath.
