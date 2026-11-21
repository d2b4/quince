(** Dependent diagrams. The graph [integral D] of a diagram [D] has the
    points [(i; x)] with [x : D i] as vertices, and an edge [(i; x) ->
    (j; y)] is an edge [g : i -> j] with [D _f g x = y]. A dependent
    diagram over [D] is a diagram over [integral D]; its sigma types
    form a diagram over [G] ([diagram_sigma]). It is equifibered when
    its functions along the edges [(g; 1)] are equivalences.

    Adapted from Coq-HoTT (commit fd312335), module Diagrams.DDiagram
    (38 lines); the Coq-HoTT contributors. The module is outside the
    closed core of Coq-HoTT (docs/standards/kernel.md), so it is
    re-proved here, over Combinatorics/Graph's [PreGraph].

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Diagrams.DDiagram; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 38 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Combinatorics Require Import Graph.
From Quince.SyntheticHomotopy Require Import Diagram.

Local Open Scope diagram_scope.

(** The graph of the points of [D]: the integral [∫D], or [G·D]. *)
Definition integral {G : PreGraph} (D : Diagram G) : PreGraph.
Proof.
  snapply Build_PreGraph.
  + exact {i : G & D i}.
  + intros i j.
    exact {g : edge G i.1 j.1 & D _f g i.2 = j.2}.
Defined. (* data: a graph; its vertices and edges are computed with *)

Example integral_edge {G : PreGraph} (D : Diagram G) (i j : G) (x : D i) (y : D j)
  : edge (integral D) (i; x) (j; y) = {g : edge G i j & D _f g x = y}
  := idpath.

(** A dependent diagram over [D] is a diagram over [integral D]. *)
Definition DDiagram {G : PreGraph} (D : Diagram G)
  := Diagram (integral D).

(** The sigma types of a dependent diagram form a diagram over [G]. *)
Definition diagram_sigma {G : PreGraph} {D : Diagram G} (E : DDiagram D)
  : Diagram G.
Proof.
  snapply Build_Diagram.
  - intro i.
    exact {x : D i & E (i; x)}.
  - intros i j g x. simpl in *.
    exists (D _f g x.1).
    exact (@arr _ E (i; x.1) (j; D _f g x.1) (g; idpath) x.2).
Defined. (* data: a diagram; its types and functions are computed with *)

Example diagram_sigma_arr {G : PreGraph} {D : Diagram G} (E : DDiagram D)
  {i j : G} (g : edge G i j) (x : D i) (e : E (i; x))
  : diagram_sigma E _f g (x; e) = (D _f g x; @arr _ E (i; x) (j; D _f g x) (g; 1) e)
  := idpath.

(** A dependent diagram is equifibered when its functions along the
    edges over [D] are equivalences. *)
Class Equifibered {G : PreGraph} {D : Diagram G} (E : DDiagram D) := {
  isequifibered i j (g : edge G i j) (x : D i)
    :: IsEquiv (@arr _ E (i; x) (j; D _f g x) (g; idpath));
}.
