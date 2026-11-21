(** Graphs: a pregraph is a type of vertices with a family of edges
    between any two; a graph is a pregraph whose vertices and edges are
    sets; morphisms of pregraphs map vertices and edges, with identity
    and composition, whose unit and associativity laws hold by
    computation; the morphisms into a graph form a set.

    Translated from UniMath.Combinatorics.Graph (Benedikt Ahrens, Marco
    Maggesi, 2018-2019) into the Coq-HoTT foundation. Differences: the
    pregraph and the morphisms are records with named projections
    rather than sigma types; set-ness of the vertices and edges is the
    class [IsGraph] over an explicit edge family, the form in which
    GraphPaths.v takes its graphs; the unit and associativity laws are
    [idpath] by the eta rule for functions, where upstream proves them
    through [make_graph_mor_eq] with function extensionality.
    [parallel_pair_graph] in section 4 is original: the one shape of
    Categories/WeaklyInitial's equalizer diagrams and of
    SyntheticHomotopy/DiagramShapes' parallel pairs of types.

    Contents:
    1. Pregraphs and graphs
    2. Morphisms; identity and composition
    3. The laws; morphisms into a graph form a set
    4. Examples

    Layer: Combinatorics.

    Provenance: UniMath; module UniMath.Combinatorics.Graph; commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 143 upstream lines; adapted.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.

(** * 1. Pregraphs and graphs *)

Record PreGraph := Build_PreGraph {
  vertex :> Type ;
  edge : vertex -> vertex -> Type }.

Class IsGraph {V : Type} (E : V -> V -> Type) := {
  graph_vertex_hset :: IsHSet V ;
  graph_edge_hset :: forall x y : V, IsHSet (E x y) }.

Global Instance ishprop_isgraph `{Funext} {V : Type} (E : V -> V -> Type)
  : IsHProp (IsGraph E).
Proof.
  apply hprop_allpath. intros [a b] [a' b'].
  destruct (path_ishprop a a'), (path_ishprop b b').
  reflexivity.
Qed.

Record Graph := Build_Graph {
  graph_pregraph :> PreGraph ;
  graph_isgraph :: IsGraph (edge graph_pregraph) }.

(** * 2. Morphisms *)

Record GraphMor (G H : PreGraph) := Build_GraphMor {
  onvertex : G -> H ;
  onedge : forall x y : G, edge G x y -> edge H (onvertex x) (onvertex y) }.

Arguments Build_GraphMor {G H} onvertex onedge.
Arguments onvertex {G H} _ _.
Arguments onedge {G H} _ {x y} _.

Definition graph_mor_id (G : PreGraph) : GraphMor G G
  := Build_GraphMor idmap (fun _ _ e => e).

Definition graph_mor_comp {G H K : PreGraph} (p : GraphMor G H) (q : GraphMor H K)
  : GraphMor G K
  := Build_GraphMor (fun x => onvertex q (onvertex p x)) (fun _ _ e => onedge q (onedge p e)).

Definition issig_graph_mor (G H : PreGraph)
  : { f : G -> H & forall x y : G, edge G x y -> edge H (f x) (f y) } <~> GraphMor G H
  := ltac:(issig).

(** Two morphisms with the same vertex map are equal when their edge
    maps agree. *)
Definition path_graph_mor_edges `{Funext} {G H : PreGraph} (p0 : G -> H)
  (p1 p1' : forall x y : G, edge G x y -> edge H (p0 x) (p0 y))
  (e : forall x y (f : edge G x y), p1 x y f = p1' x y f)
  : Build_GraphMor p0 p1 = Build_GraphMor p0 p1'
  := ap (Build_GraphMor p0)
       (path_forall _ _ (fun x => path_forall _ _ (fun y => path_forall _ _ (e x y)))).

(** * 3. The laws *)

Definition graph_mor_id_left {G H : PreGraph} (p : GraphMor G H)
  : graph_mor_comp (graph_mor_id G) p = p
  := match p with Build_GraphMor _ _ => idpath end.

Definition graph_mor_id_right {G H : PreGraph} (p : GraphMor G H)
  : graph_mor_comp p (graph_mor_id H) = p
  := match p with Build_GraphMor _ _ => idpath end.

Definition graph_mor_comp_assoc {G1 G2 G3 G4 : PreGraph}
  (p : GraphMor G1 G2) (q : GraphMor G2 G3) (r : GraphMor G3 G4)
  : graph_mor_comp p (graph_mor_comp q r) = graph_mor_comp (graph_mor_comp p q) r
  := idpath.

Global Instance ishset_graph_mor `{Funext} (G K : PreGraph)
  `{!IsGraph (edge K)} : IsHSet (GraphMor G K).
Proof.
  exact (istrunc_equiv_istrunc _ (issig_graph_mor G K)).
Qed.

(** * 4. Examples *)

(** The discrete graph on [Bool]: an edge is a path. *)
Definition bool_discrete : PreGraph := Build_PreGraph Bool (fun x y => x = y).

Global Instance isgraph_bool_discrete : IsGraph (edge bool_discrete).
Proof. constructor; exact _. Defined. (* data: an instance whose fields are computed with *)

(** Negation is a graph morphism of it, and an involution. *)
Definition negb_graph_mor : GraphMor bool_discrete bool_discrete
  := Build_GraphMor (G := bool_discrete) (H := bool_discrete) negb (fun _ _ e => ap negb e).

Example negb_graph_mor_true : onvertex negb_graph_mor true = false := idpath.

Example negb_graph_mor_involutive
  : onvertex (graph_mor_comp negb_graph_mor negb_graph_mor) true = true := idpath.

(** The graph of a parallel pair: two vertices, [true] and [false], and
    two edges, named by [Bool], from [true] to [false]. *)
Definition parallel_pair_graph : PreGraph
  := Build_PreGraph Bool (fun u v => if u then (if v then Empty else Bool) else Empty).

Example parallel_pair_graph_edge : edge parallel_pair_graph true false = Bool := idpath.
