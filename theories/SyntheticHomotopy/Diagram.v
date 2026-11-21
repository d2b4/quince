(** Diagrams of types. A diagram over a graph [G] gives a type at each
    vertex and a function along each edge. A map of diagrams is a
    family of functions whose squares with the edges commute; two maps
    are equal when they are homotopic by a homotopy compatible with the
    squares ([path_DiagramMap]). Equivalences of diagrams are in
    SyntheticHomotopy/DiagramEquiv.

    Categories/Diagram has diagrams in a precategory; these are diagrams
    in the universe, whose hom-types are not sets, and are the shapes of
    the colimits of higher inductive types.

    Adapted from Coq-HoTT (commit fd312335), module Diagrams.Diagram
    lines 1–139 (from [Diagram] to [diagram_comp], of 213); the Coq-HoTT
    contributors. The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), so it is re-proved here. The graph is
    Combinatorics/Graph's [PreGraph] in place of Coq-HoTT's
    [Diagrams.Graph], whose record it is; an edge type is [edge G i j]
    where upstream writes [G i j].

    Contents:
    1. Diagrams
    2. Diagram maps

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Diagrams.Diagram (lines 1–139: Diagram,
    path_diagram, DiagramMap, DiagramMap_homotopy, path_DiagramMap,
    diagram_idmap, diagram_comp); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 213 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Tactics Diagrams.CommutativeSquares.
From Quince.Combinatorics Require Import Graph.

Local Open Scope path_scope.

Declare Scope diagram_scope.

(** * 1. Diagrams *)

(** A type at each vertex of [G] and a function along each edge. *)
Record Diagram (G : PreGraph) := {
  obj : G -> Type;
  arr {i j : G} : edge G i j -> obj i -> obj j
}.

Arguments obj [G] D i : rename.
Arguments arr [G] D [i j] g x : rename.

Coercion obj : Diagram >-> Funclass.
Notation "D '_f' g" := (arr D g) : diagram_scope.
Local Open Scope diagram_scope.

(** The diagram [Bool -> Bool] of negation, over the graph
    [bool_discrete] with an edge along each path. *)
Definition bool_negb_diagram : Diagram bool_discrete
  := Build_Diagram bool_discrete (fun _ => Bool)
       (fun i j (g : i = j) => negb).

Example bool_negb_diagram_arr
  : bool_negb_diagram _f (idpath true) true = false
  := idpath.

Section Diagram.
  Context `{Funext} {G : PreGraph}.

  (** [path_diagram] says when two diagrams are equals (up to funext). *)

  Definition path_diagram_naive (D1 D2 : Diagram G)
    (P := fun D' => forall i j, edge G i j -> (D' i -> D' j))
    (path_obj : obj D1 = obj D2)
    (path_arr : transport P path_obj (arr D1) = arr D2)
    : D1 = D2 :=
    match path_arr in (_ = v1)
      return D1 = {|obj := obj D2; arr := v1 |}
    with
      | idpath => match path_obj in (_ = v0)
        return D1 = {|obj := v0; arr := path_obj # (arr D1) |}
      with
        | idpath => 1
      end
    end.

  Definition path_diagram (D1 D2 : Diagram G)
    (path_obj : forall i, D1 i = D2 i)
    (path_arr : forall i j (g : edge G i j) x,
      transport idmap (path_obj j) (D1 _f g x)
      = D2 _f g (transport idmap (path_obj i) x))
    : D1 = D2.
  Proof.
    srapply path_diagram_naive; funext i.
    1: apply path_obj.
    funext j g x.
    rewrite 3 transport_forall_constant, transport_arrow.
    transport_path_forall_hammer.
    refine (_ @ path_arr i j g (transport idmap (path_obj i)^ x) @ _).
    { do 3 f_ap.
      rewrite <- path_forall_V.
      funext y.
      by transport_path_forall_hammer. }
    f_ap.
    exact (transport_pV idmap _ x).
  Qed.

  (** * 2. Diagram maps *)

  (** A map between two diagrams is a family of maps between the types of the diagrams making commuting the squares formed with the arrows. *)

  Record DiagramMap (D1 D2 : Diagram G) := {
    DiagramMap_obj  :> forall i, D1 i -> D2 i;
    DiagramMap_comm :  forall i j (g : edge G i j) x,
          D2 _f g (DiagramMap_obj i x) = DiagramMap_obj j (D1 _f g x)
  }.

  Global Arguments DiagramMap_obj [D1 D2] m i x : rename.
  Global Arguments DiagramMap_comm  [D1 D2] m [i j] f x : rename.
  Global Arguments Build_DiagramMap [D1 D2] _ _.

  Definition DiagramMap_homotopy {D1 D2 : Diagram G}
    (m1 m2 : DiagramMap D1 D2) : Type
    := {h_obj : (forall i, m1 i == m2 i) & (forall i j (g : edge G i j) x,
      DiagramMap_comm m1 g x @ h_obj j (D1 _f g x)
      = ap (D2 _f g) (h_obj i x) @ DiagramMap_comm m2 g x)}.

  #[export] Instance reflexive_DiagramMap_homotopy {D1 D2 : Diagram G} : Reflexive (@DiagramMap_homotopy D1 D2).
  Proof.
    intros m.
    snapply exist.
    - intro i; reflexivity.
    - intros i j g x; cbn.
      apply concat_p1_1p.
  Defined. (* data: the identity homotopy *)

  (** [path_DiagramMap] says when two maps are equals (up to funext). *)

  Definition path_DiagramMap {D1 D2 : Diagram G}
    {m1 m2 : DiagramMap D1 D2} (h : DiagramMap_homotopy m1 m2)
    : m1 = m2.
  Proof.
    destruct m1 as [m1_obj m1_comm].
    destruct m2 as [m2_obj m2_comm].
    simpl in *.
    destruct h as [h_obj h_comm].
    revert h_obj h_comm.
    set (E := (@equiv_functor_forall _
       G (fun i => m1_obj i = m2_obj i)
       G (fun i => m1_obj i == m2_obj i)
       idmap _
       (fun i => @apD10 _ _ (m1_obj i) (m2_obj i)))
       (fun i => isequiv_apD10 _ _ _ _)).
    equiv_intro E h_obj.
    revert h_obj.
    equiv_intro (@apD10 _ _ m1_obj m2_obj) h_obj.
    destruct h_obj; simpl.
    intros h_comm.
    assert (HH : m1_comm = m2_comm).
    { funext i j f x.
      rhs_V napply concat_1p.
      rhs_V napply h_comm.
      apply inverse, concat_p1. }
    destruct HH.
    reflexivity.
  Qed.

  (** ** Identity and composition for diagram maps. *)

  Definition diagram_idmap (D : Diagram G) : DiagramMap D D
    := Build_DiagramMap (fun _ => idmap) (fun _ _ _ _ => 1).

  Definition diagram_comp {D1 D2 D3 : Diagram G} (m2 : DiagramMap D2 D3)
             (m1 : DiagramMap D1 D2) : DiagramMap D1 D3.
  Proof.
    apply (Build_DiagramMap (fun i => m2 i o m1 i)).
    intros i j f.
    exact (comm_square_comp (DiagramMap_comm m1 f) (DiagramMap_comm m2 f)).
  Defined. (* data: a diagram map; its components are computed with *)
End Diagram.

(** The identity and the composite act componentwise. *)
Example diagram_idmap_obj {G : PreGraph} (D : Diagram G) (i : G) (x : D i)
  : diagram_idmap D i x = x
  := idpath.

Example diagram_comp_obj {G : PreGraph} {D1 D2 D3 : Diagram G}
  (m2 : DiagramMap D2 D3) (m1 : DiagramMap D1 D2) (i : G) (x : D1 i)
  : diagram_comp m2 m1 i x = m2 i (m1 i x)
  := idpath.
