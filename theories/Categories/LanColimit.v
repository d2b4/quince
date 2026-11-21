(** Pointwise left Kan extensions from colimits. For [J : A -> C],
    [F : A -> D] and [x] in [C], the diagram of [J] over [x] has a
    vertex [(a, g)] for each [g : J a -> x], an edge
    [(a, J h · g') -> (a', g')] for each [h : a -> a'], and sends
    [(a, g)] to [F a] and the edge of [h] to [F h]. Its cocones to [d]
    are exactly the families of [PointwiseLan]'s [LanCocone x d], so a
    colimit of it at every [x] is a pointwise left Kan extension of
    [F]: [Lan F x] the colimit, [ι g] its leg at [(a, g)] and [[θ]]
    the arrow out of it. A precategory with a colimit of every diagram
    is cocomplete; into a cocomplete [D] every [F] then has a pointwise
    extension, and [Lan_J] is a left adjoint to precomposition with
    [J].
    Original, following Altenkirch, Chapman and Uustalu, "Monads need
    not be endofunctors", LMCS 11 (2015), arXiv 1412.7148v2, section 3.1
    (page 12): "In general [Lan_J ∈ [J, D] -> [C, D]] exists, if [J] is
    small and [D] is cocomplete", which the paper states without proof.
    The proof is the coend formula of the same page read as a colimit
    over the vertices [(a, g)]. Small here is a universe level: a
    [Cocomplete D] has colimits of diagrams whose shape is a pregraph in
    one universe, and the diagram of [J] over [x] lives in the universe
    of [A]'s objects and [C]'s morphisms. UniMath's
    [lan_precomposition_are_adjoints] (CategoryTheory.LeftKanExtension),
    which Categories/KanExtension did not port, gives the same theorem
    over the comma category; it was read for the statement only.
    Contents:
    1. The diagram of [J] over [x] and its cocones
    2. Pointwise extensions from colimits
    3. Cocomplete precategories
    Layer: Categories.
    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Combinatorics Require Import Graph.
From Quince.Categories Require Import Category Functor Adjunction Reflection KanExtension
  PointwiseLan Diagram.

(** * 1. The diagram of [J] over [x] and its cocones *)

Section LanDiagram.

  Context {A C D : PreCategory} (J : Functor A C) (F : Functor A D).

  (** Vertices [(a, g : J a -> x)]; an edge [(a, g) -> (a', g')] is an
      [h : a -> a'] with [J h · g' = g]. *)
  Definition lan_graph (x : C) : PreGraph
    := Build_PreGraph {a : A & hom (J a) x}
         (fun u v => {h : hom u.1 v.1 & cat_comp (fmor J h) v.2 = u.2}).

  Definition lan_diagram (x : C) : Diagram (lan_graph x) D
    := Build_Diagram (lan_graph x) D (fun u => F u.1) (fun u v e => fmor F e.1).

  Example lan_diagram_ob (x : C) (a : A) (g : hom (J a) x)
    : dob (lan_diagram x) (a; g) = F a := idpath.

  Example lan_diagram_mor (x : C) (a a' : A) (h : hom a a') (g : hom (J a') x)
    : dmor (lan_diagram x) (u := (a; cat_comp (fmor J h) g)) (v := (a'; g)) (h; idpath)
      = fmor F h := idpath.

  (** A cocone of the diagram is a natural family. *)
  Definition lan_cocone_of_cocone {x : C} {d : D} (K : Cocone (lan_diagram x) d)
    : LanCocone J F x d.
  Proof.
    srefine (Build_LanCocone J F x d (fun a g => cocone_mor K (a; g)) _).
    intros a a' h g.
    exact (cocone_comm K (u := (a; cat_comp (fmor J h) g)) (v := (a'; g)) (h; idpath))^.
  Defined. (* data: its maps are the cocone's legs *)

  Example lan_cocone_of_cocone_map {x : C} {d : D} (K : Cocone (lan_diagram x) d)
    (a : A) (g : hom (J a) x)
    : lcc_map (lan_cocone_of_cocone K) a g = cocone_mor K (a; g) := idpath.

  (** A natural family is a cocone of the diagram. *)
  Definition cocone_of_lan_cocone {x : C} {d : D} (θ : LanCocone J F x d)
    : Cocone (lan_diagram x) d.
  Proof.
    srefine (Build_Cocone (lan_graph x) D (lan_diagram x) d (fun u => lcc_map θ u.1 u.2) _).
    intros [a g] [a' g'] [h p]. cbn.
    exact ((lcc_natural J F x d θ a a' h g')^ @ ap (lcc_map θ a) p).
  Defined. (* data: its legs are the family's maps *)

  Example cocone_of_lan_cocone_mor {x : C} {d : D} (θ : LanCocone J F x d)
    (a : A) (g : hom (J a) x)
    : cocone_mor (cocone_of_lan_cocone θ) (a; g) = lcc_map θ a g := idpath.

End LanDiagram.

(** * 2. Pointwise extensions from colimits *)

Section FromColimits.

  Context {A C D : PreCategory} (J : Functor A C) (F : Functor A D)
    (colims : forall x : C, Colimit (lan_diagram J F x)).

  (** The colimit at each [x] is [Lan F x], its legs the injections and
      its arrows the factorisations. *)
  Definition colimit_pointwise_lan : PointwiseLan J F.
  Proof.
    snapply (Build_PointwiseLan J F (fun x => colim_ob (colims x))
               (fun a x g => cocone_mor (colim_cocone (colims x)) (a; g)) _
               (fun x d θ => colim_arrow (colim_is (colims x)) (cocone_of_lan_cocone J F θ))).
    - intros a a' h x g. exact (lcc_natural J F x _ (lan_cocone_of_cocone J F _) a a' h g).
    - intros x d θ a g. exact (colim_arrow_comm (colim_is (colims x)) _ (a; g)).
    - intros x d θ k e. apply (colim_unique (colim_is (colims x))). intros [a g].
      exact (e a g @ (colim_arrow_comm (colim_is (colims x)) (cocone_of_lan_cocone J F θ) (a; g))^).
  Defined. (* data: the Examples below compute with it *)

  Example colimit_pointwise_lan_ob (x : C)
    : plan_ob colimit_pointwise_lan x = colim_ob (colims x) := idpath.

  Example colimit_pointwise_lan_in (a : A) (x : C) (g : hom (J a) x)
    : plan_in colimit_pointwise_lan g = cocone_mor (colim_cocone (colims x)) (a; g) := idpath.

End FromColimits.

(** * 3. Cocomplete precategories *)

(** A colimit of every diagram whose shape lies in the universe of
    [PreGraph]'s vertices and edges. *)
Definition Cocomplete (D : PreCategory) : Type
  := forall (G : PreGraph) (Dg : Diagram G D), Colimit Dg.

Section Cocomplete.

  Context {A C D : PreCategory} (J : Functor A C) (cD : Cocomplete D).

  (** Paper, section 3.1: [Lan_J F] exists for every [F : A -> D]. *)
  Definition cocomplete_pointwise_lan (F : Functor A D) : PointwiseLan J F
    := colimit_pointwise_lan J F (fun x => cD _ (lan_diagram J F x)).

  Example cocomplete_pointwise_lan_ob (F : Functor A D) (x : C)
    : plan_ob (cocomplete_pointwise_lan F) x = colim_ob (cD _ (lan_diagram J F x)) := idpath.

  (** [Lan_J : [A, D] -> [C, D]] is a left adjoint to precomposition. *)
  Definition cocomplete_lan_adjunction `{Funext}
    : Adjunction (reflections_functor (G := precompose J D)
                    (fun F : Functor A D => plan_leftkan J F (cocomplete_pointwise_lan F)))
        (precompose J D)
    := global_lan_adjunction J D (fun F => plan_leftkan J F (cocomplete_pointwise_lan F)).

  Example cocomplete_lan_ob `{Funext} (F : Functor A D)
    : fobj (reflections_functor (G := precompose J D)
              (fun F' : Functor A D => plan_leftkan J F' (cocomplete_pointwise_lan F'))) F
      = plan_functor (cocomplete_pointwise_lan F) := idpath.

End Cocomplete.
