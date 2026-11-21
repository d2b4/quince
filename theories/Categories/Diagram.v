(** Limits and colimits of diagrams. A diagram of shape [G], a pregraph
    of Combinatorics/Graph, in [C] sends vertices to objects and edges
    to morphisms. A cone over a diagram
    from [c] is a family of morphisms out of [c] commuting with the
    edges; a cone is a limit when every other cone factors through it
    in a contractible way, a proposition under Funext. Cocones and
    colimits are dual. Two limits of one diagram are isomorphic.

    Translated from UniMath CategoryTheory.Limits.Graphs.Diagrams
    ([graph], [diagram], [cone]), Graphs.Limits ([isLimCone],
    [LimCone], [limArrow]) and Graphs.Colimits ([cocone],
    [isColimCocone], [colimArrow], [colimArrowCommutes],
    [colimArrowUnique]); Benedikt Ahrens and Anders Mörtberg; into the
    Coq-HoTT foundation; records with named projections in place of
    sigma types, and the shape is Combinatorics/Graph's [PreGraph]
    rather than a graph record of its own.

    Contents:
    1. Graphs, diagrams, cones and cocones
    2. Limits
    3. Uniqueness of limits
    4. Colimits

    Layer: Categories.

    Provenance: UniMath; module UniMath.CategoryTheory.Limits.Graphs.Diagrams,
    Graphs.Limits, Graphs.Colimits; commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 2260 upstream lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics.
From Quince.Combinatorics Require Import Graph.
From Quince.Categories Require Import Category Iso.

(** * 1. Graphs, diagrams, cones and cocones *)

Record Diagram (G : PreGraph) (C : PreCategory) := {
  dob : vertex G -> C ;
  dmor : forall u v : vertex G, edge G u v -> hom (dob u) (dob v) }.

Arguments dob {G C} _ _.
Arguments dmor {G C} _ {u v} _.

Record Cone {G : PreGraph} {C : PreCategory} (D : Diagram G C) (c : C) := {
  cone_mor : forall v : vertex G, hom c (dob D v) ;
  cone_comm : forall (u v : vertex G) (e : edge G u v),
    cat_comp (cone_mor u) (dmor D e) = cone_mor v }.

Arguments cone_mor {G C D c} _ _.
Arguments cone_comm {G C D c} _ {u v} _.

Record Cocone {G : PreGraph} {C : PreCategory} (D : Diagram G C) (c : C) := {
  cocone_mor : forall v : vertex G, hom (dob D v) c ;
  cocone_comm : forall (u v : vertex G) (e : edge G u v),
    cat_comp (dmor D e) (cocone_mor v) = cocone_mor u }.

Arguments cocone_mor {G C D c} _ _.

(** Precomposing a cone with a morphism into its apex. *)
Definition cone_pre {G : PreGraph} {C : PreCategory} {D : Diagram G C} {c c' : C}
  (h : hom c' c) (K : Cone D c) : Cone D c'.
Proof.
  srapply (Build_Cone G C D c' (fun v => cat_comp h (cone_mor K v))).
  intros u v e. exact (assoc' _ _ _ @ ap (cat_comp h) (cone_comm K e)).
Defined. (* data: its value is computed with *)

Example cone_pre_mor {G : PreGraph} {C : PreCategory} {D : Diagram G C} {c c' : C}
  (h : hom c' c) (K : Cone D c) (v : vertex G)
  : cone_mor (cone_pre h K) v = cat_comp h (cone_mor K v) := idpath.

(** * 2. Limits *)

Definition IsLimCone {G : PreGraph} {C : PreCategory} {D : Diagram G C} {L : C} (K : Cone D L)
  : Type
  := forall (c : C) (K' : Cone D c),
     Contr {h : hom c L & forall v, cat_comp h (cone_mor K v) = cone_mor K' v}.

Global Instance ishprop_islimcone `{Funext} {G : PreGraph} {C : PreCategory} {D : Diagram G C}
  {L : C} (K : Cone D L) : IsHProp (IsLimCone K).
Proof. unfold IsLimCone. exact _. Qed.

Record Limit {G : PreGraph} {C : PreCategory} (D : Diagram G C) := {
  lim_ob : C ;
  lim_cone : Cone D lim_ob ;
  lim_is : IsLimCone lim_cone }.

Arguments lim_ob {G C D} _.
Arguments lim_cone {G C D} _.
Arguments lim_is {G C D} _.

Section LimitArrow.

  Context {G : PreGraph} {C : PreCategory} {D : Diagram G C} (L : Limit D).

  Definition lim_arrow {c : C} (K : Cone D c) : hom c (lim_ob L)
    := (@center _ (lim_is L c K)).1.

  Lemma lim_arrow_comm {c : C} (K : Cone D c) (v : vertex G)
    : cat_comp (lim_arrow K) (cone_mor (lim_cone L) v) = cone_mor K v.
  Proof. exact ((@center _ (lim_is L c K)).2 v). Qed.

  Lemma lim_unique {c : C} (h h' : hom c (lim_ob L))
    : (forall v, cat_comp h (cone_mor (lim_cone L) v) = cat_comp h' (cone_mor (lim_cone L) v))
      -> h = h'.
  Proof.
    intro e.
    exact (ap pr1 (@path_contr _ (lim_is L c (cone_pre h' (lim_cone L))) (h; e) (h'; fun _ => idpath))).
  Qed.

End LimitArrow.

(** * 3. Uniqueness of limits *)

Definition iso_limit {G : PreGraph} {C : PreCategory} {D : Diagram G C} (L M : Limit D)
  : Iso (lim_ob L) (lim_ob M).
Proof.
  refine (Build_Iso C _ _ (lim_arrow M (lim_cone L))
            (Build_IsIso C _ _ _ (lim_arrow L (lim_cone M)) _ _)).
  - apply (lim_unique L). intro v.
    refine (assoc' _ _ _ @ ap (cat_comp _) (lim_arrow_comm L _ v) @ lim_arrow_comm M _ v @ _).
    exact (id_left _)^.
  - apply (lim_unique M). intro v.
    refine (assoc' _ _ _ @ ap (cat_comp _) (lim_arrow_comm M _ v) @ lim_arrow_comm L _ v @ _).
    exact (id_left _)^.
Defined. (* data: its value is computed with *)

(** * 4. Colimits *)

Definition IsColimCocone {G : PreGraph} {C : PreCategory} {D : Diagram G C} {L : C}
  (K : Cocone D L) : Type
  := forall (c : C) (K' : Cocone D c),
     Contr {h : hom L c & forall v, cat_comp (cocone_mor K v) h = cocone_mor K' v}.

Global Instance ishprop_iscolimcocone `{Funext} {G : PreGraph} {C : PreCategory} {D : Diagram G C}
  {L : C} (K : Cocone D L) : IsHProp (IsColimCocone K).
Proof. unfold IsColimCocone. exact _. Qed.

Record Colimit {G : PreGraph} {C : PreCategory} (D : Diagram G C) := {
  colim_ob : C ;
  colim_cocone : Cocone D colim_ob ;
  colim_is : IsColimCocone colim_cocone }.

Arguments colim_ob {G C D} _.
Arguments colim_cocone {G C D} _.
Arguments colim_is {G C D} _.
Arguments cocone_comm {G C D c} _ {u v} _.

(** Postcomposing a cocone with a morphism out of its apex. *)
Definition cocone_post {G : PreGraph} {C : PreCategory} {D : Diagram G C} {c c' : C}
  (K : Cocone D c) (h : hom c c') : Cocone D c'.
Proof.
  srapply (Build_Cocone G C D c' (fun v => cat_comp (cocone_mor K v) h)).
  intros u v e. exact (assoc _ _ _ @ ap (fun w => cat_comp w h) (cocone_comm K e)).
Defined. (* data: its value is computed with *)

Example cocone_post_mor {G : PreGraph} {C : PreCategory} {D : Diagram G C} {c c' : C}
  (K : Cocone D c) (h : hom c c') (v : vertex G)
  : cocone_mor (cocone_post K h) v = cat_comp (cocone_mor K v) h := idpath.

Section ColimitArrow.

  Context {G : PreGraph} {C : PreCategory} {D : Diagram G C} {L : C} {K : Cocone D L}
    (h : IsColimCocone K).

  (** The arrow out of a colimit to the apex of another cocone. *)
  Definition colim_arrow {c : C} (K' : Cocone D c) : hom L c
    := (@center _ (h c K')).1.

  Lemma colim_arrow_comm {c : C} (K' : Cocone D c) (v : vertex G)
    : cat_comp (cocone_mor K v) (colim_arrow K') = cocone_mor K' v.
  Proof. exact ((@center _ (h c K')).2 v). Qed.

  (** Two arrows out of a colimit agreeing on every leg are equal. *)
  Lemma colim_unique {c : C} (f f' : hom L c)
    : (forall v, cat_comp (cocone_mor K v) f = cat_comp (cocone_mor K v) f') -> f = f'.
  Proof.
    intro e.
    exact (ap pr1 (@path_contr _ (h c (cocone_post K f')) (f; e) (f'; fun _ => idpath))).
  Qed.

End ColimitArrow.
