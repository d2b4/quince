(** Cones over a diagram of types. A cone over [D] with vertex [X] is a
    family of maps [X -> D i] commuting with the functions along the
    edges; two cones are equal when their legs are homotopic compatibly
    with the triangles ([path_cone]). A map [Y -> X] carries a cone
    with vertex [X] to one with vertex [Y], and a cone is universal when
    this is an equivalence for every [Y], which is how limits are
    defined.

    Categories/Diagram has cones in a precategory, with a set of
    morphisms; these are cones in the universe, dual to
    SyntheticHomotopy/Cocone's cocones.

    Adapted from Coq-HoTT (commit fd312335), module Diagrams.Cone,
    lines 1–95 (from [Cone] to [UniversalCone]); the Coq-HoTT
    contributors. The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), so it is re-proved here, over
    Combinatorics/Graph's [PreGraph].

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Diagrams.Cone (lines 1–95: Cone,
    path_cone, cone_precompose, UniversalCone); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 73 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Combinatorics Require Import Graph.
From Quince.SyntheticHomotopy Require Import Diagram.

Local Open Scope path_scope.
Local Open Scope diagram_scope.


(** * Cones *)

(** A Cone over a diagram [D] to a type [X] is a family of maps from [X] to the types of [D] making the triangles formed with the arrows of [D] commuting. *)

Class Cone (X : Type) {G : PreGraph} (D : Diagram G) := {
  legs   : forall i, X -> D i;
  legs_comm : forall i j (g : edge G i j), (D _f g) o legs i == legs j;
}.

Arguments Build_Cone {X G D} legs legs_comm.
Arguments legs {X G D} C i x : rename.
Arguments legs_comm {X G D} C i j g x : rename.

Coercion legs : Cone >-> Funclass.

Definition issig_Cone (X : Type) {G : PreGraph} (D : Diagram G)
  : _ <~> Cone X D := ltac:(issig).

Section Cone.
  Context `{Funext} {X : Type} {G : PreGraph} {D : Diagram G}.

  (** [path_cone] says when two cones are equal (up to funext). *)

  Definition path_cone_naive {C1 C2 : Cone X D}
    (P := fun q' => forall (i j : G) (g : edge G i j) (x : X),
      D _f g (q' i x) = q' j x)
    (path_legs : legs C1 = legs C2)
    (path_legs_comm : transport P path_legs (legs_comm C1) = legs_comm C2)
    : C1 = C2 :=
    match path_legs_comm in (_ = v1)
      return C1 = {|legs := legs C2; legs_comm := v1 |}
    with
      | idpath => match path_legs in (_ = v0)
        return C1 = {|legs := v0; legs_comm := path_legs # (legs_comm C1) |}
      with
        | idpath => 1
      end
    end.

  Definition path_cone {C1 C2 : Cone X D}
    (path_legs : forall i,  C1 i == C2 i)
    (path_legs_comm : forall i j g x,
      legs_comm C1 i j g x @ path_legs j x
      = ap (D _f g) (path_legs i x) @ legs_comm C2 i j g x)
    : C1 = C2.
  Proof.
    destruct C1 as [legs pp_q], C2 as [r pp_r].
    refine (path_cone_naive (path_forall _ _
      (fun i => path_forall _ _ (path_legs i))) _).
    cbn; funext i j f x.
    rewrite 4 transport_forall_constant, transport_paths_FlFr.
    rewrite concat_pp_p; apply moveR_Vp.
    rewrite ap_compose.
    rewrite 2 (ap_apply_lD2 (path_forall legs r
      (fun i => path_forall (legs i) (r i) (path_legs i)))).
    rewrite 3 eisretr.
    apply path_legs_comm.
  Qed.

  (** ** Precomposition for cones *)

  (** Given a cone [C] from [X] and a map from [Y] to [X], one can precompose each map of [C] to get a cone from [Y]. *)

  Definition cone_precompose (C : Cone X D) {Y : Type} (f : Y -> X) : Cone Y D.
  Proof.
    srapply Build_Cone; intro i.
    1: exact (C i o f).
    intros j g x.
    apply legs_comm.
  Defined. (* data: a cone; its legs are computed with *)

  (** ** Universality of a cone. *)

  (** A limit will be the extremity of a universal cone. *)

  (** A cone [C] over [D] from [X] is said universal when for all [Y] the map [cone_precompose] is an equivalence. In particular, given another cone [C'] over [D] from [X'] the inverse of the map allows us to recover a map [h] : [X] -> [X'] such that [C'] is [C] precomposed with [h]. The fact that [cone_precompose] is an equivalence is an elegant way of stating the usual "unique existence" of category theory. *)

  Class UniversalCone (C : Cone X D) := {
    is_universal :: forall Y, IsEquiv (@cone_precompose C Y);
  }.
  Coercion is_universal : UniversalCone >-> Funclass.

End Cone.

(** Precomposing with a map precomposes each leg with it. *)
Example cone_precompose_legs `{Funext} {X Y : Type} {G : PreGraph} {D : Diagram G}
  (C : Cone X D) (f : Y -> X) (i : G) (y : Y)
  : cone_precompose C f i y = C i (f y)
  := idpath.
