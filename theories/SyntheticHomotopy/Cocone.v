(** Cocones over a diagram of types. A cocone over [D] with vertex [X]
    is a family of maps [D i -> X] commuting with the functions along
    the edges; two cocones are equal when their legs are homotopic
    compatibly with the triangles ([path_cocone]). A map [X -> Y] carries
    a cocone with vertex [X] to one with vertex [Y], and a cocone is
    universal when this is an equivalence for every [Y], which is how
    colimits are defined.

    Categories/Diagram has cocones in a precategory, with a set of
    morphisms; these are cocones in the universe.

    Adapted from Coq-HoTT (commit fd312335), module Diagrams.Cocone,
    lines 1–90 (from [Cocone] to [UniversalCocone]); the Coq-HoTT
    contributors. The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), so it is re-proved here, over
    Combinatorics/Graph's [PreGraph].

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Diagrams.Cocone (lines 1–90: Cocone,
    path_cocone, cocone_postcompose, UniversalCocone); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 258 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Combinatorics Require Import Graph.
From Quince.SyntheticHomotopy Require Import Diagram.

Local Open Scope path_scope.
Local Open Scope diagram_scope.


(** * Cocones *)

(** A Cocone over a diagram [D] to a type [X] is a family of maps from the types of [D] to [X] making the triangles formed with the arrows of [D] commuting. *)

Class Cocone {G : PreGraph} (D : Diagram G) (X : Type) := {
  legs   : forall i, D i -> X;
  legs_comm  : forall i j (g : edge G i j), legs j o (D _f g) == legs i;
}.

Arguments Build_Cocone {G D X} legs legs_comm.
Arguments legs {G D X} C i x : rename.
Arguments legs_comm {G D X} C i j g x : rename.

Coercion legs : Cocone >-> Funclass.

Definition issig_Cocone {G : PreGraph} (D : Diagram G) (X : Type)
  : _ <~> Cocone D X := ltac:(issig).

Section Cocone.
  Context `{Funext} {G : PreGraph} {D : Diagram G} {X : Type}.

  (** [path_cocone] says when two cocones are equal (up to funext). *)

  Definition path_cocone_naive {C1 C2 : Cocone D X}
    (P := fun q' => forall (i j : G) (g : edge G i j) (x : D i),
      q' j (D _f g x) = q' i x)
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

  Definition path_cocone {C1 C2 : Cocone D X}
    (path_legs : forall i,  C1 i == C2 i)
    (path_legs_comm : forall i j g x,
      legs_comm C1 i j g x @ path_legs i x
      = path_legs j (D _f g x) @ legs_comm C2 i j g x)
    : C1 = C2.
  Proof.
    destruct C1 as [legs pp_q], C2 as [r pp_r].
    refine (path_cocone_naive (path_forall _ _
      (fun i => path_forall _ _ (path_legs i))) _).
    cbn; funext i j f x.
    rewrite 4 transport_forall_constant, transport_paths_FlFr.
    rewrite concat_pp_p; apply moveR_Vp.
    rewrite 2 (ap_apply_lD2 (path_forall _ _
      (fun i => path_forall _ _ (path_legs i)))).
    rewrite 3 eisretr.
    apply path_legs_comm.
  Qed.

  (** Given a cocone [C] to [X] and a map from [X] to [Y], one can postcompose each map of [C] to get a cocone to [Y]. *)

  Definition cocone_postcompose (C : Cocone D X) {Y : Type}
    : (X -> Y) -> Cocone D Y.
  Proof.
    intros f.
    srapply Build_Cocone; intro i.
    1: exact (f o C i).
    intros j g x.
    exact (ap f (legs_comm _ i j g x)).
  Defined. (* data: a cocone; its legs are computed with *)

  (** ** Universality of a cocone. *)

  (** A colimit will be the extremity of a universal cocone. *)

  (** A cocone [C] over [D] to [X] is said universal when for all [Y] the map [cocone_postcompose] is an equivalence. In particular, given another cocone [C'] over [D] to [X'] the inverse of the map allows to recover a map [h] : [X] -> [X'] such that [C'] is [C] postcomposed with [h]. The fact that [cocone_postcompose] is an equivalence is an elegant way of stating the usual "unique existence" of category theory. *)

  Class UniversalCocone (C : Cocone D X) := {
    is_universal :: forall Y, IsEquiv (@cocone_postcompose C Y);
  }.
  Coercion is_universal : UniversalCocone >-> Funclass.

End Cocone.

(** Composing with a map composes each leg with it. *)
Example cocone_postcompose_legs `{Funext} {G : PreGraph} {D : Diagram G} {X Y : Type}
  (C : Cocone D X) (f : X -> Y) (i : G) (x : D i)
  : cocone_postcompose C f i x = f (C i x)
  := idpath.
