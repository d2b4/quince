(** Limits of diagrams of types. A limit of [D] is a type with a
    universal cone over [D]; every diagram has one, [Limit D], the type
    of families of points of its types compatible along the edges. A
    map of diagrams induces a map of limits, commuting with the cones;
    equivalent diagrams have equivalent limits, so any two limits of a
    diagram are equivalent ([limit_unicity]). Maps [C -> Limit D] are
    diagram maps from the constant diagram on [C] to [D]
    ([limit_adjoint]): the limit is right adjoint to the constant
    diagram.

    Categories/Diagram has limits in a precategory, as a vertex with a
    cone through which every cone factors uniquely; these are limits in
    the universe.

    Adapted from Coq-HoTT (commit fd312335), module Limits.Limit (lines
    1–189); the Coq-HoTT contributors. The module is outside the closed
    core of Coq-HoTT (docs/standards/kernel.md), so it is re-proved
    here, over Combinatorics/Graph's [PreGraph].

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Limits.Limit; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 150 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Combinatorics Require Import Graph.
From Quince.SyntheticHomotopy Require Import Diagram DiagramEquiv Cone ConeFunctor
  ConstantDiagram.

Local Open Scope path_scope.
Local Open Scope diagram_scope.

(** * Limits *)

(** A Limit is the extremity of a cone. *)

Class IsLimit {G : PreGraph} (D : Diagram G) (Q : Type) := {
  islimit_cone :: Cone Q D;
  islimit_unicone : UniversalCone islimit_cone;
}.

Coercion islimit_cone : IsLimit >-> Cone.

Arguments Build_IsLimit {G D Q} C H : rename.
Arguments islimit_cone {G D Q} C : rename.
Arguments islimit_unicone {G D Q} H : rename.

(** [cone_precompose_inv] is defined for convenience: it is only the inverse of [cone_precompose]. It allows to recover the map [h] from a cone [C']. *)

Definition cone_precompose_inv {G : PreGraph} {D : Diagram G} {Q X}
  (H : IsLimit D Q) (C' : Cone X D) : X -> Q
  := @equiv_inv _ _ _ (islimit_unicone H X) C'.

(** * Existence of limits *)

Record Limit {G : PreGraph} (D : Diagram G) := {
  lim : forall i, D i;
  limp : forall i j (g : edge G i j), D _f g (lim i) = lim j;
}.

Arguments Build_Limit {G D} lim limp.
Arguments lim {G D} _ i.
Arguments limp {G D} _ i j g.

Definition cone_limit {G : PreGraph} (D : Diagram G) : Cone (Limit D) D.
Proof.
  srapply Build_Cone.
  + intros i x.
    exact (lim x i).
  + intros i j g x.
    apply limp.
Defined. (* data: a cone; its legs are computed with *)

#[export] Instance unicone_limit {G : PreGraph} (D : Diagram G)
  : UniversalCone (cone_limit D).
Proof.
  srapply Build_UniversalCone; intro Y.
  srapply isequiv_adjointify.
  { intros c y.
    srapply Build_Limit.
    { intro i.
      exact (legs c i y). }
    intros i j g.
    apply legs_comm. }
  all: intro; reflexivity.
Defined. (* data: an instance of IsEquiv, whose inverse is computed with *)

#[export] Instance islimit_limit {G : PreGraph} (D : Diagram G) : IsLimit D (Limit D)
  := Build_IsLimit (cone_limit _) _.

(** * Functoriality of limits *)

Section FunctorialityLimit.

  Context `{Funext} {G : PreGraph}.

  (** Limits are preserved by composition with a (diagram) equivalence. *)

  Definition islimit_precompose_equiv {D : Diagram G} {Q Q' : Type} (f : Q <~> Q')
    : IsLimit D Q' -> IsLimit D Q.
  Proof.
    intros HQ.
    srapply (Build_IsLimit (cone_precompose HQ f) _).
    apply cone_precompose_equiv_universality, HQ.
  Defined. (* data: a limit; its cone is computed with *)

  Definition islimit_postcompose_equiv {D1 D2 : Diagram G} (m : D1 ~d~ D2)
    {Q : Type} : IsLimit D1 Q -> IsLimit D2 Q.
  Proof.
    intros HQ.
    srapply (Build_IsLimit (cone_postcompose m HQ) _).
    apply cone_postcompose_equiv_universality, HQ.
  Defined. (* data: a limit; its cone is computed with *)

  (** A diagram map [m] : [D1] => [D2] induces a map between any two limits of [D1] and [D2]. *)

  Definition functor_limit {D1 D2 : Diagram G} (m : DiagramMap D1 D2)
    {Q1 Q2} (HQ1 : IsLimit D1 Q1) (HQ2 : IsLimit D2 Q2)
    : Q1 -> Q2 := cone_precompose_inv HQ2 (cone_postcompose m HQ1).

  (** And this map commutes with diagram map. *)

  Definition functor_limit_commute {D1 D2 : Diagram G}
    (m : DiagramMap D1 D2) {Q1 Q2}
    (HQ1 : IsLimit D1 Q1) (HQ2 : IsLimit D2 Q2)
    : cone_postcompose m HQ1
      = cone_precompose HQ2 (functor_limit m HQ1 HQ2)
    := (eisretr (cone_precompose HQ2) _)^.

  (** ** Limits of equivalent diagrams *)

  (** Now we have than two equivalent diagrams have equivalent limits. *)

  Context {D1 D2 : Diagram G} (m : D1 ~d~ D2) {Q1 Q2}
    (HQ1 : IsLimit D1 Q1) (HQ2 : IsLimit D2 Q2).

  Definition functor_limit_eissect
    : functor_limit m HQ1 HQ2
      o functor_limit (diagram_equiv_inv m) HQ2 HQ1 == idmap.
  Proof.
    apply ap10.
    srapply (equiv_inj (cone_precompose HQ2) _).
    1: apply HQ2.
    etransitivity.
    2:symmetry; apply cone_precompose_identity.
    etransitivity.
    1: apply cone_precompose_comp.
    rewrite eisretr, cone_postcompose_precompose, eisretr.
    rewrite cone_postcompose_comp, diagram_inv_is_section.
    apply cone_postcompose_identity.
  Qed.

  Definition functor_limit_eisretr
    : functor_limit (diagram_equiv_inv m) HQ2 HQ1
      o functor_limit m HQ1 HQ2 == idmap.
  Proof.
    apply ap10.
    srapply (equiv_inj (cone_precompose HQ1) _).
    1: apply HQ1.
    etransitivity.
    2:symmetry; apply cone_precompose_identity.
    etransitivity.
    1: apply cone_precompose_comp.
    rewrite eisretr, cone_postcompose_precompose, eisretr.
    rewrite cone_postcompose_comp, diagram_inv_is_retraction.
    apply cone_postcompose_identity.
  Qed.

  #[export] Instance isequiv_functor_limit
    : IsEquiv (functor_limit m HQ1 HQ2)
    := isequiv_adjointify _ _
      functor_limit_eissect functor_limit_eisretr.

  Definition equiv_functor_limit : Q1 <~> Q2
    := Build_Equiv _ _ _ isequiv_functor_limit.

End FunctorialityLimit.

(** * Unicity of limits *)

(** A particular case of the functoriality result is that all limits of a diagram are equivalent (and hence equal in presence of univalence). *)

Theorem limit_unicity `{Funext} {G : PreGraph} {D : Diagram G} {Q1 Q2 : Type}
  (HQ1 : IsLimit D Q1) (HQ2 : IsLimit D Q2)
  : Q1 <~> Q2.
Proof.
  srapply equiv_functor_limit.
  srapply (Build_diagram_equiv (diagram_idmap D)).
Defined. (* data: an equivalence; its map is computed with *)

(** * Limits are right adjoint to constant diagram *)

Theorem limit_adjoint {G : PreGraph} {D : Diagram G} {C : Type}
  : (C -> Limit D) <~> DiagramMap (diagram_const C) D.
Proof.
  srapply equiv_adjointify.
  { intro f.
    srapply Build_DiagramMap.
    { intros i c.
      apply lim, f, c. }
    intros i j g x.
    apply limp. }
  { intros [f p] c.
    srapply Build_Limit.
    { intro i.
      apply f, c. }
    intros i j g.
    apply p. }
  1,2: intro; reflexivity.
Defined. (* data: an equivalence; its maps are computed with *)

(** The cone of [Limit D] projects a compatible family to its points. *)
Example cone_limit_legs {G : PreGraph} (D : Diagram G) (x : Limit D) (i : G)
  : cone_limit D i x = lim x i
  := idpath.

(** The map a cone induces into [Limit D] takes a point to its images under the legs. *)
Example cone_precompose_inv_limit {G : PreGraph} {D : Diagram G} {X : Type}
  (C : Cone X D) (x : X) (i : G)
  : lim (cone_precompose_inv (islimit_limit D) C x) i = C i x
  := idpath.

(** A map into [Limit D] corresponds to the diagram map of its points. *)
Example limit_adjoint_obj {G : PreGraph} {D : Diagram G} {C : Type}
  (f : C -> Limit D) (i : G) (c : C)
  : limit_adjoint f i c = lim (f c) i
  := idpath.
