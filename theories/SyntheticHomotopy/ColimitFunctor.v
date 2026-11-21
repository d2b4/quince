(** Functoriality of abstract colimits. A colimit composed with an
    equivalence of diagrams, or of vertices, is a colimit. A map of
    diagrams induces a map between any colimits of them
    ([functor_colimit]), commuting with the cocones and with composition
    of diagram maps; equivalent diagrams have equivalent colimits, so
    any two colimits of a diagram are equivalent ([colimit_unicity]).
    Maps [Colimit D -> C] are diagram maps from [D] to the constant
    diagram on [C] ([colimit_adjoint]): the colimit is left adjoint to
    the constant diagram, as SyntheticHomotopy/Limit's limit is right
    adjoint to it.

    Adapted from Coq-HoTT (commit fd312335), module Colimits.Colimit
    (lines 282–425); the Coq-HoTT contributors. The module is outside
    the closed core of Coq-HoTT (docs/standards/kernel.md), so it is
    re-proved here, over Combinatorics/Graph's [PreGraph].

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Colimits.Colimit (lines 282–425: section
    FunctorialityColimit, colimit_unicity, colimit_adjoint); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 368 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Combinatorics Require Import Graph.
From Quince.SyntheticHomotopy Require Import Diagram DiagramEquiv Cocone CoconeFunctor
  ConstantDiagram Colimit.

Local Open Scope path_scope.
Local Open Scope diagram_scope.

(** * Functoriality of abstract colimits *)

Section FunctorialityColimit.

  Context `{Funext} {G : PreGraph}.

  (** Colimits are preserved by composition with a (diagram) equivalence. *)

  Definition iscolimit_precompose_equiv {D1 D2 : Diagram G}
    (m : D1 ~d~ D2) {Q : Type}
    : IsColimit D2 Q -> IsColimit D1 Q.
  Proof.
    intros HQ.
    srapply (Build_IsColimit (cocone_precompose m HQ) _).
    apply cocone_precompose_equiv_universality, HQ.
  Defined. (* data: a colimit; its cocone is computed with *)

  Definition iscolimit_postcompose_equiv {D : Diagram G} {Q Q' : Type} (f : Q <~> Q')
    : IsColimit D Q -> IsColimit D Q'.
  Proof.
    intros HQ.
    srapply (Build_IsColimit (cocone_postcompose HQ f) _).
    apply cocone_postcompose_equiv_universality, HQ.
  Defined. (* data: a colimit; its cocone is computed with *)

  (** A diagram map [m : D1 => D2] induces a map between any two colimits of [D1] and [D2]. *)

  Definition functor_colimit {D1 D2 : Diagram G} (m : DiagramMap D1 D2)
    {Q1 Q2} (HQ1 : IsColimit D1 Q1) (HQ2 : IsColimit D2 Q2)
    : Q1 -> Q2 := cocone_postcompose_inv HQ1 (cocone_precompose m HQ2).

  (** And this map commutes with diagram map. *)

  Definition functor_colimit_commute {D1 D2 : Diagram G}
    (m : DiagramMap D1 D2) {Q1 Q2}
    (HQ1 : IsColimit D1 Q1) (HQ2: IsColimit D2 Q2)
    : cocone_precompose m HQ2
      = cocone_postcompose HQ1 (functor_colimit m HQ1 HQ2)
    := (eisretr (cocone_postcompose HQ1) _)^.

  (** Additional coherence with postcompose and precompose. *)

  Definition cocone_precompose_postcompose_comp {D1 D2 : Diagram G}
    (m : DiagramMap D1 D2) {Q1 Q2 : Type} (HQ1 : IsColimit D1 Q1)
    (HQ2 : IsColimit D2 Q2) {T : Type} (t : Q2 -> T)
    : cocone_postcompose HQ1 (t o functor_colimit m HQ1 HQ2)
      = cocone_precompose m (cocone_postcompose HQ2 t).
  Proof.
    lhs napply cocone_postcompose_comp.
    lhs_V exact (ap (fun x => cocone_postcompose x t)
      (functor_colimit_commute m HQ1 HQ2)).
    napply cocone_precompose_postcompose.
  Qed.

  (** In order to show that colimits are functorial, we show that this is true after precomposing with the cocone. *)

  Definition postcompose_functor_colimit_compose {D1 D2 D3 : Diagram G}
    (m : DiagramMap D1 D2) (n : DiagramMap D2 D3)
    {Q1 Q2 Q3} (HQ1 : IsColimit D1 Q1) (HQ2 : IsColimit D2 Q2)
    (HQ3 : IsColimit D3 Q3)
    : cocone_postcompose HQ1 (functor_colimit n HQ2 HQ3 o functor_colimit m HQ1 HQ2)
      = cocone_postcompose HQ1 (functor_colimit (diagram_comp n m) HQ1 HQ3).
  Proof.
    lhs napply cocone_precompose_postcompose_comp.
    lhs_V napply (ap _ (functor_colimit_commute n HQ2 HQ3)).
    lhs napply cocone_precompose_comp.
    napply functor_colimit_commute.
  Qed.

  Definition functor_colimit_compose {D1 D2 D3 : Diagram G}
    (m : DiagramMap D1 D2) (n : DiagramMap D2 D3)
    {Q1 Q2 Q3} (HQ1 : IsColimit D1 Q1) (HQ2 : IsColimit D2 Q2)
    (HQ3 : IsColimit D3 Q3)
    : functor_colimit n HQ2 HQ3 o functor_colimit m HQ1 HQ2
      = functor_colimit (diagram_comp n m) HQ1 HQ3
    := @equiv_inj _ _
      (cocone_postcompose HQ1) (iscolimit_unicocone HQ1 Q3) _ _
      (postcompose_functor_colimit_compose m n HQ1 HQ2 HQ3).

  (** ** Colimits of equivalent diagrams *)

  (** Now we have that two equivalent diagrams have equivalent colimits. *)

  Context {D1 D2 : Diagram G} (m : D1 ~d~ D2) {Q1 Q2}
    (HQ1 : IsColimit D1 Q1) (HQ2 : IsColimit D2 Q2).

  Definition functor_colimit_eissect
    : functor_colimit m HQ1 HQ2
      o functor_colimit (diagram_equiv_inv m) HQ2 HQ1 == idmap.
  Proof.
    apply ap10.
    srapply (equiv_inj (cocone_postcompose HQ2) _).
    1: apply HQ2.
    etransitivity.
    2:symmetry; apply cocone_postcompose_identity.
    etransitivity.
    1: apply cocone_postcompose_comp.
    rewrite eisretr, cocone_precompose_postcompose, eisretr.
    rewrite cocone_precompose_comp, diagram_inv_is_section.
    apply cocone_precompose_identity.
  Qed.

  Definition functor_colimit_eisretr
    : functor_colimit (diagram_equiv_inv m) HQ2 HQ1
      o functor_colimit m HQ1 HQ2 == idmap.
  Proof.
    apply ap10.
    srapply (equiv_inj (cocone_postcompose HQ1) _).
    1: apply HQ1.
    etransitivity.
    2:symmetry; apply cocone_postcompose_identity.
    etransitivity.
    1: apply cocone_postcompose_comp.
    rewrite eisretr, cocone_precompose_postcompose, eisretr.
    rewrite cocone_precompose_comp, diagram_inv_is_retraction.
    apply cocone_precompose_identity.
  Qed.

  #[export] Instance isequiv_functor_colimit
    : IsEquiv (functor_colimit m HQ1 HQ2)
    := isequiv_adjointify _ _
      functor_colimit_eissect functor_colimit_eisretr.

  Definition equiv_functor_colimit : Q1 <~> Q2
    := Build_Equiv _ _ _ isequiv_functor_colimit.

End FunctorialityColimit.

(** * Unicity of colimits *)

(** A particular case of the functoriality result is that all colimits of a diagram are equivalent (and hence equal in presence of univalence). *)

Theorem colimit_unicity `{Funext} {G : PreGraph} {D : Diagram G} {Q1 Q2 : Type}
  (HQ1 : IsColimit D Q1) (HQ2 : IsColimit D Q2)
  : Q1 <~> Q2.
Proof.
  srapply equiv_functor_colimit.
  srapply (Build_diagram_equiv (diagram_idmap D)).
Defined. (* data: an equivalence; its map is computed with *)

(** * Colimits are left adjoint to constant diagram *)

Theorem colimit_adjoint `{Funext} {G : PreGraph} {D : Diagram G} {C : Type}
  : (Colimit D -> C) <~> DiagramMap D (diagram_const C).
Proof.
  symmetry.
  refine (equiv_colimit_rec C oE _).
  apply equiv_diagram_const_cocone.
Defined. (* data: an equivalence; its maps are computed with *)

(** The map [functor_colimit] induces composes the second cocone with the diagram map. *)
Example functor_colimit_Colimit `{Funext} {G : PreGraph} {D1 D2 : Diagram G}
  (m : DiagramMap D1 D2) (i : G) (x : D1 i)
  : functor_colimit m (iscolimit_colimit D1) (iscolimit_colimit D2) (colim i x)
    = colim i (m i x)
  := idpath.

(** A map out of the colimit is, at [x : D i], the map at [colim i x]. *)
Example colimit_adjoint_obj `{Funext} {G : PreGraph} {D : Diagram G} {C : Type}
  (f : Colimit D -> C) (i : G) (x : D i)
  : colimit_adjoint f i x = f (colim i x)
  := idpath.
