(** Morphisms of short exact sequences of abelian groups. A morphism
    from [A -> E -> B] to [X -> F -> Y] is a homomorphism on each of the
    three groups, making both squares commute: a natural transformation
    between the two diagrams. Morphisms have identities and composites.

    Re-proved from Coq-HoTT Algebra.AbSES.Core ([AbSESMorphism],
    [issig_AbSESMorphism], [abses_morphism_id],
    [absesmorphism_compose]). The components are maps with
    [IsGroupHom] fields, where Coq-HoTT's are group homomorphisms, and
    the squares are stated pointwise in the same direction.

    Contents:
    1. Morphisms, identities and composites

    Layer: Algebra.
    Dependencies: GroupHom, AbSES; Hierarchy Operations, Notations,
    Monoid, Group, AlgebraStructures; HoTT Basics, Types.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Algebra Require Import GroupHom AbSES.

(** * 1. Morphisms, identities and composites *)

Record AbSESMorphism {A X B Y : AbGroup} (E : AbSES B A) (F : AbSES Y X) := {
  component1 : A -> X ;
  component2 : E -> F ;
  component3 : B -> Y ;
  isgrouphom_component1 :: IsGroupHom (abgroup_op A) (abgroup_op X) component1 ;
  isgrouphom_component2 :: IsGroupHom (abgroup_op E) (abgroup_op F) component2 ;
  isgrouphom_component3 :: IsGroupHom (abgroup_op B) (abgroup_op Y) component3 ;
  left_square : forall a, abses_inclusion F (component1 a) = component2 (abses_inclusion E a) ;
  right_square : forall e, abses_projection F (component2 e) = component3 (abses_projection E e) }.

Arguments Build_AbSESMorphism {A X B Y E F} component1 component2 component3
  {isgrouphom_component1 isgrouphom_component2 isgrouphom_component3} left_square right_square.
Arguments component1 {A X B Y E F} _ _.
Arguments component2 {A X B Y E F} _ _.
Arguments component3 {A X B Y E F} _ _.
Arguments left_square {A X B Y E F} _ _.
Arguments right_square {A X B Y E F} _ _.

Definition issig_AbSESMorphism {A X B Y : AbGroup} {E : AbSES B A} {F : AbSES Y X}
  : {f1 : A -> X & {f2 : E -> F & {f3 : B -> Y &
      {_ : IsGroupHom (abgroup_op A) (abgroup_op X) f1 &
      {_ : IsGroupHom (abgroup_op E) (abgroup_op F) f2 &
      {_ : IsGroupHom (abgroup_op B) (abgroup_op Y) f3 &
      {_ : forall a, abses_inclusion F (f1 a) = f2 (abses_inclusion E a) &
      forall e, abses_projection F (f2 e) = f3 (abses_projection E e)}}}}}}}
    <~> AbSESMorphism E F
  := ltac:(issig).

Definition abses_morphism_id {A B : AbGroup} (E : AbSES B A) : AbSESMorphism E E
  := Build_AbSESMorphism idmap idmap idmap (fun _ => idpath) (fun _ => idpath).

(** [f] then [g], written [g] first as Coq-HoTT writes it. *)
Definition absesmorphism_compose {A0 A1 A2 B0 B1 B2 : AbGroup}
  {E : AbSES B0 A0} {F : AbSES B1 A1} {G : AbSES B2 A2}
  (g : AbSESMorphism F G) (f : AbSESMorphism E F)
  : AbSESMorphism E G
  := Build_AbSESMorphism (component1 g o component1 f) (component2 g o component2 f)
       (component3 g o component3 f)
       (fun a => left_square g _ @ ap (component2 g) (left_square f a))
       (fun e => right_square g _ @ ap (component3 g) (right_square f e)).

Example absesmorphism_compose_component2 {A0 A1 A2 B0 B1 B2 : AbGroup}
  {E : AbSES B0 A0} {F : AbSES B1 A1} {G : AbSES B2 A2}
  (g : AbSESMorphism F G) (f : AbSESMorphism E F) (e : E)
  : component2 (absesmorphism_compose g f) e = component2 g (component2 f e)
  := idpath.

Example abses_morphism_id_component1 {A B : AbGroup} (E : AbSES B A) (a : A)
  : component1 (abses_morphism_id E) a = a
  := idpath.
