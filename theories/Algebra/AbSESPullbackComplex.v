(** Pulling back short exact sequences along the projection, along
    homotopic maps and along a complex. Pulling a sequence
    [A -> E -> B] back along its own projection gives the split
    sequence; pulling back along homotopic homomorphisms gives the same
    sequence; and so pulling back along a complex [f, g] with
    [g ∘ f = 0] is a complex of pointed maps, in particular along the
    two maps of a short exact sequence.

    Re-proved from Coq-HoTT Algebra.AbSES.Pullback
    ([abses_pullback_projection_morphism] to
    [iscomplex_pullback_abses]). A complex of homomorphisms is a
    pointwise path [g (f b) = 0]; the complexes of pointed maps are
    HoTT's [IsComplex].

    Contents:
    1. Along the projection
    2. Along homotopic maps
    3. Along a complex

    Layer: Algebra.
    Dependencies: GroupHom, Biproduct, GroupPullback, AbPullback,
    AbGroupPath, AbSES, AbSESPath, AbSESWild, AbSESPathData,
    AbSESMorphism, AbSESPullback, AbSESPullbackFunctor,
    AbSESPullbackLaws; Categories WildCore, WildBasepointFunctor,
    WildNatTrans, WildNatEquiv; Hierarchy Operations, Notations, Monoid,
    Group, AlgebraStructures; HoTT Basics, Types, Pointed.Core,
    Homotopy.ExactSequence.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core Homotopy.ExactSequence.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Categories Require Import WildCore WildBasepointFunctor WildNatTrans WildNatEquiv.
From Quince.Algebra Require Import GroupHom Biproduct GroupPullback AbPullback AbGroupPath
  AbSES AbSESPath AbSESWild AbSESPathData AbSESMorphism AbSESPullback AbSESPullbackFunctor
  AbSESPullbackLaws.

Local Open Scope wild_scope.
Local Open Scope pointed_scope.

#[local] Existing Instance abgroup_const.

(** * 1. Along the projection *)

(** [(a, e) ↦ i a + e] over the projection. *)
Definition abses_pullback_projection_morphism {B A : AbGroup} (E : AbSES B A)
  : AbSESMorphism (abses_split E A) E.
Proof.
  snapply (Build_AbSESMorphism (E := abses_split E A) (F := E) idmap
             (biprod_rec (opY := abgroup_op E) (abses_inclusion E) idmap) (abses_projection E)).
  1-3: exact _.
  - intro a; exact (monoid_unit_r _)^.
  - intros [a e]; cbn.
    refine (grouphom_op _ _ _ @ _).
    exact (ap (fun x => abgroup_op B x _) (iscomplex_abses E a) @ monoid_unit_l _).
Defined. (* data: a morphism of sequences, read by abses_pullback_projection *)

Example abses_pullback_projection_morphism_component2 {B A : AbGroup} (E : AbSES B A)
  (a : A) (e : E)
  : component2 (abses_pullback_projection_morphism E) (a, e)
    = abgroup_op E (abses_inclusion E a) e
  := idpath.

(** Pulling [E] back along its projection splits. *)
Definition abses_pullback_projection `{Univalence} {B A : AbGroup} (E : AbSES B A)
  : abses_split E A = abses_pullback (abses_projection E) E
  := abses_pullback_component1_id (abses_pullback_projection_morphism E) (fun _ => idpath).

(** * 2. Along homotopic maps *)

Section Homotopic.

  Context {A B B' : AbGroup} (f f' : B -> B')
    `{!IsGroupHom (abgroup_op B) (abgroup_op B') f} `{!IsGroupHom (abgroup_op B) (abgroup_op B') f'}
    (h : f == f').

  (** [(e, b) ↦ (e, b)]. *)
  Definition abses_pullback_homotopic'
    : abses_pullback (A := A) f $=> abses_pullback f'.
  Proof.
    intro E.
    snrefine ((Build_Equiv _ _ (functor_grp_pullback (abses_projection E) f (abses_projection E) f'
                 idmap idmap idmap (fun _ => idpath) h) _; _); (_, _)).
    - exact (isequiv_functor_grp_pullback _ _ _ _ _ _ _ _ _).
    - exact (isgrouphom_functor_grp_pullback _ _ _ _ _ _ _ _ _).
    - intro a; apply path_sigma_hprop; reflexivity.
    - intro x; reflexivity.
  Defined. (* data: path data, computed with *)

  Definition abses_pullback_homotopic `{Univalence}
    : abses_pullback (A := A) f == abses_pullback f'
    := fun E => equiv_path_abses_iso (abses_pullback_homotopic' E).

  Definition abses_pullback_phomotopic'
    : PointedTransformation (abses_pullback' (A := A) f) (abses_pullback' f').
  Proof.
    exists abses_pullback_homotopic'.
    intros [[[a b'] b] c]; cbn in c.
    apply path_sigma_hprop; cbn.
    exact (path_prod' (path_prod' idpath (c @ h b)) idpath).
  Defined. (* data: a pointed transformation, read by abses_pullback_phomotopic *)

  Definition abses_pullback_phomotopic `{Univalence}
    : abses_pullback_pmap (A := A) f ==* abses_pullback_pmap f'
    := equiv_ptransformation_phomotopy abses_pullback_phomotopic'.

End Homotopic.

Example abses_pullback_homotopic'_pr1 {A B B' : AbGroup} (f f' : B -> B')
  `{!IsGroupHom (abgroup_op B) (abgroup_op B') f} `{!IsGroupHom (abgroup_op B) (abgroup_op B') f'}
  (h : f == f') (E : AbSES B' A) (x : abses_pullback f E)
  : grp_pullback_pr1 _ _ ((abses_pullback_homotopic' f f' h E).1 x)
    = grp_pullback_pr1 (abses_projection E) f x
  := idpath.

(** * 3. Along a complex *)

Definition iscomplex_abses_pullback' {A B0 B1 B2 : AbGroup} (f : B0 -> B1) (g : B1 -> B2)
  `{!IsGroupHom (abgroup_op B0) (abgroup_op B1) f} `{!IsGroupHom (abgroup_op B1) (abgroup_op B2) g}
  (h : forall b, g (f b) = abgroup_unit B2)
  : PointedTransformation
      (basepointpreservingfunctor_compose (abses_pullback' (A := A) g) (abses_pullback' f))
      (@pmap_abses_const B0 A B2 A)
  := ptransformation_compose (abses_pullback_pcompose' f g)
       (ptransformation_compose (abses_pullback_phomotopic' (g o f) (fun _ => abgroup_unit B2) h)
          (ptransformation_inverse _ _ abses_pullback_pconst')).

(** Pulling back along a complex is a complex. *)
Definition iscomplex_abses_pullback `{Univalence} {A B0 B1 B2 : AbGroup}
  (f : B0 -> B1) (g : B1 -> B2)
  `{!IsGroupHom (abgroup_op B0) (abgroup_op B1) f} `{!IsGroupHom (abgroup_op B1) (abgroup_op B2) g}
  (h : forall b, g (f b) = abgroup_unit B2)
  : IsComplex (abses_pullback_pmap (A := A) g) (abses_pullback_pmap f).
Proof.
  refine (to_pointed_compose _ _ @* _ @* pmap_abses_const_to_pointed^*).
  exact (equiv_ptransformation_phomotopy (iscomplex_abses_pullback' f g h)).
Defined. (* data: a pointed homotopy, computed with *)

(** Pulling back along the two maps of a short exact sequence is a
    complex. *)
Definition iscomplex_pullback_abses `{Univalence} {A B C : AbGroup} (E : AbSES C B)
  : IsComplex (abses_pullback_pmap (A := A) (abses_projection E))
      (abses_pullback_pmap (abses_inclusion E))
  := iscomplex_abses_pullback _ _ (iscomplex_abses E).
