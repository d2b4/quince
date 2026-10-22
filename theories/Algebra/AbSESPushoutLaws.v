(** Pushing short exact sequences out along a map that factors
    through the middle, along the identity, along homotopic maps and
    along a composite. A map [f : A -> A'] that extends over the middle
    of [E] pushes [E] out to the split sequence, so pushing [E] out
    along its own inclusion or along the zero map gives the split
    sequence, and pushing a fixed [E] out is a pointed map from the
    homomorphisms [A -> G]. Pushing out along the identity is the
    identity, along homotopic maps gives homotopic functors, and along
    [g ∘ f] is pushing out along [f] then along [g]; each as path data,
    as paths under univalence, and, for the pointed maps of
    [AbSESPushoutFunctor], as pointed transformations and pointed
    homotopies.

    Re-proved from Coq-HoTT Algebra.AbSES.Pushout
    ([abses_pushout_trivial_morphism] to [abses_pushout_pcompose]),
    without the four functor instances on [AbGroup^op]
    ([is0functor_abses'01] to [is1functor_abses01]), for want of a
    wild category of abelian groups, as in [AbSESPullbackFiber]. The
    maps of middles are [AbPushoutMaps.functor_ab_pushout] and
    [ab_pushout_rec]; the 2-cells are checked on representatives. The
    homomorphisms [A -> G] are [AbHom.ab_hom], pointed at zero.

    Contents:
    1. Trivial pushouts
    2. The identity
    3. Homotopic maps
    4. Composites

    Layer: Algebra.
    Dependencies: GroupHom, QuotientGroup, Biproduct, AbHom, AbPushout,
    AbPushoutMaps, AbGroupPath, AbSES, AbSESPath, AbSESMorphism, AbSESWild,
    AbSESPathData, AbSESPullback, AbSESPushout, AbSESPushoutFunctor;
    Categories Category, WildCore, WildBasepointFunctor, WildGroupoid,
    WildNatTrans, WildNatEquiv; Hierarchy Operations, Notations, Monoid,
    Group, AlgebraStructures; HoTT Basics, Types, Truncations,
    Colimits.Quotient, Pointed.Core.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient Pointed.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Categories Require Import Category WildCore WildBasepointFunctor WildGroupoid
  WildNatTrans WildNatEquiv.
From Quince.Algebra Require Import GroupHom QuotientGroup Biproduct AbHom AbPushout AbPushoutMaps
  AbGroupPath AbSES AbSESPath AbSESMorphism AbSESWild AbSESPathData AbSESPullback AbSESPushout
  AbSESPushoutFunctor.

Local Open Scope wild_scope.
Local Open Scope pointed_scope.

#[local] Existing Instance abgroup_const.

(** * 1. Trivial pushouts *)

(** A map [phi : E -> A'] restricting to [f] on [A] gives a morphism
    from [E] to the split sequence over [f]: [e ↦ (phi e, p e)]. *)
Definition abses_pushout_trivial_morphism {B A A' : AbGroup} (E : AbSES B A) (f : A -> A')
  `{!IsGroupHom (abgroup_op A) (abgroup_op A') f} (phi : E -> A')
  `{!IsGroupHom (abgroup_op E) (abgroup_op A') phi} (k : forall a, f a = phi (abses_inclusion E a))
  : AbSESMorphism E (abses_split B A')
  := Build_AbSESMorphism (E := E) (F := abses_split B A') f
       (biprod_corec phi (abses_projection E)) idmap
       (fun a => path_prod' (k a) (iscomplex_abses E a)^) (fun _ => idpath).

Example abses_pushout_trivial_morphism_component2 {B A A' : AbGroup} (E : AbSES B A)
  (f : A -> A') `{!IsGroupHom (abgroup_op A) (abgroup_op A') f} (phi : E -> A')
  `{!IsGroupHom (abgroup_op E) (abgroup_op A') phi} (k : forall a, f a = phi (abses_inclusion E a))
  (e : E)
  : component2 (abses_pushout_trivial_morphism E f phi k) e = (phi e, abses_projection E e)
  := idpath.

(** Pushing [E] out along its inclusion gives the split sequence. *)
Definition abses_pushout_inclusion_morphism {B A : AbGroup} (E : AbSES B A)
  : AbSESMorphism E (abses_split B E)
  := abses_pushout_trivial_morphism E (abses_inclusion E) idmap (fun _ => idpath).

Definition abses_pushout_inclusion' `{Univalence} {B A : AbGroup} (E : AbSES B A)
  : abses_path_data_iso (abses_pushout (abses_inclusion E) E) (abses_split B E)
  := abses_pushout_component3_id' (abses_pushout_inclusion_morphism E) (fun _ => idpath).

Definition abses_pushout_inclusion `{Univalence} {B A : AbGroup} (E : AbSES B A)
  : abses_pushout (abses_inclusion E) E = abses_split B E
  := equiv_path_abses_iso (abses_pushout_inclusion' E).

(** Pushing out along the zero map gives the split sequence. *)
Definition abses_pushout_const_morphism {B A A' : AbGroup} (E : AbSES B A)
  : AbSESMorphism E (abses_split B A')
  := abses_pushout_trivial_morphism E (fun _ => abgroup_unit A') (fun _ => abgroup_unit A')
       (fun _ => idpath).

Definition abses_pushout_const' `{Univalence} {B A A' : AbGroup} (E : AbSES B A)
  : abses_path_data_iso (abses_pushout (fun _ : A => abgroup_unit A') E) (abses_split B A')
  := abses_pushout_component3_id' (abses_pushout_const_morphism E) (fun _ => idpath).

Definition abses_pushout_const `{Univalence} {B A A' : AbGroup} (E : AbSES B A)
  : abses_pushout (fun _ : A => abgroup_unit A') E = abses_split B A'
  := equiv_path_abses_iso (abses_pushout_const' E).

(** Pushing a fixed sequence out, as a pointed map of the map. *)
Definition abses_pushout_abses `{Univalence} {B A G : AbGroup} (E : AbSES B A)
  : [ab_hom (opA := abgroup_op A) (opB := abgroup_op G) (eB := abgroup_unit G)
       (invB := abgroup_inv G),
     abgroup_unit (ab_hom (opA := abgroup_op A) (opB := abgroup_op G) (eB := abgroup_unit G)
       (invB := abgroup_inv G))]
    ->* pabses B G
  := Build_pMap (fun g => abses_pushout g.1 (IsGroupHom0 := g.2) E) (abses_pushout_const E).

Example abses_pushout_abses_apply `{Univalence} {B A G : AbGroup} (E : AbSES B A)
  (g : hom_carrier (opA := abgroup_op A) (opB := abgroup_op G))
  : abses_pushout_abses E g = abses_pushout g.1 (IsGroupHom0 := g.2) E
  := idpath.

(** * 2. The identity *)

Definition abses_pushout_id' `{Univalence} {A B : AbGroup} (E : AbSES B A)
  : abses_path_data_iso (abses_pushout (idmap : A -> A) E) E
  := abses_pushout_component3_id' (abses_morphism_id E) (fun _ => idpath).

Definition abses_pushout_id `{Univalence} {A B : AbGroup} (E : AbSES B A)
  : abses_pushout (idmap : A -> A) E = E
  := equiv_path_abses_iso (abses_pushout_id' E).

Example abses_pushout_id'_class `{Univalence} {A B : AbGroup} (E : AbSES B A) (a : A) (e : E)
  : (abses_pushout_id' E).1 (qclass _ (a, e)) = abgroup_op E (abses_inclusion E a) e
  := idpath.

Definition abses_pushout_pmap_id `{Univalence} {A B : AbGroup}
  : abses_pushout_pmap (B := B) (idmap : A -> A) ==* pmap_idmap.
Proof.
  snapply Build_pHomotopy.
  1: exact abses_pushout_id.
  refine (_ @ (concat_p1 _)^).
  apply (ap equiv_path_abses_iso), path_sigma_hprop, path_abgroup_iso.
  srapply Quotient_ind_hprop; intros [a [a0 b]]; reflexivity.
Defined. (* data: a pointed homotopy, computed with *)

(** * 3. Homotopic maps *)

Section Homotopic.

  Context `{Univalence} {A A' B : AbGroup} (f f' : A -> A')
    `{!IsGroupHom (abgroup_op A) (abgroup_op A') f}
    `{!IsGroupHom (abgroup_op A) (abgroup_op A') f'}
    (h : f == f').

  (** [[(a', e)] ↦ [(a', e)]]. *)
  Definition abses_pushout_homotopic_map (E : AbSES B A)
    : abses_pushout f E -> abses_pushout f' E
    := functor_ab_pushout f (abses_inclusion E) f' (abses_inclusion E) idmap idmap idmap h
         (fun _ => idpath).

  Definition abses_pushout_homotopic' : abses_pushout (B := B) f $=> abses_pushout f'.
  Proof.
    intro E.
    refine (abses_path_data_to_iso (abses_pushout_homotopic_map E; (_, _, _))).
    - intro a'; apply functor_ab_pushout_inl.
    - srapply Quotient_ind_hprop; intros [a' e]; cbn.
      exact (ap (abgroup_op B _) (ap (abses_projection E) (monoid_unit_l _)^)).
  Defined. (* data: path data, computed with *)

  Definition abses_pushout_homotopic : abses_pushout (B := B) f == abses_pushout f'
    := equiv_path_data_homotopy _ _ abses_pushout_homotopic'.

  Definition abses_pushout_phomotopic' : abses_pushout' (B := B) f $=>* abses_pushout' f'.
  Proof.
    exists abses_pushout_homotopic'.
    apply gpd_moveL_hV.
    srapply Quotient_ind_hprop; intros [a' [a b]]; cbn.
    exact (path_prod' (ap011 (abgroup_op A') (monoid_unit_r a') (ap f' (monoid_unit_l a) @ (h a)^))
             (ap (abgroup_op B _) (monoid_unit_l b))).
  Defined. (* data: a pointed transformation, read by abses_pushout_phomotopic *)

  Definition abses_pushout_phomotopic
    : abses_pushout_pmap (B := B) f ==* abses_pushout_pmap f'
    := equiv_ptransformation_phomotopy abses_pushout_phomotopic'.

End Homotopic.

Example abses_pushout_homotopic_map_class `{Univalence} {A A' B : AbGroup} (f f' : A -> A')
  `{!IsGroupHom (abgroup_op A) (abgroup_op A') f} `{!IsGroupHom (abgroup_op A) (abgroup_op A') f'}
  (h : f == f') (E : AbSES B A) (a' : A') (e : E)
  : abses_pushout_homotopic_map f f' h E (qclass _ (a', e))
    = qclass _ (abgroup_op A' a' (abgroup_unit A'), abgroup_op E (abgroup_unit E) e)
  := idpath.

(** * 4. Composites *)

Section Compose.

  Context `{Univalence} {A0 A1 A2 B : AbGroup} (f : A0 -> A1) (g : A1 -> A2)
    `{!IsGroupHom (abgroup_op A0) (abgroup_op A1) f}
    `{!IsGroupHom (abgroup_op A1) (abgroup_op A2) g}.

  (** [[(a2, e)] ↦ [(a2, [(0, e)])]]. *)
  Definition abses_pushout_compose_map (E : AbSES B A0)
    : abses_pushout (g o f) E -> abses_pushout g (abses_pushout f E)
    := ab_pushout_rec (g o f) (abses_inclusion E)
         (abses_inclusion (abses_pushout g (abses_pushout f E)))
         (abses_pushout_inr g (abses_pushout f E) o abses_pushout_inr f E)
         (fun a => left_square (abses_pushout_morphism _ g) (f a)
                   @ ap (abses_pushout_inr g (abses_pushout f E))
                       (left_square (abses_pushout_morphism E f) a)).

  Definition abses_pushout_compose'
    : abses_pushout (B := B) (g o f) $=> abses_pushout g o abses_pushout f.
  Proof.
    intro E.
    refine (abses_path_data_to_iso (abses_pushout_compose_map E; (_, _, _))).
    - intro a2; apply ab_pushout_rec_beta_inl.
    - srapply Quotient_ind_hprop; intros [a2 e]; cbn.
      exact (ap (abgroup_op B _) ((monoid_unit_l _)^
               @ ap (abgroup_op B _) (ap (abses_projection E) (monoid_unit_l _)^))).
  Defined. (* data: path data, computed with *)

  Definition abses_pushout_compose
    : abses_pushout (B := B) (g o f) == abses_pushout g o abses_pushout f
    := equiv_path_data_homotopy _ _ abses_pushout_compose'.

  Definition abses_pushout_pcompose'
    : abses_pushout' (B := B) (g o f)
      $=>* basepointpreservingfunctor_compose (abses_pushout' f) (abses_pushout' g).
  Proof.
    exists abses_pushout_compose'.
    apply gpd_moveL_hV.
    srapply Quotient_ind_hprop; intros [a2 [a0 b]]; cbn.
    apply path_prod'; simpl; [| repeat rewrite monoid_unit_l; reflexivity].
    exact (ap011 (abgroup_op A2) (monoid_unit_r _ @ monoid_unit_r _)
             (ap g (monoid_unit_l _ @ ap (fun w => abgroup_op A1 w _) (monoid_unit_l _)
                    @ monoid_unit_l _ @ ap f (monoid_unit_l _)))).
  Defined. (* data: a pointed transformation, read by abses_pushout_pcompose *)

  Definition abses_pushout_pcompose
    : abses_pushout_pmap (B := B) (g o f) ==* abses_pushout_pmap g o* abses_pushout_pmap f
    := equiv_ptransformation_phomotopy abses_pushout_pcompose' @* (to_pointed_compose _ _)^*.

End Compose.

Example abses_pushout_compose_map_class `{Univalence} {A0 A1 A2 B : AbGroup}
  (f : A0 -> A1) (g : A1 -> A2)
  `{!IsGroupHom (abgroup_op A0) (abgroup_op A1) f} `{!IsGroupHom (abgroup_op A1) (abgroup_op A2) g}
  (E : AbSES B A0) (a2 : A2) (e : E)
  : abses_pushout_compose_map f g E (qclass _ (a2, e))
    = abgroup_op (abses_pushout g (abses_pushout f E))
        (abses_inclusion (abses_pushout g (abses_pushout f E)) a2)
        (abses_pushout_inr g (abses_pushout f E) (abses_pushout_inr f E e))
  := idpath.
