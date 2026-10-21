(** The discrete and indiscrete functors and their adjunctions. Giving a
    set the discrete topology is a functor from sets to the precategory
    of topological spaces, and so is giving it the indiscrete topology;
    the discrete functor is left adjoint to the forgetful functor, and
    under Univalence the indiscrete functor is right adjoint to it. In
    both adjunctions the unit and the counit are identity functions.

    Original; Munkres, *Topology*, section 13 (the discrete and
    indiscrete topologies), with the adjunctions as in Mac Lane,
    *Categories for the Working Mathematician*, section IV.1, over
    Categories/Adjunction.

    Contents:
    1. The discrete functor, left adjoint to the forgetful functor
    2. The indiscrete functor, right adjoint to the forgetful functor

    Layer: Topology.
    Dependencies: Space, ContinuousMap, CategoryTop; Categories
    Category, Functor, NaturalTransformation, Adjunction; HoTT Basics,
    Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Adjunction.
From Quince.Topology Require Import Space ContinuousMap CategoryTop.

Section Discrete.

  Context `{Funext}.

  (** * 1. The discrete functor, left adjoint to the forgetful functor *)

  Definition discrete_functor : Functor hset_precategory top_precategory.
  Proof.
    snapply (Build_Functor hset_precategory top_precategory discrete_setspace).
    - intros X Y f. exact (cmap_from_discrete X (f : X -> Y)).
    - intro X. apply path_continuous_map; reflexivity.
    - intros X Y Z f g. apply path_continuous_map; reflexivity.
  Defined. (* data: its value is computed with *)

  Example discrete_functor_fmor (X Y : HSet) (f : X -> Y) (x : X)
    : cmap (@fmor _ _ discrete_functor X Y f) x = f x := idpath.

  Definition discrete_unit
    : NatTrans (functor_identity hset_precategory) (functor_compose discrete_functor forget_top).
  Proof.
    snapply Build_NatTrans.
    - intro X. exact (idmap : X -> X).
    - intros X Y f. reflexivity.
  Defined. (* data: its value is computed with *)

  Definition discrete_counit
    : NatTrans (functor_compose forget_top discrete_functor) (functor_identity top_precategory).
  Proof.
    snapply Build_NatTrans.
    - intro Y. exact (cmap_from_discrete Y (idmap : Y -> Y)).
    - intros X Y f. apply path_continuous_map; reflexivity.
  Defined. (* data: its value is computed with *)

  Theorem discrete_forget_adjunction : Adjunction discrete_functor forget_top.
  Proof.
    snapply (Build_Adjunction _ _ _ _ discrete_unit discrete_counit).
    - intro X. apply path_continuous_map; reflexivity.
    - intro Y. reflexivity.
  Defined. (* data: the adjunction, whose components the examples reduce *)

  Example discrete_adj_right (X : HSet) (Y : SetSpace)
    (f : ContinuousMap (discrete_setspace X) Y) (x : X)
    : adj_right discrete_forget_adjunction (c := X) (d := Y) f x = f x := idpath.

  (** * 2. The indiscrete functor, right adjoint to the forgetful functor *)

  Definition indiscrete_setspace (X : HSet) : SetSpace
    := Build_SetSpace
         (Build_TopologicalSpace X (open_indiscrete X) (istopology_indiscrete X)) (_ : IsHSet X).

  Example indiscrete_setspace_carrier
    : space_carrier (indiscrete_setspace (Build_HSet Bool)) = Bool := idpath.

  Definition cmap_indiscrete {X Y : HSet} (f : X -> Y)
    : ContinuousMap (indiscrete_setspace X) (indiscrete_setspace Y)
    := Build_ContinuousMap (indiscrete_setspace X) (indiscrete_setspace Y) _ _ f
         (fun V oV x x' => oV (f x) (f x')).

  Definition indiscrete_functor : Functor hset_precategory top_precategory.
  Proof.
    snapply (Build_Functor hset_precategory top_precategory indiscrete_setspace).
    - intros X Y f. exact (cmap_indiscrete (f : X -> Y)).
    - intro X. apply path_continuous_map; reflexivity.
    - intros X Y Z f g. apply path_continuous_map; reflexivity.
  Defined. (* data: its value is computed with *)

  Example indiscrete_functor_fmor (X Y : HSet) (f : X -> Y) (x : X)
    : cmap (@fmor _ _ indiscrete_functor X Y f) x = f x := idpath.

  Context `{Univalence}.

  Definition cmap_to_indiscrete (X : SetSpace) : ContinuousMap X (indiscrete_setspace (setspace_hset X))
    := Build_ContinuousMap X (indiscrete_setspace (setspace_hset X)) _ _ idmap
         (continuous_to_indiscrete X idmap).

  Definition indiscrete_unit
    : NatTrans (functor_identity top_precategory) (functor_compose forget_top indiscrete_functor).
  Proof.
    snapply Build_NatTrans.
    - exact cmap_to_indiscrete.
    - intros X Y f. apply path_continuous_map; reflexivity.
  Defined. (* data: its value is computed with *)

  Definition indiscrete_counit
    : NatTrans (functor_compose indiscrete_functor forget_top) (functor_identity hset_precategory).
  Proof.
    snapply Build_NatTrans.
    - intro Y. exact (idmap : Y -> Y).
    - intros X Y f. reflexivity.
  Defined. (* data: its value is computed with *)

  Theorem forget_indiscrete_adjunction : Adjunction forget_top indiscrete_functor.
  Proof.
    snapply (Build_Adjunction _ _ _ _ indiscrete_unit indiscrete_counit).
    - intro X. reflexivity.
    - intro Y. apply path_continuous_map; reflexivity.
  Defined. (* data: the adjunction, whose components the examples reduce *)

  Example indiscrete_adj_left (X : SetSpace) (Y : HSet)
    (g : ContinuousMap X (indiscrete_setspace Y)) (x : X)
    : adj_left forget_indiscrete_adjunction (c := X) (d := Y) g x = g x := idpath.

End Discrete.
