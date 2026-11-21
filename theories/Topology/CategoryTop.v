(** The precategory of topological spaces. Its objects are the record
    [SetSpace] of a topological space whose carrier is a set, its
    morphisms the continuous maps of Topology/ContinuousMap; it is a
    precategory under Funext. Forgetting the topology is a faithful
    functor to the precategory of sets, and the isomorphisms of the
    precategory are exactly the homeomorphisms.

    Translated from UniMath Topology.CategoryTop (Catherine Lelay:
    [top_disp_cat_ob_mor], [top_disp_cat_data], [top_disp_cat_axioms],
    [disp_top]) into the Coq-HoTT foundation. Upstream builds a
    displayed category over [hset_category]; Quince has no displayed
    categories, so the precategory is built directly onto the classes of
    Categories/Category and the forgetful functor is stated on its own.
    That isomorphisms are homeomorphisms is original.

    Contents:
    1. Topological spaces on sets
    2. The precategory [top_precategory]
    3. The forgetful functor to sets
    4. Isomorphisms are homeomorphisms

    Layer: Topology.

    Provenance: UniMath; module UniMath.Topology.CategoryTop
    (`top_disp_cat_data`, `top_disp_cat_axioms`, `disp_top`); commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 40 upstream lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Iso.
From Quince.Topology Require Import Space ContinuousMap.

(** * 1. Topological spaces on sets *)

Record SetSpace := {
  setspace_space :> TopologicalSpace ;
  setspace_ishset :: IsHSet setspace_space }.

Definition discrete_setspace (X : HSet) : SetSpace
  := Build_SetSpace (discrete_space X) (_ : IsHSet X).

Example discrete_setspace_carrier : space_carrier (discrete_setspace (Build_HSet Bool)) = Bool := idpath.

Section Top.

  Context `{Funext}.

  (** * 2. The precategory [top_precategory] *)

  #[local] Instance hom_top : Hom SetSpace := fun X Y => ContinuousMap X Y.
  #[local] Instance catid_top : CatId SetSpace := fun X => cmap_id X.
  #[local] Instance catcomp_top : CatComp SetSpace := fun X Y Z f g => cmap_compose f g.

  #[local] Instance isprecategory_top : IsPreCategory SetSpace.
  Proof.
    snapply Build_IsPreCategory.
    - intros X Y. exact (ishset_continuous_map (X := X) (Y := Y)).
    - intros X Y f. exact (path_continuous_map _ f idpath).
    - intros X Y f. exact (path_continuous_map _ f idpath).
    - intros X Y Z W f g h. exact (path_continuous_map _ _ idpath).
  Qed.

  Definition top_precategory : PreCategory := Build_PreCategory SetSpace _ _ _ _.

  Example top_precategory_comp (X Y Z : SetSpace) (f : ContinuousMap X Y)
    (g : ContinuousMap Y Z) (x : X)
    : cmap (@cat_comp top_precategory _ _ X Y Z f g) x = g (f x) := idpath.

  (** * 3. The forgetful functor to sets *)

  Definition setspace_hset (X : SetSpace) : HSet := Build_HSet X.

  Definition forget_top : Functor top_precategory hset_precategory.
  Proof.
    snapply (Build_Functor top_precategory hset_precategory setspace_hset).
    - intros X Y f. exact (cmap f).
    - intro X. reflexivity.
    - intros X Y Z f g. reflexivity.
  Defined. (* data: its value is computed with *)

  Example forget_top_fmor (X Y : SetSpace) (f : ContinuousMap X Y) (x : X)
    : @fmor _ _ forget_top X Y f x = f x := idpath.

  Lemma forget_top_faithful {X Y : top_precategory} (f g : hom X Y)
    : fmor forget_top f = fmor forget_top g -> f = g.
  Proof. exact (path_continuous_map f g). Qed.

  (** * 4. Isomorphisms are homeomorphisms *)

  Definition homeo_of_iso {X Y : top_precategory} (s : Iso X Y) : Homeomorphism X Y
    := Build_Homeomorphism X Y _ _ (iso_mor s) (iso_inv (iso_is_iso s))
         (ap10 (ap cmap (iso_sect (iso_is_iso s))))
         (ap10 (ap cmap (iso_retr (iso_is_iso s)))).

  Definition iso_of_homeo {X Y : top_precategory} (h : Homeomorphism X Y) : Iso X Y.
  Proof.
    refine (Build_Iso top_precategory X Y (homeo_map h)
              (Build_IsIso top_precategory X Y _ (homeo_inv h) _ _)).
    - exact (path_continuous_map_pointwise (cmap_compose h (homeo_inv h)) (cmap_id X) (homeo_inv_map h)).
    - exact (path_continuous_map_pointwise (cmap_compose (homeo_inv h) h) (cmap_id Y) (homeo_map_inv h)).
  Defined. (* data: its value is computed with *)

  Lemma path_homeomorphism {X Y : top_precategory} (h k : Homeomorphism X Y)
    : homeo_map h = homeo_map k -> h = k.
  Proof.
    destruct h as [f g s r], k as [f' g' s' r']; cbn. intro p. destruct p.
    assert (q : g = g').
    { apply path_continuous_map_pointwise. intro y.
      exact ((ap g (r' y))^ @ s (g' y)). }
    destruct q. apply ap011; apply path_ishprop.
  Qed.

  Theorem equiv_iso_homeo (X Y : top_precategory) : Iso X Y <~> Homeomorphism X Y.
  Proof.
    refine (equiv_adjointify homeo_of_iso iso_of_homeo _ _).
    - intro h. apply path_homeomorphism. reflexivity.
    - intro s. apply path_iso. reflexivity.
  Defined. (* data: an equivalence, which equiv_path_homeo_idpath (TopUnivalent) reduces *)

  Example homeo_of_iso_id (X : top_precategory) (x : X)
    : homeo_of_iso (iso_id X) x = x := idpath.

  Example iso_of_homeo_id (X : top_precategory)
    : iso_mor (iso_of_homeo (homeo_id X)) = cat_id X := idpath.

End Top.
