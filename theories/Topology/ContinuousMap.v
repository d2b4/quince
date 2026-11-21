(** Continuous maps and homeomorphisms. A continuous map is the record
    [ContinuousMap X Y] of a function and its [IsContinuous] proof;
    identities and composites are continuous maps, and under Funext two
    continuous maps into a topology are equal when their functions are,
    so continuous maps into a set form a set. A homeomorphism is the
    record [Homeomorphism X Y] of continuous maps both ways that are
    inverse to each other; it has an underlying equivalence, and
    homeomorphisms have identities, inverses and composites. A
    homeomorphism carries opens to opens both ways.

    Translated from UniMath (commit 5ed6c6b7) Topology.CategoryTop
    (Catherine Lelay: the morphisms of [top_disp_cat_ob_mor]) and
    Topology.Topology ([continuous_funcomp], [isaprop_continuous]) into
    the Coq-HoTT foundation; a record with named projections in place
    of the displayed category's sigma types, and continuity by
    preimages (Space), where upstream's [continuous] is continuity at
    every point along the neighbourhood filters.
    Homeomorphisms original, Munkres, *Topology*, section 18.

    Contents:
    1. Continuous maps
    2. Paths between continuous maps
    3. Homeomorphisms

    Layer: Topology.

    Provenance: UniMath; module UniMath.Topology.CategoryTop (the morphisms of
    `top_disp_cat_ob_mor`) and UniMath.Topology.Topology
    (`continuous_funcomp`, `isaprop_continuous`); commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 40 upstream lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Subsets.
From Quince.Topology Require Import Space.

(** * 1. Continuous maps *)

Record ContinuousMap (X Y : Type) `{Open X, Open Y} := {
  cmap :> X -> Y ;
  cmap_continuous :: IsContinuous cmap }.

Arguments cmap {X Y _ _} _ _.
Arguments cmap_continuous {X Y _ _} _ _ _.

Definition cmap_id (X : Type) `{Open X} : ContinuousMap X X
  := Build_ContinuousMap X X _ _ idmap _.

Definition cmap_compose {X Y Z : Type} `{Open X, Open Y, Open Z}
  (f : ContinuousMap X Y) (g : ContinuousMap Y Z) : ContinuousMap X Z
  := Build_ContinuousMap X Z _ _ (g o f) _.

Example cmap_id_apply (X : Type) `{Open X} (x : X) : cmap_id X x = x := idpath.

Example cmap_compose_apply {X Y Z : Type} `{Open X, Open Y, Open Z}
  (f : ContinuousMap X Y) (g : ContinuousMap Y Z) (x : X)
  : cmap_compose f g x = g (f x) := idpath.

(** Every map out of a discrete space is a continuous map. *)
Definition cmap_from_discrete (X : Type) {Y : Type} `{Open Y} (f : X -> Y)
  : @ContinuousMap X Y (open_discrete X) _
  := @Build_ContinuousMap X Y (open_discrete X) _ f (continuous_from_discrete X f).

Example cmap_from_discrete_apply {Y : Type} `{Open Y} (y : Y) (b : Bool)
  : cmap_from_discrete Bool (fun _ => y) b = y := idpath.

(** * 2. Paths between continuous maps *)

Section Paths.

  Context `{Funext} {X Y : Type} `{IsTopology X, IsTopology Y}.

  Global Instance ishprop_iscontinuous (f : X -> Y) : IsHProp (IsContinuous f).
  Proof. unfold IsContinuous. exact _. Qed.

  Definition issig_continuous_map
    : {f : X -> Y & IsContinuous f} <~> ContinuousMap X Y := ltac:(issig).

  Lemma path_continuous_map (f g : ContinuousMap X Y) : cmap f = cmap g -> f = g.
  Proof.
    destruct f as [f cf], g as [g cg]; cbn. intro p. destruct p.
    apply ap. apply path_ishprop.
  Qed.

  Lemma path_continuous_map_pointwise (f g : ContinuousMap X Y)
    : (forall x, f x = g x) -> f = g.
  Proof. intro h. exact (path_continuous_map f g (path_forall _ _ h)). Qed.

  Global Instance ishset_continuous_map `{!IsHSet Y} : IsHSet (ContinuousMap X Y).
  Proof. exact (istrunc_equiv_istrunc _ issig_continuous_map). Qed.

End Paths.

(** * 3. Homeomorphisms *)

Record Homeomorphism (X Y : Type) `{Open X, Open Y} := {
  homeo_map :> ContinuousMap X Y ;
  homeo_inv : ContinuousMap Y X ;
  homeo_inv_map : forall x, homeo_inv (homeo_map x) = x ;
  homeo_map_inv : forall y, homeo_map (homeo_inv y) = y }.

Arguments homeo_map {X Y _ _} _.
Arguments homeo_inv {X Y _ _} _.
Arguments homeo_inv_map {X Y _ _} _ _.
Arguments homeo_map_inv {X Y _ _} _ _.

Section Homeomorphisms.

  Context {X Y Z : Type} `{Open X, Open Y, Open Z}.

  Definition homeo_equiv (h : Homeomorphism X Y) : X <~> Y
    := equiv_adjointify h (homeo_inv h) (homeo_map_inv h) (homeo_inv_map h).

  Definition homeo_inverse (h : Homeomorphism X Y) : Homeomorphism Y X
    := Build_Homeomorphism Y X _ _ (homeo_inv h) h (homeo_map_inv h) (homeo_inv_map h).

  Definition homeo_compose (h : Homeomorphism X Y) (k : Homeomorphism Y Z)
    : Homeomorphism X Z.
  Proof.
    snapply (Build_Homeomorphism X Z _ _ (cmap_compose h k) (cmap_compose (homeo_inv k) (homeo_inv h))).
    - intro x. cbn. exact (ap (homeo_inv h) (homeo_inv_map k (h x)) @ homeo_inv_map h x).
    - intro z. cbn. exact (ap k (homeo_map_inv h (homeo_inv k z)) @ homeo_map_inv k z).
  Defined. (* data: its value is computed with *)

  (** A subset of [Y] whose preimage under [h] is open is open: it is
      the preimage of that preimage under the inverse. *)
  Lemma homeo_open_preimage `{Univalence} (h : Homeomorphism X Y)
    (V : Y -> HProp) (oV : is_open (preimage h V))
    : is_open V.
  Proof.
    pose proof (cmap_continuous (homeo_inv h) _ oV) as w.
    refine (transport is_open (path_subset _ V _ _) w); intros y v; unfold preimage in *.
    - exact (transport V (homeo_map_inv h y) v).
    - exact (transport V (homeo_map_inv h y)^ v).
  Qed.

End Homeomorphisms.

Definition homeo_id (X : Type) `{Open X} : Homeomorphism X X
  := Build_Homeomorphism X X _ _ (cmap_id X) (cmap_id X) (fun _ => idpath) (fun _ => idpath).

Example homeo_id_inv (X : Type) `{Open X} (x : X) : homeo_inv (homeo_id X) x = x := idpath.

Example homeo_inverse_apply {X Y : Type} `{Open X, Open Y} (h : Homeomorphism X Y) (y : Y)
  : homeo_inverse h y = homeo_inv h y := idpath.

Example homeo_compose_apply {X Y Z : Type} `{Open X, Open Y, Open Z}
  (h : Homeomorphism X Y) (k : Homeomorphism Y Z) (x : X)
  : homeo_compose h k x = k (h x) := idpath.

Example homeo_equiv_apply {X Y : Type} `{Open X, Open Y} (h : Homeomorphism X Y) (x : X)
  : homeo_equiv h x = h x := idpath.
