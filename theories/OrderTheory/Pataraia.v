(** Pataraia's fixpoint theorem: every monotone map on a pointed DCPO
    has a fixpoint.  The progressive maps (those with [x ⊑ f x]) on a
    DCPO form a directed set of monotone maps, so there is a largest
    one; applied to the bottom of the DCPO of post-fixpoints of [f], it
    yields a fixpoint.

    Translated from UniMath.OrderTheory.DCPOs.FixpointTheorems.Pataraia
    (Niels van der Weide) into the Coq-HoTT foundation.  Monotone maps
    are elements of the DCPO [monotone_map_dcpo] of DepProductDCPO.v,
    accessed through [mm_fun] and [mm_monotone].

    Contents:
    1. Progressive maps [is_progressive], [ProgressiveMap]
    2. Examples: identity, composition, suprema of progressive maps
    3. The largest progressive map [largest_progressive_map]
    4. The DCPO of post-fixpoints [post_fixpoint_dcpo]
    5. Pataraia's theorem [is_fixpoint_pataraia_fixpoint]

    Layer: OrderTheory.
    Dependencies: Preorders, DirectedSets, DCPOs, ScottContinuous,
    SubDCPO, DepProductDCPO, HoTT Basics, Types, Truncations.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.OrderTheory Require Import
  Preorders DirectedSets DCPOs ScottContinuous SubDCPO DepProductDCPO.

Local Open Scope dcpo_scope.

(** * 1. Progressive maps *)

Definition is_progressive `{Funext} {X : DCPO} (f : monotone_map_dcpo X X) : Type :=
  forall x : X, x ⊑ mm_fun f x.

Global Instance ishprop_is_progressive `{Funext} {X : DCPO} (f : monotone_map_dcpo X X)
  : IsHProp (is_progressive f).
Proof.
  unfold is_progressive. exact _.
Qed.

(** A progressive map as a record with named projections (standards:
    hierarchy.md, "Sigma types are not packaging"). *)
Record ProgressiveMap `{Funext} (X : DCPO) := {
  pm_map : monotone_map_dcpo X X ;
  pm_progressive : is_progressive pm_map
}.

Arguments Build_ProgressiveMap {_ X} _ _.
Arguments pm_map {_ X} _.
Arguments pm_progressive {_ X} _.

Section Progressive.

  Context `{Funext} {X : DCPO}.

  (** * 2. Examples of progressive maps *)

  Definition id_monotone_map : monotone_map_dcpo X X :=
    Build_MonotoneMapDCPO idmap (fun x y p => p).

  Definition id_progressive_map : ProgressiveMap X :=
    Build_ProgressiveMap id_monotone_map (fun x => reflexivity x).

  Example id_progressive_map_fun (x : X) : mm_fun (pm_map id_progressive_map) x = x
    := idpath.

  Definition comp_monotone_map (f g : monotone_map_dcpo X X) : monotone_map_dcpo X X :=
    Build_MonotoneMapDCPO (fun x => mm_fun g (mm_fun f x))
      (fun x y p => mm_monotone g _ _ (mm_monotone f _ _ p)).

  Definition comp_progressive_map (f g : ProgressiveMap X) : ProgressiveMap X :=
    Build_ProgressiveMap (comp_monotone_map (pm_map f) (pm_map g))
      (fun x => transitivity (pm_progressive f x)
                  (pm_progressive g (mm_fun (pm_map f) x))).

  Lemma is_progressive_lub (D : DirectedSet (dcpo_rel (monotone_map_dcpo X X)))
      (HD : forall i, is_progressive (ds_map D i))
    : is_progressive (dcpo_lub D).
  Proof.
    intro x.
    refine (Trunc_rec _ (ds_inhabited D)). intro i.
    exact (transitivity (HD i x) (le_dcpo_lub D i x)).
  Qed.

  Lemma is_directed_progressive_maps
    : is_directed (dcpo_rel (monotone_map_dcpo X X)) (fun f : ProgressiveMap X => pm_map f).
  Proof.
    split.
    - exact (tr id_progressive_map).
    - intros f g. apply tr. exists (comp_progressive_map f g). split.
      + intro x. exact (pm_progressive g (mm_fun (pm_map f) x)).
      + intro x. exact (mm_monotone (pm_map g) _ _ (pm_progressive f x)).
  Qed.

  (** * 3. The largest progressive map *)

  Definition progressive_maps_directed_set
    : DirectedSet (dcpo_rel (monotone_map_dcpo X X)) :=
    Build_DirectedSet _ _ is_directed_progressive_maps.

  Definition largest_progressive_map : ProgressiveMap X :=
    Build_ProgressiveMap (dcpo_lub progressive_maps_directed_set)
      (is_progressive_lub progressive_maps_directed_set (fun f => pm_progressive f)).

  Lemma le_largest_progressive_map (f : ProgressiveMap X) (x : X)
    : mm_fun (pm_map f) x ⊑ mm_fun (pm_map largest_progressive_map) x.
  Proof.
    exact (le_dcpo_lub progressive_maps_directed_set f x).
  Qed.

End Progressive.

(** * 4. The DCPO of post-fixpoints *)

Section PostFixpoint.

  Context `{Funext} {X : DCPO} (f : monotone_map_dcpo X X).

  Definition post_fixpoint_pred : hsubtype X := fun x => Build_HProp (x ⊑ mm_fun f x).

  Lemma lub_post_fixpoint (D : DirectedSet (dcpo_rel X))
      (HD : forall i, post_fixpoint_pred (ds_map D i))
    : post_fixpoint_pred (dcpo_lub D).
  Proof.
    apply dcpo_lub_le. intro i.
    exact (transitivity (HD i) (mm_monotone f _ _ (le_dcpo_lub D i))).
  Qed.

  Definition post_fixpoint_dcpo : DCPO := sub_dcpo X post_fixpoint_pred lub_post_fixpoint.

  (** [f] restricts to a progressive map on its post-fixpoints. *)
  Definition restrict_monotone_map
    : monotone_map_dcpo post_fixpoint_dcpo post_fixpoint_dcpo :=
    Build_MonotoneMapDCPO
      ((fun x => (mm_fun f x.1; mm_monotone f _ _ x.2))
         : post_fixpoint_dcpo -> post_fixpoint_dcpo)
      (fun x y p => mm_monotone f _ _ p).

  Definition restrict_progressive_map : ProgressiveMap post_fixpoint_dcpo :=
    Build_ProgressiveMap restrict_monotone_map (fun x => x.2).

End PostFixpoint.

(** * 5. Pataraia's theorem *)

Section PataraiaTheorem.

  Context `{Funext} {X : PointedDCPO} (f : monotone_map_dcpo X X).

  Definition bot_post_fixpoint : post_fixpoint_dcpo f :=
    ((pdcpo_bottom X; pdcpo_is_bottom X (mm_fun f (pdcpo_bottom X)))
       : carrier (post_fixpoint_pred f)).

  Let m : ProgressiveMap (post_fixpoint_dcpo f) := largest_progressive_map.

  (** Every progressive map fixes the values of the largest one. *)
  Lemma largest_progressive_map_absorb (g : ProgressiveMap (post_fixpoint_dcpo f))
      (x : post_fixpoint_dcpo f)
    : mm_fun (pm_map g) (mm_fun (pm_map m) x) = mm_fun (pm_map m) x.
  Proof.
    apply (dcpo_antisymm (post_fixpoint_dcpo f)).
    - exact (le_largest_progressive_map (comp_progressive_map m g) x).
    - exact (pm_progressive g (mm_fun (pm_map m) x)).
  Qed.

  Definition pataraia_fixpoint : X := (mm_fun (pm_map m) bot_post_fixpoint).1.

  Theorem is_fixpoint_pataraia_fixpoint : mm_fun f pataraia_fixpoint = pataraia_fixpoint.
  Proof.
    exact (ap pr1 (largest_progressive_map_absorb (restrict_progressive_map f)
                     bot_post_fixpoint)).
  Qed.

  (** The theorem in its usual form. *)
  Definition pataraia : { x : X & mm_fun f x = x } :=
    (pataraia_fixpoint; is_fixpoint_pataraia_fixpoint).

End PataraiaTheorem.
