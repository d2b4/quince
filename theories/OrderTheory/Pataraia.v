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
    1. Progressive maps [is_progressive], [progressive_map]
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

(** Accessors for the DCPO of monotone maps. *)
Definition mm_fun `{Funext} {X Y : DCPO} (f : monotone_map_dcpo X Y) : X -> Y := f.1.

Definition mm_monotone `{Funext} {X Y : DCPO} (f : monotone_map_dcpo X Y)
  : is_monotone (mm_fun f) := f.2.

(** * 1. Progressive maps *)

Definition is_progressive `{Funext} {X : DCPO} (f : monotone_map_dcpo X X) : Type :=
  forall x : X, x ⊑ mm_fun f x.

Global Instance ishprop_is_progressive `{Funext} {X : DCPO} (f : monotone_map_dcpo X X)
  : IsHProp (is_progressive f).
Proof.
  unfold is_progressive. exact _.
Qed.

Definition progressive_map `{Funext} (X : DCPO) : Type :=
  { f : monotone_map_dcpo X X & is_progressive f }.

Section Progressive.

  Context `{Funext} {X : DCPO}.

  (** * 2. Examples of progressive maps *)

  Definition id_monotone_map : monotone_map_dcpo X X :=
    ((idmap : X -> X); fun x y p => p).

  Definition id_progressive_map : progressive_map X :=
    (id_monotone_map; fun x => reflexivity x).

  Definition comp_monotone_map (f g : monotone_map_dcpo X X) : monotone_map_dcpo X X :=
    ((fun x => mm_fun g (mm_fun f x)) : X -> X;
     fun x y p => mm_monotone g _ _ (mm_monotone f _ _ p)).

  Definition comp_progressive_map (f g : progressive_map X) : progressive_map X :=
    (comp_monotone_map f.1 g.1; fun x => transitivity (f.2 x) (g.2 (mm_fun f.1 x))).

  Lemma is_progressive_lub (D : directed_set (dcpo_rel (monotone_map_dcpo X X)))
      (HD : forall i, is_progressive (ds_map D i))
    : is_progressive (dcpo_lub D).
  Proof.
    intro x.
    refine (Trunc_rec _ (ds_inhabited D)). intro i.
    exact (transitivity (HD i x) (le_dcpo_lub D i x)).
  Qed.

  Lemma is_directed_progressive_maps
    : is_directed (dcpo_rel (monotone_map_dcpo X X)) (fun f : progressive_map X => f.1).
  Proof.
    split.
    - exact (tr id_progressive_map).
    - intros f g. apply tr. exists (comp_progressive_map f g). split.
      + intro x. exact (g.2 (mm_fun f.1 x)).
      + intro x. exact (mm_monotone g.1 _ _ (f.2 x)).
  Qed.

  (** * 3. The largest progressive map *)

  Definition progressive_maps_directed_set
    : directed_set (dcpo_rel (monotone_map_dcpo X X)) :=
    Build_directed_set _ _ is_directed_progressive_maps.

  Definition largest_progressive_map : progressive_map X :=
    (dcpo_lub progressive_maps_directed_set;
     is_progressive_lub progressive_maps_directed_set (fun f => f.2)).

  Lemma le_largest_progressive_map (f : progressive_map X) (x : X)
    : mm_fun f.1 x ⊑ mm_fun largest_progressive_map.1 x.
  Proof.
    exact (le_dcpo_lub progressive_maps_directed_set f x).
  Qed.

End Progressive.

(** * 4. The DCPO of post-fixpoints *)

Section PostFixpoint.

  Context `{Funext} {X : DCPO} (f : monotone_map_dcpo X X).

  Definition post_fixpoint_pred : hsubtype X := fun x => Build_HProp (x ⊑ mm_fun f x).

  Lemma lub_post_fixpoint (D : directed_set (dcpo_rel X))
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
    ((fun x => (mm_fun f x.1; mm_monotone f _ _ x.2))
       : post_fixpoint_dcpo -> post_fixpoint_dcpo;
     fun x y p => mm_monotone f _ _ p).

  Definition restrict_progressive_map : progressive_map post_fixpoint_dcpo :=
    (restrict_monotone_map; fun x => x.2).

End PostFixpoint.

(** * 5. Pataraia's theorem *)

Section PataraiaTheorem.

  Context `{Funext} {X : PointedDCPO} (f : monotone_map_dcpo X X).

  Definition bot_post_fixpoint : post_fixpoint_dcpo f :=
    ((pdcpo_bottom X; pdcpo_is_bottom X (mm_fun f (pdcpo_bottom X)))
       : carrier (post_fixpoint_pred f)).

  Let m : progressive_map (post_fixpoint_dcpo f) := largest_progressive_map.

  (** Every progressive map fixes the values of the largest one. *)
  Lemma largest_progressive_map_absorb (g : progressive_map (post_fixpoint_dcpo f))
      (x : post_fixpoint_dcpo f)
    : mm_fun g.1 (mm_fun m.1 x) = mm_fun m.1 x.
  Proof.
    apply (dcpo_antisymm (post_fixpoint_dcpo f)).
    - exact (le_largest_progressive_map (comp_progressive_map m g) x).
    - exact (g.2 (mm_fun m.1 x)).
  Qed.

  Definition pataraia_fixpoint : X := (mm_fun m.1 bot_post_fixpoint).1.

  Theorem is_fixpoint_pataraia_fixpoint : mm_fun f pataraia_fixpoint = pataraia_fixpoint.
  Proof.
    exact (ap pr1 (largest_progressive_map_absorb (restrict_progressive_map f)
                     bot_post_fixpoint)).
  Qed.

  (** The theorem in its usual form. *)
  Definition pataraia : { x : X & mm_fun f x = x } :=
    (pataraia_fixpoint; is_fixpoint_pataraia_fixpoint).

End PataraiaTheorem.
