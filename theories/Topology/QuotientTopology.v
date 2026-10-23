(** The topology coinduced by a map, and quotient topologies. A map
    [f : X -> Y] from a space carries its topology forward: a subset of
    [Y] is open when its preimage is ([open_coinduced]). This is a
    topology, [f] is continuous into it, and it is the finest such: any
    topology on [Y] for which [f] is continuous has no other opens. A map
    out of [Y] is continuous exactly when its composite with [f] is. On
    Coq-HoTT's set quotient [Quotient R] the coinduced topology of [class_of]
    is the quotient topology; a continuous map constant on related
    points factors through it continuously, and uniquely. A continuous
    surjection sends a preconnected space onto a preconnected one, so
    every quotient of a preconnected space is preconnected.
    Original over Space and Connected; the statement shapes are Mathlib's
    [isOpen_coinduced], [continuous_coinduced_rng],
    [continuous_coinduced_dom] and [coinduced_le_iff_le_induced]
    ([Topology.Order]), [continuous_quot_mk] and [continuous_quot_lift]
    ([Topology.Constructions]), Mathlib commit
    56a005855ea17e0b0958f73ec801ae140b0a1679.
    Contents:
    1. The coinduced topology
    2. Its universal property
    3. Quotient spaces
    4. Preconnected quotients
    Layer: Topology.
    Dependencies: Space, Compact, Connected; Hierarchy Operations,
    Notations, HPropLattice, Subsets; HoTT Basics, Types, Truncations,
    Colimits.Quotient.
    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Truncations.Connectedness
  Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets.
From Quince.Topology Require Import Space Compact Connected.

Local Open Scope hierarchy_scope.

(** * 1. The coinduced topology *)

Definition open_coinduced {X Y : Type} `{Open X} (f : X -> Y) : Open Y
  := fun V => is_open (preimage f V).

Example open_coinduced_at {X Y : Type} `{Open X} (f : X -> Y) (V : Y -> HProp)
  : @is_open Y (open_coinduced f) V = is_open (preimage f V)
  := idpath.

(** Along the identity the coinduced opens are the opens. *)
Example open_coinduced_idmap {X : Type} `{Open X} (V : X -> HProp)
  : @is_open X (open_coinduced idmap) V = is_open V
  := idpath.

Section Coinduced.

  Context {X Y : Type} `{IsTopology X} (f : X -> Y).

  (** Preimages commute with unions, the top and binary meets on the
      nose, so the laws hold without Univalence. *)
  Definition istopology_coinduced : @IsTopology Y (open_coinduced f).
  Proof.
    snapply Build_IsTopology.
    - intro V. exact (@open_hprop X _ _ (preimage f V)).
    - intros I U oU. exact (@open_sup X _ _ I (fun i => preimage f (U i)) oU).
    - exact (@open_top X _ _).
    - intros U V oU oV. exact (@open_meet X _ _ _ _ oU oV).
  Qed.

  Definition coinduced_space : TopologicalSpace
    := Build_TopologicalSpace Y (open_coinduced f) istopology_coinduced.

  Definition continuous_coinduced : @IsContinuous X Y _ (open_coinduced f) f
    := fun V oV => oV.

  (** The finest topology making [f] continuous: every topology on [Y]
      for which [f] is continuous has only coinduced opens. *)
  Definition coinduced_finest (oY : Open Y) (cf : @IsContinuous X Y _ oY f)
    (V : Y -> HProp) (oV : @is_open Y oY V)
    : @is_open Y (open_coinduced f) V
    := cf V oV.

  (** * 2. Its universal property *)

  Definition continuous_from_coinduced {Z : Type} `{Open Z} (g : Y -> Z)
    (cg : IsContinuous (g o f))
    : @IsContinuous Y Z (open_coinduced f) _ g
    := fun W oW => cg W oW.

  Definition continuous_coinduced_compose {Z : Type} `{Open Z} (g : Y -> Z)
    (cg : @IsContinuous Y Z (open_coinduced f) _ g)
    : IsContinuous (g o f)
    := fun W oW => cg W oW.

End Coinduced.

(** * 3. Quotient spaces *)

Section Quotient.

  Context {X : Type} `{IsTopology X} (R : Relation X).

  Definition open_quotient : Open (Quotient R) := open_coinduced (class_of R).

  Definition quotient_space : TopologicalSpace := coinduced_space (class_of R).

  Definition continuous_class_of : @IsContinuous X (Quotient R) _ open_quotient (class_of R)
    := continuous_coinduced (class_of R).

  (** A continuous map constant on related points factors through the
      quotient continuously; the composite with [class_of] is the map
      itself, on the nose. *)
  Definition continuous_quotient_rec {Z : Type} `{Open Z} `{IsHSet Z} (g : X -> Z)
    (r : forall x y, R x y -> g x = g y) (cg : IsContinuous g)
    : @IsContinuous (Quotient R) Z open_quotient _ (Quotient_rec R Z g r)
    := continuous_from_coinduced (class_of R) _ cg.

  Example quotient_rec_class_of {Z : Type} `{IsHSet Z} (g : X -> Z)
    (r : forall x y, R x y -> g x = g y) (x : X)
    : Quotient_rec R Z g r (class_of R x) = g x
    := idpath.

  (** The factorisation is unique. *)
  Lemma quotient_factor_unique `{Funext} {Z : Type} `{IsHSet Z} (g : X -> Z)
    (r : forall x y, R x y -> g x = g y) (h : Quotient R -> Z)
    (p : forall x, h (class_of R x) = g x)
    : h = Quotient_rec R Z g r.
  Proof.
    apply path_forall. srapply Quotient_ind_hprop. exact p.
  Qed.

End Quotient.

(** * 4. Preconnected quotients *)

Section Surjection.

  Context {X Y : Type} `{Open X, Open Y}.

  Theorem preconnected_surjection (f : X -> Y) `{!IsContinuous f} `{!IsSurjection f}
    (c : IsPreconnected (⊤ : X -> HProp))
    : IsPreconnected (⊤ : Y -> HProp).
  Proof.
    intros U V oU oV cov disj y y' _ _ u v.
    pose proof (center (merely (hfiber f y))) as a.
    pose proof (center (merely (hfiber f y'))) as b.
    strip_truncations. destruct a as [x p], b as [x' q].
    exact (c (preimage f U) (preimage f V) (continuous_preimage U oU)
             (continuous_preimage V oV) (fun z _ => cov (f z) tt)
             (fun z _ => disj (f z) tt) x x' tt tt
             (transport U p^ u) (transport V q^ v)).
  Qed.

End Surjection.

Corollary preconnected_quotient {X : Type} `{IsTopology X} (R : Relation X)
  (c : IsPreconnected (⊤ : X -> HProp))
  : @IsPreconnected (Quotient R) (open_quotient R) ⊤.
Proof.
  exact (@preconnected_surjection X (Quotient R) _ (open_quotient R) (class_of R)
           (continuous_class_of R) _ c).
Qed.
