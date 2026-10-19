(** The interior of a subset, and the neighbourhood characterisation of
    opens, under propositional resizing. With Coq-HoTT's [PropResizing]
    as a hypothesis, the subsets [X -> HProp] of a type are each equal in
    members to a subset valued in a lower universe ([lower_subset],
    [lift_subset]), so the opens inside a subset [U] are indexed by a
    type in the universe of [U]'s propositions ([opens_inside]) and
    their union is open. The interior [interior U] holds of the points of
    which [U] is a neighbourhood, resized; under Univalence it is open,
    inside [U], and contains every open inside [U]. Hence a subset that
    is a neighbourhood of each of its points is open, and a map
    continuous at every point is continuous. For a metric topology both
    hold without resizing (Metric [open_of_locally], MetricLimit
    [continuous_of_continuous_at]); here they are recovered as cases of
    the general statements.

    Original over Space and FilterLimit; UniMath Topology.Topology
    ([neighborhood_isOpen], which has the union by resizing built into
    its foundation) and Munkres, Topology, sections 13, 17 and 18, for
    the statements.

    Contents:
    1. Subsets in a lower universe
    2. The interior
    3. Opens are the neighbourhoods of their points
    4. Continuity from continuity at every point
    5. The metric cases

    Layer: Topology.
    Dependencies: Space, Filter, FilterLimit, Metric, MetricLimit; Reals
    Axioms; Hierarchy Operations, Notations, HPropLattice, Subsets; HoTT
    Basics, Types, Truncations, Universes.TruncType, Universes.Smallness.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType Universes.Smallness.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets.
From Quince.Reals Require Import Axioms.
From Quince.Topology Require Import Space Filter FilterLimit Metric MetricLimit.

Local Open Scope hierarchy_scope.

(** * 1. Subsets in a lower universe *)

(** A subset valued in propositions of universe [a], read in a universe
    [b] above it; and, under [PropResizing], a subset resized into a
    universe [w] below its own. The two have the same members. *)

Definition lift_subset@{u a b | a <= b} {X : Type@{u}} (V : X -> HProp@{a})
  : X -> HProp@{b}
  := fun x => Build_HProp (V x).

Definition lower_subset@{u w p | w < p} `{PropResizing} {X : Type@{u}}
  (U : X -> HProp@{p})
  : X -> HProp@{w}
  := fun x => Build_HProp (@smalltype@{w p} (U x) (issmall_hprop@{w p} _ _)).

Example lift_subset_at {X : Type} (V : X -> HProp) (x : X)
  : lift_subset V x = Build_HProp (V x) := idpath.

Example lower_subset_at `{PropResizing} {X : Type} (U : X -> HProp) (x : X)
  : lower_subset U x = Build_HProp (smalltype (U x)) := idpath.

Definition lower_subset_in@{u w p + | w < p +} `{PropResizing} {X : Type@{u}}
  (U : X -> HProp@{p})
  : subset U (lift_subset@{u w p} (lower_subset@{u w p} U))
  := fun x u => (equiv_smalltype _)^-1 u.

Definition lower_subset_out@{u w p + | w < p +} `{PropResizing} {X : Type@{u}}
  (U : X -> HProp@{p})
  : subset (lift_subset@{u w p} (lower_subset@{u w p} U)) U
  := fun x u => equiv_smalltype _ u.

(** * 2. The interior *)

(** The opens inside [U], as lower subsets whose lift is open and
    inside [U], with openness resized: a type in the universe [p] of
    [U]'s propositions, so a family of opens [open_sup] accepts. *)

Definition opens_inside@{u w p v + | w < p, u <= p +} `{PropResizing}
  {X : Type@{u}} `{IsTopology@{u p _ _ v} X} (U : X -> HProp@{p})
  : Type@{p}
  := {V : X -> HProp@{w} &
       (@smalltype@{w v} (is_open (lift_subset@{u w p} V)) (issmall_hprop@{w v} _ _)
        * subset (lift_subset@{u w p} V) U)%type}.

Example opens_inside_at `{PropResizing} {X : Type} `{IsTopology X} (U : X -> HProp)
  : opens_inside U
    = {V : X -> HProp & (smalltype (is_open (lift_subset V)) * subset (lift_subset V) U)%type}
  := idpath.

Definition interior@{u p v n + | u <= p +} `{PropResizing} {X : Type@{u}}
  `{Open@{u p v} X} (U : X -> HProp@{p})
  : X -> HProp@{p}
  := fun x => Build_HProp (@smalltype@{p n} (neighborhood x U) (issmall_hprop@{p n} _ _)).

Example interior_at `{PropResizing} {X : Type} `{Open X} (U : X -> HProp) (x : X)
  : interior U x = Build_HProp (smalltype (neighborhood x U)) := idpath.

Section Interior.

  Context `{PropResizing} {X : Type} `{IsTopology X}.

  Definition interior_neighborhood (U : X -> HProp) (x : X) (i : interior U x)
    : neighborhood x U
    := equiv_smalltype _ i.

  Definition neighborhood_interior (U : X -> HProp) (x : X) (n : neighborhood x U)
    : interior U x
    := (equiv_smalltype _)^-1 n.

  Lemma interior_subset (U : X -> HProp) : subset (interior U) U.
  Proof.
    intros x i. pose proof (interior_neighborhood U x i) as n. clear i.
    strip_truncations. destruct n as [V [[_ v] s]]. exact (s x v).
  Qed.

  Definition interior_greatest (U V : X -> HProp) (oV : is_open V) (s : subset V U)
    : subset V (interior U)
    := fun x v => neighborhood_interior U x (tr (V; (oV, v, s))).

  Context `{Univalence}.

  (** The interior is the union of the opens inside [U]. *)

  Lemma open_interior (U : X -> HProp) : is_open (interior U).
  Proof.
    refine (open_ext (sup (fun i : opens_inside U => lift_subset i.1)) _ _ _
              (open_sup _ _ _)).
    - apply subset_sup_least. intros [V [op s]] y v.
      exact (interior_greatest U _ (equiv_smalltype _ op) s y v).
    - intros y n. pose proof (interior_neighborhood U y n) as m. clear n.
      strip_truncations. destruct m as [W [[oW w] sW]].
      refine (tr ((lower_subset W; ((equiv_smalltype _)^-1 _, _));
                  lower_subset_in W y w)).
      + exact (open_ext W _ (lower_subset_in W) (lower_subset_out W) oW).
      + exact (subset_trans _ _ _ (lower_subset_out W) sW).
    - intros [V [op s]]. exact (equiv_smalltype _ op).
  Qed.

  Definition open_interior_of_open (U : X -> HProp) (oU : is_open U)
    : subset U (interior U)
    := interior_greatest U U oU (subset_refl U).

  (** * 3. Opens are the neighbourhoods of their points *)

  Theorem open_of_neighborhood (U : X -> HProp)
    (h : forall x, U x -> neighborhood x U)
    : is_open U.
  Proof.
    exact (open_ext (interior U) U (interior_subset U)
             (fun x u => neighborhood_interior U x (h x u)) (open_interior U)).
  Qed.

  Definition open_iff_neighborhood (U : X -> HProp)
    : is_open U <-> (forall x, U x -> neighborhood x U)
    := (fun oU => open_neighborhood U oU, open_of_neighborhood U).

End Interior.

(** * 4. Continuity from continuity at every point *)

Section Continuous.

  Context `{PropResizing} `{Univalence} {X Y : Type} `{IsTopology X} `{Open Y}.

  Theorem continuous_of_continuous_everywhere (f : X -> Y)
    (c : forall x, continuous_at f x)
    : IsContinuous f.
  Proof.
    intros V oV. apply open_of_neighborhood. intros x v.
    exact (c x V (locally_open V oV (f x) v)).
  Qed.

  Lemma continuous_iff_continuous_at (f : X -> Y)
    : IsContinuous f <-> (forall x, continuous_at f x).
  Proof.
    split.
    - intros c x. exact (continuous_at_of_continuous f x).
    - exact (continuous_of_continuous_everywhere f).
  Qed.

End Continuous.

(** * 5. The metric cases *)

(** Metric's [open_of_locally] and MetricLimit's
    [continuous_of_continuous_at], which need no resizing, as cases of
    the statements above. *)

Section Metric.

  Context `{PropResizing} `{Univalence} {X : Type} (d : X -> X -> R) `{!IsMetric d}.

  #[local] Instance open_X : Open X := open_metric d.
  #[local] Instance istopology_X : IsTopology X := istopology_metric d.

  Definition metric_open_of_locally (P : X -> HProp) (h : forall x, P x -> locally x P)
    : is_open P
    := open_of_neighborhood P h.

  Definition metric_continuous_of_continuous_at {Y : Type} `{Open Y} (f : X -> Y)
    (c : forall x, continuous_at f x)
    : IsContinuous f
    := continuous_of_continuous_everywhere f c.

End Metric.
