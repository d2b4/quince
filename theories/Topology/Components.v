(** Connected components. The component of a point [x] holds of [y]
    when some preconnected subset contains both: the union of the
    preconnected subsets through [x]. It quantifies over subsets, so it
    is a subset one universe up; [IsPreconnected] takes a subset of any
    level against opens of the space's own, so no resizing is needed.
    The component of [x] is connected and contains every preconnected
    subset through [x]. Lying in a common component is an equivalence
    relation, so two components are equal or disjoint. A continuous map
    sends the component of [x] into that of its image. A space is
    preconnected exactly when every two points share a component, and
    [R] is one component. A continuous map to a discrete type with
    decidable paths is constant on preconnected subsets, so on
    components, and factors continuously through the quotient space of
    components.
    Original over Space, Connected and QuotientTopology; the statement
    shapes are Mathlib's [connectedComponent], [mem_connectedComponent],
    [isPreconnected_connectedComponent],
    [IsPreconnected.subset_connectedComponent], [connectedComponent_eq],
    [Continuous.image_connectedComponent_subset],
    [preconnectedSpace_iff_connectedComponent]
    ([Topology.Connected.Basic]) and [IsPreconnected.constant]
    ([Topology.Connected.TotallyDisconnected]), Mathlib commit
    56a005855ea17e0b0958f73ec801ae140b0a1679. That components are
    closed needs a closed subset one universe up, so it waits for
    resizing, as Interior does.
    Contents:
    1. The component of a point
    2. Equal or disjoint
    3. Continuous images and preconnected spaces
    4. Maps to discrete types and the space of components
    Layer: Topology.
    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient.
From Quince.Hierarchy Require Import Notations Subsets.
From Quince.Reals Require Import Axioms.
From Quince.Topology Require Import Space Compact Connected IntervalConnected
  QuotientTopology.

Local Open Scope hierarchy_scope.

Section Component.

  (** * 1. The component of a point *)

  Definition connected_component {X : Type} `{H : Open X} (x : X) : X -> HProp
    := fun y => Build_HProp (merely {S : X -> HProp & (IsPreconnected S * S x * S y)%type}).

  Lemma component_center {X : Type} `{H : Open X} (x : X) : connected_component x x.
  Proof. exact (tr (point_subset x; (snd (connected_point x), tr idpath, tr idpath))). Qed.

  (** The largest preconnected subset through [x]. *)
  Definition subset_component
      {X : Type} `{H : Open X} (S : X -> HProp) (c : IsPreconnected S) (x : X) (s : S x)
    : subset S (connected_component x)
    := fun y sy => tr (S; (c, s, sy)).

  Theorem preconnected_component
      {X : Type} `{H : Open X} (x : X) : IsPreconnected (connected_component x).
  Proof.
    intros U V oU oV cov disj a b ca cb u v. strip_truncations.
    destruct ca as [S [[cS sx] sa]], cb as [T [[cT tx] tb]].
    pose (sub := subset_component S cS x sx).
    pose (tub := subset_component T cT x tx).
    assert (ux : U x).
    { exact (preconnected_in S cS U V oU oV (fun z s => cov z (sub z s))
               (fun z s => disj z (sub z s)) a x sa sx u). }
    exact (cT U V oU oV (fun z t => cov z (tub z t)) (fun z t => disj z (tub z t))
             x b tx tb ux v).
  Qed.

  Corollary connected_component_connected {X : Type} `{H : Open X} (x : X)
    : IsConnectedSubset (connected_component x).
  Proof. exact (tr (x; component_center x), preconnected_component x). Qed.

  (** * 2. Equal or disjoint *)

  Lemma component_symm
      {X : Type} `{H : Open X} (x y : X) (c : connected_component x y) : connected_component y x.
  Proof.
    strip_truncations. destruct c as [S [[cS sx] sy]]. exact (tr (S; (cS, sy, sx))).
  Qed.

  Lemma component_trans {X : Type} `{H : Open X} (x y z : X) (cxy : connected_component x y)
    (cyz : connected_component y z)
    : connected_component x z.
  Proof.
    strip_truncations. destruct cxy as [S [[cS sx] sy]], cyz as [T [[cT ty] tz]].
    exact (tr (S ⊔ T; (preconnected_join S T y sy ty cS cT, tr (inl sx), tr (inr tz)))).
  Qed.

  Lemma component_subset {X : Type} `{H : Open X} (x y : X) (c : connected_component x y)
    : subset (connected_component y) (connected_component x).
  Proof. intros z cz. exact (component_trans x y z c cz). Qed.

  Theorem component_eq `{ua : Univalence}
      {X : Type} `{H : Open X} (x y : X) (c : connected_component x y)
    : connected_component x = connected_component y.
  Proof.
    apply path_subset.
    - exact (component_subset y x (component_symm x y c)).
    - exact (component_subset x y c).
  Qed.

  (** Components that meet are equal. *)
  Corollary component_disjoint `{ua : Univalence}
      {X : Type} `{H : Open X} (x y z : X) (cx : connected_component x z)
    (cy : connected_component y z)
    : connected_component x = connected_component y.
  Proof. exact (component_eq x y (component_trans x z y cx (component_symm y z cy))). Qed.

  (** * 3. Continuous images and preconnected spaces *)

  Theorem preconnected_iff_component {X : Type} `{H : Open X}
    : IsPreconnected (⊤ : X -> HProp) <-> forall x y, connected_component x y.
  Proof.
    split.
    - intros c x y. exact (tr (⊤; (c, tt, tt))).
    - intros h U V oU oV cov disj a b _ _ u v.
      exact (preconnected_component a U V oU oV (fun z _ => cov z tt)
               (fun z _ => disj z tt) a b (component_center a) (h a b) u v).
  Qed.

End Component.

Theorem component_image {X Y : Type} `{Open X, Open Y} (f : X -> Y) `{!IsContinuous f}
  (x y : X) (c : connected_component x y)
  : connected_component (f x) (f y).
Proof.
  strip_truncations. destruct c as [S [[cS sx] sy]].
  exact (tr (subset_image f S; (preconnected_image f S cS, tr (x; (sx, idpath)),
                                 tr (y; (sy, idpath))))).
Qed.

Example real_component `{lem : ExcludedMiddle} `{ua : Univalence}
    (x y : R) : connected_component x y
  := fst preconnected_iff_component (snd real_line_connected) x y.

(** * 4. Maps to discrete types and the space of components *)

Section Discrete.

  (** The same for a discrete type with decidable paths, through the
      indicator of a value. *)
  Theorem preconnected_discrete_const {X : Type} `{H : Open X} {D : Type} `{DecidablePaths D}
    (S : X -> HProp) (c : IsPreconnected S) (f : X -> D)
    (cf : @IsContinuous X D _ (open_discrete D) f) (x y : X) (sx : S x) (sy : S y)
    : f x = f y.
  Proof.
    pose (g := fun z => if dec_paths (f z) (f x) then true else false).
    assert (cg : @IsContinuous X Bool _ (open_discrete Bool) g).
    { intros W _. exact (cf (preimage (fun d => if dec_paths d (f x) then true else false) W) tt). }
    pose proof (preconnected_bool_const_on S c g cg x y sx sy) as e.
    unfold g in e. destruct (dec_paths (f x) (f x)) as [_ | n]; [| elim (n idpath)].
    destruct (dec_paths (f y) (f x)) as [p | _]; [exact p^ | elim (true_ne_false e)].
  Qed.

  Corollary component_discrete_const
      {X : Type} `{H : Open X} {D : Type} `{DecidablePaths D} (f : X -> D)
    (cf : @IsContinuous X D _ (open_discrete D) f) (x y : X) (c : connected_component x y)
    : f x = f y.
  Proof.
    exact (preconnected_discrete_const _ (preconnected_component x) f cf x y
             (component_center x) c).
  Qed.

  (** The space of components: the quotient by lying in a common
      component, with the quotient topology. *)
  Definition component_relation
      {X : Type} `{H : Open X} : Relation X := fun x y => connected_component x y.

  Definition components_space {X : Type} `{H : Open X} `{!IsTopology X} : TopologicalSpace
    := quotient_space component_relation.

  Definition components_lift {X : Type} `{H : Open X} {D : Type} `{DecidablePaths D} (f : X -> D)
    (cf : @IsContinuous X D _ (open_discrete D) f)
    : Quotient component_relation -> D
    := Quotient_rec component_relation D f (component_discrete_const f cf).

  Definition continuous_components_lift
      {X : Type} `{H : Open X} `{!IsTopology X} {D : Type} `{DecidablePaths D}
    (f : X -> D) (cf : @IsContinuous X D _ (open_discrete D) f)
    : @IsContinuous _ D (open_quotient component_relation) (open_discrete D)
        (components_lift f cf)
    := continuous_quotient_rec component_relation f _ cf.

End Discrete.

Example components_lift_class {X : Type} `{Open X} {D : Type} `{DecidablePaths D}
  (f : X -> D) (cf : @IsContinuous X D _ (open_discrete D) f) (x : X)
  : components_lift f cf (class_of _ x) = f x
  := idpath.
