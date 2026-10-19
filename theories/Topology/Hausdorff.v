(** Hausdorff spaces under propositional resizing. With Coq-HoTT's
    [PropResizing] as a hypothesis, the opens with a property [P] are
    indexed by subsets resized into a lower universe ([opens_with]), a
    type in the universe of the propositions of the topology, and every
    subset covered by opens with [P] is covered by that family. In a
    Hausdorff space (FilterLimit's [IsHausdorff]) the points of a
    compact subset [K] are separated from a point outside it by opens
    ([separated]); finitely many of them cover [K], and the meet of the
    opens on the other side is a neighbourhood of the point missing [K].
    So, under Univalence, compact subsets of a Hausdorff space are
    closed (Interior's [open_of_neighborhood]), points in particular,
    and MetricCompact's [compact_closed] is a case. Under
    [ExcludedMiddle] as well, a continuous map from a compact space into
    a Hausdorff space sends closed subsets to closed subsets, so a
    continuous bijection from a compact space onto a Hausdorff space has
    a continuous inverse and is a homeomorphism.

    Original over Interior, Compact and ContinuousMap; Munkres,
    Topology, sections 17 and 26 (theorems 26.3 and 26.6), for the
    statements.

    Contents:
    1. Families of opens with a property
    2. Compact subsets of Hausdorff spaces are closed
    3. Continuous bijections onto Hausdorff spaces
    4. The metric case

    Layer: Topology.
    Dependencies: Space, FilterLimit, Compact, ContinuousMap, Interior,
    Metric, MetricCompact; Reals Axioms; Hierarchy Operations,
    Notations, HPropLattice, Subsets; HoTT Basics, Types, Truncations,
    Universes.TruncType, Universes.Smallness, ExcludedMiddle,
    Spaces.List.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType Universes.Smallness
  ExcludedMiddle Spaces.List.Core.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets.
From Quince.Reals Require Import Axioms.
From Quince.Topology Require Import Space FilterLimit Compact ContinuousMap Interior Metric
  MetricCompact.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Families of opens with a property *)

Definition opens_with@{u w p v q + | w < p, u <= p +} `{PropResizing}
  {X : Type@{u}} `{IsTopology@{u p _ _ v} X} (P : (X -> HProp@{p}) -> HProp@{q})
  : Type@{p}
  := {V : X -> HProp@{w} &
       @smalltype@{w _} (is_open (lift_subset@{u w p} V) * P (lift_subset@{u w p} V))
         (issmall_hprop _ _)}.

Example opens_with_at `{PropResizing} {X : Type} `{IsTopology X}
  (P : (X -> HProp) -> HProp)
  : opens_with P
    = {V : X -> HProp & smalltype (is_open (lift_subset V) * P (lift_subset V))}
  := idpath.

Section OpensWith.

  Context `{PropResizing} `{Univalence} {X : Type} `{IsTopology X}
    (P : (X -> HProp) -> HProp).

  Definition opens_with_open (i : opens_with P) : is_open (lift_subset i.1)
    := fst (equiv_smalltype _ i.2).

  Definition opens_with_prop (i : opens_with P) : P (lift_subset i.1)
    := snd (equiv_smalltype _ i.2).

  Lemma opens_with_cover (K : X -> HProp)
    (c : forall y, K y -> merely {V : X -> HProp & (is_open V * P V * V y)%type})
    : covers (fun i : opens_with P => lift_subset i.1) K.
  Proof.
    intros y k. pose proof (c y k) as e. strip_truncations. destruct e as [V [[oV pV] v]].
    pose (q := path_subset _ _ (lower_subset_out V) (lower_subset_in V)).
    refine (tr ((lower_subset V; (equiv_smalltype _)^-1 (_, _)); lower_subset_in V y v)).
    - exact (transport is_open q^ oV).
    - exact (transport P q^ pV).
  Qed.

End OpensWith.

(** * 2. Compact subsets of Hausdorff spaces are closed *)

Section Closed.

  Context {X : Type} `{IsTopology X}.

  Definition separated (x : X) (V : X -> HProp) : HProp
    := Build_HProp (merely {U : X -> HProp &
         (is_open U * U x * forall z, U z -> V z -> Empty)%type}).

  Example separated_at (x : X) (V : X -> HProp)
    : separated x V = Build_HProp (merely {U : X -> HProp &
        (is_open U * U x * forall z, U z -> V z -> Empty)%type})
    := idpath.

  Lemma separated_list {I : Type} (V : I -> X -> HProp) (x : X)
    (h : forall i, separated x (V i)) (l : list I)
    : merely {U : X -> HProp &
        (is_open U * U x * forall i, InList i l -> forall z, U z -> V i z -> Empty)%type}.
  Proof.
    induction l as [| a l IH].
    - exact (tr (⊤; (open_top, tt, fun i e => match (e : Empty) with end))).
    - pose proof (h a) as e. strip_truncations. destruct e as [U [[oU u] dU]].
      destruct IH as [W [[oW w] dW]].
      refine (tr (U ⊓ W; (open_meet U W oU oW, (u, w), _))).
      intros i [p | m] z [uz wz].
      + destruct p. exact (dU z uz).
      + exact (dW i m z wz).
  Qed.

  Context `{PropResizing} `{Univalence} `{!IsHausdorff X}.

  Theorem compact_closed_hausdorff (K : X -> HProp) (cK : IsCompact K) : closed K.
  Proof.
    apply open_of_neighborhood. intros x nk.
    assert (c : forall y, K y
                  -> merely {V : X -> HProp & (is_open V * separated x V * V y)%type}).
    { intros y k.
      assert (ne : x <> y) by (intro p; exact (nk (transport K p^ k))).
      pose proof (hausdorff x y ne) as e. strip_truncations.
      destruct e as [U [V [[[[oU oV] u] v] d]]].
      exact (tr (V; (oV, tr (U; (oU, u, d)), v))). }
    pose proof (cK (opens_with (separated x)) (fun i => lift_subset i.1)
                  (opens_with_open _) (opens_with_cover _ K c)) as a.
    strip_truncations. destruct a as [l a].
    pose proof (separated_list _ x (opens_with_prop _) l) as e.
    strip_truncations. destruct e as [U [[oU u] dU]].
    refine (tr (U; (oU, u, _))). intros z uz kz.
    pose proof (a z kz) as e. strip_truncations. destruct e as [i [m v]].
    exact (dU i m z uz v).
  Qed.

  Definition closed_point_hausdorff (x : X)
    : closed (fun y => Build_HProp (merely (y = x)))
    := compact_closed_hausdorff _ (compact_point x).

End Closed.

(** * 3. Continuous bijections onto Hausdorff spaces *)

Section Homeomorphism.

  Context `{ExcludedMiddle} `{PropResizing} `{Univalence} {X Y : Type}
    `{IsTopology X} `{IsTopology Y} `{!IsHausdorff Y}.

  Lemma closed_image_compact (f : X -> Y) `{!IsContinuous f}
    (cX : IsCompact (⊤ : X -> HProp)) (C : X -> HProp) (oC : closed C)
    : closed (subset_image f C).
  Proof.
    apply compact_closed_hausdorff.
    refine (transport (fun K => IsCompact (subset_image f K))
              (path_subset (⊤ ⊓ C) C (subset_meet_r _ _) (fun x c => (tt, c))) _).
    exact (compact_image f _ (compact_meet_closed ⊤ C cX oC)).
  Qed.

  Theorem continuous_inverse_compact (f : X -> Y) `{!IsContinuous f} `{!IsEquiv f}
    (cX : IsCompact (⊤ : X -> HProp))
    : IsContinuous f^-1.
  Proof.
    intros V oV.
    assert (cl : closed (complement V)).
    { refine (open_ext V _ _ _ oV).
      - intros x v n. exact (n v).
      - intros x n. destruct (LEM (V x) _) as [v | nv].
        + exact v.
        + destruct (n nv). }
    refine (open_ext (complement (subset_image f (complement V))) _ _ _
              (closed_image_compact f cX _ cl)).
    - intros y n. unfold preimage. destruct (LEM (V (f^-1 y)) _) as [v | nv].
      + exact v.
      + destruct (n (tr (f^-1 y; (nv, eisretr f y)))).
    - intros y v m. strip_truncations. destruct m as [x [nv p]]. apply nv.
      exact (transport V ((ap f^-1 p)^ @ eissect f x) v).
  Qed.

  Definition homeomorphism_compact (f : X -> Y) `{!IsContinuous f} `{!IsEquiv f}
    (cX : IsCompact (⊤ : X -> HProp))
    : Homeomorphism X Y
    := Build_Homeomorphism X Y _ _ (Build_ContinuousMap X Y _ _ f _)
         (Build_ContinuousMap Y X _ _ f^-1 (continuous_inverse_compact f cX))
         (eissect f) (eisretr f).

End Homeomorphism.

(** * 4. The metric case

    MetricCompact's [compact_closed], which needs no resizing, as a case
    of [compact_closed_hausdorff]. *)

Section Metric.

  Context `{PropResizing} `{Univalence} {X : Type} (d : X -> X -> R) `{!IsMetric d}.

  #[local] Instance open_X : Open X := open_metric d.
  #[local] Instance istopology_X : IsTopology X := istopology_metric d.

  Definition metric_compact_closed (K : X -> HProp) (cK : IsCompact K) : closed K
    := compact_closed_hausdorff K cK.

End Metric.
