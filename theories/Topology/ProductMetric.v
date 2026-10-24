(** The max metric and the product topology. On the product [X * Y]
    of two metric spaces, the opens of CompactProduct's max metric
    [max_dist] are the opens of ProductTopology's product topology
    ([open_max_dist_iff]): a ball of the max metric is the rectangle of
    two balls, and a rectangle around a point holds the ball of the
    smaller of two radii. A subset compact in a topology is compact in
    any coarser one ([compact_coarser]), so CompactProduct's
    [compact_prod] follows again from CompactProductTop's
    [compact_prod_top] ([compact_prod_max]).

    Original over Metric, ProductTopology, CompactProduct and
    CompactProductTop.

    Contents:
    1. Compactness in a coarser topology
    2. The max metric has the product topology's opens
    3. CompactProduct's [compact_prod], again
    4. Examples

    Layer: Topology.
    Dependencies: Space, ProductTopology, Metric, Compact,
    CompactProduct, CompactProductTop; Reals Axioms, Order, MinMax;
    Numbers Linarith; Hierarchy Operations, Notations, Orders,
    HPropLattice, Subsets; HoTT Basics, Types, Truncations,
    Universes.TruncType.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice Subsets.
From Quince.Reals Require Import Axioms Order MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Topology Require Import Space ProductTopology Metric Compact CompactProduct
  CompactProductTop.

Local Open Scope hierarchy_scope.

(** * 1. Compactness in a coarser topology *)

(** A compact subset of a topology is compact in any coarser one. *)
Lemma compact_coarser {X : Type} (O1 O2 : Open X)
  (h : forall U, @is_open X O1 U -> @is_open X O2 U)
  (K : X -> HProp) (cK : @IsCompact X O2 K)
  : @IsCompact X O1 K.
Proof. intros I U oU. exact (cK I U (fun i => h _ (oU i))). Qed.

(** * 2. The max metric has the product topology's opens *)

Section Metric.

  Context {X Y : Type} (dX : X -> X -> R) `{!IsMetric dX} (dY : Y -> Y -> R) `{!IsMetric dY}.

  #[local] Instance open_X : Open X := open_metric dX.
  #[local] Instance open_Y : Open Y := open_metric dY.

  Theorem open_max_dist_iff (W : X * Y -> HProp)
    : @is_open (X * Y) (open_metric (max_dist dX dY)) W <-> @is_open (X * Y) open_prod W.
  Proof.
    split.
    - intros oW p w. refine (Trunc_functor (-1) _ (fst (open_metric_iff _ W) oW p w)).
      intros [e [pe s]].
      refine (((ball dX (fst p) e; open_ball dX _ _), (ball dY (snd p) e; open_ball dY _ _));
              ((ball_center dX _ e pe, ball_center dY _ e pe), fun q r => s q _)).
      exact (Rmax_lub_lt _ _ _ (fst r) (snd r)).
    - intro oW. apply (snd (open_metric_iff _ W)). intros p w.
      refine (Trunc_rec _ (oW p w)). intros [[[U oU] [V oV]] [[u v] s]].
      refine (Trunc_rec _ (fst (open_metric_iff dX U) oU (fst p) u)). intros [e1 [pe1 s1]].
      refine (Trunc_functor (-1) _ (fst (open_metric_iff dY V) oV (snd p) v)).
      intros [e2 [pe2 s2]].
      refine (Rmin e1 e2; (Rmin_case (fun r => 0 < r) e1 e2 pe1 pe2, fun q b => s q (_, _))).
      + apply s1. change (dX (fst p) (fst q) < e1).
        pose proof (Rmax_l (dX (fst p) (fst q)) (dY (snd p) (snd q))).
        pose proof (Rmin_l e1 e2). change (max_dist dX dY p q < Rmin e1 e2) in b.
        unfold max_dist in b. linarith.
      + apply s2. change (dY (snd p) (snd q) < e2).
        pose proof (Rmax_r (dX (fst p) (fst q)) (dY (snd p) (snd q))).
        pose proof (Rmin_r e1 e2). change (max_dist dX dY p q < Rmin e1 e2) in b.
        unfold max_dist in b. linarith.
  Qed.

  (** * 3. CompactProduct's [compact_prod], again *)
  Corollary compact_prod_max `{Funext} (K : X -> HProp) (L : Y -> HProp)
    (cK : IsCompact K) (cL : IsCompact L)
    : @IsCompact (X * Y) (open_metric (max_dist dX dY)) (prod_subset K L).
  Proof.
    pose proof (istopology_metric dX).
    exact (compact_coarser _ _ (fun W => fst (open_max_dist_iff W)) _
             (compact_prod_top K L cK cL)).
  Qed.

End Metric.

(** * 4. Examples *)

Example open_max_dist_ball {X Y : Type} (dX : X -> X -> R) `{!IsMetric dX}
  (dY : Y -> Y -> R) `{!IsMetric dY} (p : X * Y) (e : R)
  : @is_open (X * Y) (@open_prod X Y (open_metric dX) (open_metric dY))
      (ball (max_dist dX dY) p e)
  := fst (open_max_dist_iff dX dY _) (open_ball _ p e).
