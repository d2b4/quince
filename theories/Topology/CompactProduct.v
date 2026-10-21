(** Products of compact subsets of metric spaces. The product [X * Y]
    of two metric spaces carries the max metric [max_dist], the larger
    of the two coordinate distances, and the product [prod_subset K L]
    of a compact subset [K] of [X] and a compact subset [L] of [Y] is
    compact in it ([compact_prod]).

    The proof is the tube lemma. For a point [x] of [K], each point
    [(x, y)] of [{x} × L] is the centre of a ball inside a member of
    the cover; the balls around the [y]s with the same radii cover
    [L], finitely many do, and the least of their radii [δ] is such
    that finitely many members of the cover hold the whole tube of
    points within [δ] of [x] in the first coordinate and in [L] in the
    second. Finitely many of the [δ]-balls around the points of [K]
    cover [K], and the lists of their tubes, joined, cover [K × L]. No
    [ExcludedMiddle] is used: every choice is made under a truncation
    and the radii are compared through [list_rmin].

    Original over Metric, Compact and MetricCompact; the statement is
    the textbook one for finite products of compact spaces, here for
    the max metric, and the tube lemma is the textbook proof.

    Contents:
    1. The max metric
    2. Tubes
    3. Products of compact subsets
    4. Examples

    Layer: Topology.
    Dependencies: Space, Base, Metric, Compact, MetricCompact; Reals
    Axioms, Ring, Order, MinMax; Numbers Linarith; Hierarchy
    Operations, Notations, Orders, Ring, OrderedRing, OrderedField,
    HPropLattice, Subsets; HoTT Basics, Types, Truncations,
    Universes.TruncType, Spaces.List.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType
  Spaces.List.Core Spaces.List.Theory.
From Quince.Hierarchy Require Import Operations Notations Orders Ring OrderedRing OrderedField
  HPropLattice Subsets.
From Quince.Reals Require Import Axioms Ring Order MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Topology Require Import Space Base Metric Compact MetricCompact.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. The max metric *)

Section MaxMetric.

  Context {X Y : Type} (dX : X -> X -> R) `{!IsMetric dX} (dY : Y -> Y -> R) `{!IsMetric dY}.

  Definition max_dist (p q : X * Y) : R := Rmax (dX (fst p) (fst q)) (dY (snd p) (snd q)).

  Global Instance ismetric_max_dist : IsMetric max_dist.
  Proof.
    split; unfold max_dist.
    - intros [x y]. cbn. rewrite (dist_self (d := dX) x), (dist_self (d := dY) y). exact (Rmax_left _ _ (Rle_refl 0)).
    - intros [x y] [x' y'] h. cbn in h |- *.
      pose proof (Rmax_l (dX x x') (dY y y')) as hx. pose proof (Rmax_r (dX x x') (dY y y')) as hy.
      rewrite h in hx, hy. apply path_prod.
      + exact (dist_eq (d := dX) x x' (Rle_antisym _ _ hx (dist_nonneg dX x x'))).
      + exact (dist_eq (d := dY) y y' (Rle_antisym _ _ hy (dist_nonneg dY y y'))).
    - intros [x y] [x' y']. cbn. rewrite (dist_sym (d := dX) x x'), (dist_sym (d := dY) y y'). reflexivity.
    - intros [x y] [x' y'] [x'' y'']. cbn.
      pose proof (dist_tri (d := dX) x x' x''). pose proof (dist_tri (d := dY) y y' y'').
      pose proof (Rmax_l (dX x x') (dY y y')). pose proof (Rmax_r (dX x x') (dY y y')).
      pose proof (Rmax_l (dX x' x'') (dY y' y'')). pose proof (Rmax_r (dX x' x'') (dY y' y'')).
      apply Rmax_lub; linarith.
  Qed.

  Definition prod_subset (K : X -> HProp) (L : Y -> HProp) : X * Y -> HProp
    := fun p => Build_HProp (K (fst p) * L (snd p)).

End MaxMetric.

(** * 2. Tubes *)

(** The concatenation of the lists a function gives along a list. *)

Fixpoint list_bind {A B : Type} (f : A -> list B) (l : list A) : list B
  := match l with
     | nil => nil
     | a :: l => f a ++ list_bind f l
     end.

Lemma inlist_bind {A B : Type} (f : A -> list B) (l : list A) (a : A) (b : B)
  (ha : InList a l) (hb : InList b (f a))
  : InList b (list_bind f l).
Proof.
  induction l as [| a' l IH]; [destruct ha |].
  destruct ha as [p | h].
  - destruct p. exact (equiv_inlist_app _ _ b (inl hb)).
  - exact (equiv_inlist_app _ _ b (inr (IH h))).
Qed.

Section Tube.

  Context {X Y : Type} (dX : X -> X -> R) `{!IsMetric dX} (dY : Y -> Y -> R) `{!IsMetric dY}.

  #[local] Instance open_X : Open X := open_metric dX.
  #[local] Instance open_Y : Open Y := open_metric dY.
  #[local] Instance open_XY : Open (X * Y) := open_metric (max_dist dX dY).

  (** The members of a list [l] of indices hold every point within
      [δ] of [x] in the first coordinate and in [L] in the second. *)
  Definition tube_covered {I : Type} (U : I -> X * Y -> HProp) (L : Y -> HProp) (x : X)
    (δ : R) (l : list I) : Type
    := forall x' y, dX x x' < δ -> L y -> merely {i : I & (InList i l * U i (x', y))%type}.

  Lemma tube {I : Type} (U : I -> X * Y -> HProp) (oU : forall i, is_open (U i))
    (L : Y -> HProp) (cL : IsCompact L) (x : X)
    (c : forall y, L y -> merely {i : I & U i (x, y)})
    : merely {δ : R & {l : list I & ((0 < δ) * tube_covered U L x δ l)%type}}.
  Proof.
    pose (J := {i : I & {y : Y & {r : R & ((0 < r)
                                         * subset (ball (max_dist dX dY) (x, y) r) (U i))%type}}}).
    refine (Trunc_functor (-1) _
              (cL J (fun j => ball dY j.2.1 j.2.2.1) (fun j => open_ball dY _ _) _)).
    - intros [l hl]. exists (list_rmin (fun j : J => j.2.2.1) l), (list_map pr1 l). split.
      + exact (list_rmin_pos _ (fun j => fst j.2.2.2) l).
      + intros x' y hx hy. refine (Trunc_functor (-1) _ (hl y hy)). intros [j [ij v]].
        exists j.1. split; [exact (inlist_map pr1 l j ij) |].
        apply (snd j.2.2.2). cbn in v |- *. unfold max_dist; cbn.
        pose proof (list_rmin_le (fun j : J => j.2.2.1) j l ij).
        apply Rmax_lub_lt; [cbn in *; linarith | exact v].
    - intros y hy. refine (Trunc_rec _ (c y hy)). intros [i u].
      refine (Trunc_functor (-1) _ (fst (open_metric_iff (max_dist dX dY) (U i)) (oU i) (x, y) u)).
      intros [r [pr sr]]. exact ((i; (y; (r; (pr, sr)))); ball_center dY y r pr).
  Qed.

  (** * 3. Products of compact subsets *)

  Theorem compact_prod (K : X -> HProp) (L : Y -> HProp) (cK : IsCompact K) (cL : IsCompact L)
    : IsCompact (prod_subset K L).
  Proof.
    intros I U oU c.
    pose (T := {x : X & {δ : R & {l : list I & ((0 < δ) * tube_covered U L x δ l)%type}}}).
    refine (Trunc_functor (-1) _
              (cK T (fun t => ball dX t.1 t.2.1) (fun t => open_ball dX _ _) _)).
    - intros [ts hts]. exists (list_bind (fun t : T => t.2.2.1) ts).
      intros [x' y] [kx ly]. refine (Trunc_rec _ (hts x' kx)). intros [t [it w]].
      refine (Trunc_functor (-1) _ (snd t.2.2.2 x' y w ly)). intros [i [il u]].
      exact (i; (inlist_bind _ ts t i it il, u)).
    - intros x kx.
      refine (Trunc_functor (-1) _ (tube U oU L cL x (fun y ly => c (x, y) (kx, ly)))).
      intros [δ [l [pδ h]]]. exact ((x; (δ; (l; (pδ, h)))); ball_center dX x δ pδ).
  Qed.

End Tube.

(** * 4. Examples *)

Example max_dist_at {X Y : Type} (dX : X -> X -> R) (dY : Y -> Y -> R) (x x' : X) (y y' : Y)
  : max_dist dX dY (x, y) (x', y') = Rmax (dX x x') (dY y y')
  := idpath.

Example prod_subset_at {X Y : Type} (K : X -> HProp) (L : Y -> HProp) (x : X) (y : Y)
  : prod_subset K L (x, y) = Build_HProp (K x * L y)
  := idpath.

Example list_bind_two
  : list_bind (fun b : Bool => b :: negb b :: nil) (true :: false :: nil)
    = true :: false :: false :: true :: nil
  := idpath.
