(** Boxes of witnesses for the product of two Dedekind cuts. A box for
    [x] and [y] is a lower and an upper bound of each, [a < b] for [x]
    and [c < d] for [y]; its corner products are [a c], [a d], [b c],
    [b d]. A rational is below a box when it is below all four corner
    products, above it when above all four. Below one box and above
    another is impossible, since both boxes contain a common point;
    and for [q < r], some box has [q] below it or [r] above it, since
    boxes can be made narrow by the approximation lemma, and the
    corner products of a narrow box with bounded sides are close.

    Original; the product of cuts through corner products is the HoTT
    Book's (section 11.2), cited for its statement only.

    Contents:
    1. Boxes and corners
    2. The four corners through [Q_min] and [Q_max]
    3. No rational is both below and above
    4. Narrow boxes decide

    Layer: Numbers.
    Dependencies: Rationals, RationalsRing, RationalsField,
    RationalsOrder, RationalsOrderedField, RationalsTactic,
    RationalsMinMax, QIntervals, Cuts, CutsApprox, Hierarchy
    Operations, Notations, OrderedRing; HoTT Basics, Types,
    Truncations; Stdlib Setoid, Morphisms, Ring, Field.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations OrderedRing.
From Quince.Numbers Require Import Rationals RationalsRing RationalsField RationalsOrder
  RationalsOrderedField RationalsTactic RationalsMinMax QIntervals Cuts CutsApprox.
From Stdlib Require Import Setoid Morphisms Ring Field.
Local Open Scope hierarchy_scope.

(** * 1. Boxes and corners *)

Record Box (x y : Cut) := {
  box_a : Q ; box_b : Q ; box_c : Q ; box_d : Q ;
  box_la : lower x box_a ; box_ub : upper x box_b ;
  box_lc : lower y box_c ; box_ud : upper y box_d }.

Arguments box_a {x y} _. Arguments box_b {x y} _. Arguments box_c {x y} _.
Arguments box_d {x y} _. Arguments box_la {x y} _. Arguments box_ub {x y} _.
Arguments box_lc {x y} _. Arguments box_ud {x y} _.

Definition corners_gt (q a b c d : Q) : Type
  := prod (prod (q < a * c) (q < a * d)) (prod (q < b * c) (q < b * d)).

Definition corners_lt (r a b c d : Q) : Type
  := prod (prod (a * c < r) (a * d < r)) (prod (b * c < r) (b * d < r)).

Lemma box_exists (x y : Cut) : merely (Box x y).
Proof.
  refine (Trunc_rec _ (cut_lower_inhabited x)). intros [a la].
  refine (Trunc_rec _ (cut_upper_inhabited x)). intros [b ub].
  refine (Trunc_rec _ (cut_lower_inhabited y)). intros [c lc].
  refine (Trunc_rec _ (cut_upper_inhabited y)). intros [d ud].
  exact (tr (Build_Box x y a b c d la ub lc ud)).
Qed.

(** * 2. The four corners through [Q_min] and [Q_max] *)

Definition min4 (a b c d : Q) : Q := Q_min (Q_min (a * c) (a * d)) (Q_min (b * c) (b * d)).
Definition max4 (a b c d : Q) : Q := Q_max (Q_max (a * c) (a * d)) (Q_max (b * c) (b * d)).

Lemma corners_gt_min4 (q a b c d : Q) : q < min4 a b c d -> corners_gt q a b c d.
Proof.
  intro p. unfold min4 in p.
  pose proof (Q_lt_le_trans _ _ _ p (Q_min_le_l _ _)) as p1.
  pose proof (Q_lt_le_trans _ _ _ p (Q_min_le_r _ _)) as p2.
  exact ((Q_lt_le_trans _ _ _ p1 (Q_min_le_l _ _), Q_lt_le_trans _ _ _ p1 (Q_min_le_r _ _)),
         (Q_lt_le_trans _ _ _ p2 (Q_min_le_l _ _), Q_lt_le_trans _ _ _ p2 (Q_min_le_r _ _))).
Qed.

Lemma min4_corners_gt (q a b c d : Q) : corners_gt q a b c d -> q < min4 a b c d.
Proof. intros [[p1 p2] [p3 p4]]. exact (Q_lt_min _ _ _ (Q_lt_min _ _ _ p1 p2) (Q_lt_min _ _ _ p3 p4)). Qed.

Lemma corners_lt_max4 (r a b c d : Q) : max4 a b c d < r -> corners_lt r a b c d.
Proof.
  intro p. unfold max4 in p.
  pose proof (Q_le_lt_trans _ _ _ (Q_le_max_l _ _) p) as p1.
  pose proof (Q_le_lt_trans _ _ _ (Q_le_max_r _ _) p) as p2.
  exact ((Q_le_lt_trans _ _ _ (Q_le_max_l _ _) p1, Q_le_lt_trans _ _ _ (Q_le_max_r _ _) p1),
         (Q_le_lt_trans _ _ _ (Q_le_max_l _ _) p2, Q_le_lt_trans _ _ _ (Q_le_max_r _ _) p2)).
Qed.

Lemma max4_corners_lt (r a b c d : Q) : corners_lt r a b c d -> max4 a b c d < r.
Proof. intros [[p1 p2] [p3 p4]]. exact (Q_max_lt _ _ _ (Q_max_lt _ _ _ p1 p2) (Q_max_lt _ _ _ p3 p4)). Qed.

(** * 3. No rational is both below and above *)

Lemma box_common_point (x : Cut) (a b a' b' : Q)
  : lower x a -> upper x b -> lower x a' -> upper x b'
    -> prod (prod (a ≤ Q_max a a') (Q_max a a' ≤ b)) (prod (a' ≤ Q_max a a') (Q_max a a' ≤ b')).
Proof.
  intros la ub la' ub'.
  refine ((Q_le_max_l _ _, _), (Q_le_max_r _ _, _));
    apply (Q_max_case (fun w => w ≤ _)); apply Q_lt_le; apply (lower_lt_upper x); assumption.
Qed.

Lemma corners_disjoint (x y : Cut) (q : Q) (B B' : Box x y)
  : corners_gt q (box_a B) (box_b B) (box_c B) (box_d B)
    -> corners_lt q (box_a B') (box_b B') (box_c B') (box_d B') -> Empty.
Proof.
  intros [[g1 g2] [g3 g4]] [[l1 l2] [l3 l4]].
  destruct (box_common_point x _ _ _ _ (box_la B) (box_ub B) (box_la B') (box_ub B'))
    as [[s1 s2] [s3 s4]].
  destruct (box_common_point y _ _ _ _ (box_lc B) (box_ud B) (box_lc B') (box_ud B'))
    as [[t1 t2] [t3 t4]].
  set (s := Q_max (box_a B) (box_a B')) in *. set (t := Q_max (box_c B) (box_c B')) in *.
  assert (below : q < s * t).
  { destruct (corner_below _ _ _ _ s t s1 s2 t1 t2) as [[h | h] | [h | h]];
      [exact (Q_lt_le_trans _ _ _ g1 h) | exact (Q_lt_le_trans _ _ _ g2 h)
      | exact (Q_lt_le_trans _ _ _ g3 h) | exact (Q_lt_le_trans _ _ _ g4 h)]. }
  assert (above : s * t < q).
  { destruct (corner_above _ _ _ _ s t s3 s4 t3 t4) as [[h | h] | [h | h]];
      [exact (Q_le_lt_trans _ _ _ h l1) | exact (Q_le_lt_trans _ _ _ h l2)
      | exact (Q_le_lt_trans _ _ _ h l3) | exact (Q_le_lt_trans _ _ _ h l4)]. }
  exact (Q_lt_irrefl q (Q_lt_trans _ _ _ below above)).
Qed.

(** * 4. Narrow boxes decide *)

Lemma Q_bound_pos (a : Q) : 0 < Q_max (- a) (a + 1).
Proof.
  destruct (Q_le_lt_dec 0 a) as [h | h].
  - exact (Q_lt_le_trans _ _ _ (Q_le_lt_trans _ _ _ h (Q_lt_add_pos a 1 idpath)) (Q_le_max_r _ _)).
  - assert (n0 : - (0 : Q) = 0) by q_ring.
    exact (Q_lt_le_trans _ _ _ (Q_lt_rewrite_l n0 (Q_neg_lt _ _ h)) (Q_le_max_l _ _)).
Qed.

(** From a coarse box at [a0], [a0 + 1]: every point of [a0, a0 + 1]
    lies in [- M, M] for M = max (- a0) (a0 + 1). *)
Lemma Q_bound_interval (a0 s : Q) : a0 ≤ s -> s ≤ a0 + 1
  -> prod (- Q_max (- a0) (a0 + 1) ≤ s) (s ≤ Q_max (- a0) (a0 + 1)).
Proof.
  intros p q. split.
  - assert (e : - - a0 = a0) by q_ring.
    exact (Q_le_trans _ _ _ (Q_le_rewrite_r e (Q_neg_le _ _ (Q_le_max_l (- a0) (a0 + 1)))) p).
  - exact (Q_le_trans _ _ _ q (Q_le_max_r _ _)).
Qed.
