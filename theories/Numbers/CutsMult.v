(** Multiplication of Dedekind cuts. A rational [q] is a lower bound of
    [x y] when merely some box of witnesses for [x] and [y] has [q]
    below all four of its corner products, an upper bound when merely
    some box has [q] above all four. Roundedness goes through the
    least and greatest corner product, disjointness and locatedness
    through Numbers/CutsBox and CutsBoxDecide. Multiplication is
    commutative; one is the rational cut of 1.

    Original. The definition is the HoTT Book's (section 11.2), cited
    for its statement only; the proofs are written fresh.

    Contents:
    1. The predicates of a product
    2. The product cut
    3. Commutativity and one

    Layer: Numbers.
    Dependencies: Rationals, RationalsRing, RationalsField,
    RationalsOrder, RationalsOrderedField, RationalsTactic,
    RationalsMinMax, Cuts, CutsBox, CutsBoxDecide, Hierarchy
    Operations, Notations, OrderedRing; HoTT Basics, Types,
    Truncations; Stdlib Setoid, Morphisms, Ring.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations OrderedRing.
From Quince.Numbers Require Import Rationals RationalsRing RationalsField RationalsOrder
  RationalsOrderedField RationalsTactic RationalsMinMax Cuts CutsBox CutsBoxDecide.
From Stdlib Require Import Setoid Morphisms Ring.
Local Open Scope hierarchy_scope.

(** * 1. The predicates of a product *)

Definition mult_lower (x y : Cut) (q : Q) : HProp
  := Build_HProp (merely {B : Box x y & corners_gt q (box_a B) (box_b B) (box_c B) (box_d B)}).

Definition mult_upper (x y : Cut) (r : Q) : HProp
  := Build_HProp (merely {B : Box x y & corners_lt r (box_a B) (box_b B) (box_c B) (box_d B)}).

Lemma corners_gt_down (q q' a b c d : Q) : q < q' -> corners_gt q' a b c d -> corners_gt q a b c d.
Proof.
  intros p [[g1 g2] [g3 g4]].
  exact ((Q_lt_trans _ _ _ p g1, Q_lt_trans _ _ _ p g2), (Q_lt_trans _ _ _ p g3, Q_lt_trans _ _ _ p g4)).
Qed.

Lemma corners_lt_up (r r' a b c d : Q) : r' < r -> corners_lt r' a b c d -> corners_lt r a b c d.
Proof.
  intros p [[g1 g2] [g3 g4]].
  exact ((Q_lt_trans _ _ _ g1 p, Q_lt_trans _ _ _ g2 p), (Q_lt_trans _ _ _ g3 p, Q_lt_trans _ _ _ g4 p)).
Qed.

(** * 2. The product cut *)

Definition cut_mult (x y : Cut) : Cut.
Proof.
  snapply (Build_Cut (mult_lower x y) (mult_upper x y)).
  - refine (Trunc_rec _ (box_exists x y)). intro B.
    apply tr. exists (min4 (box_a B) (box_b B) (box_c B) (box_d B) + neg 1).
    exact (tr (B; corners_gt_min4 _ _ _ _ _ (Q_lt_minus_one _))).
  - refine (Trunc_rec _ (box_exists x y)). intro B.
    apply tr. exists (max4 (box_a B) (box_b B) (box_c B) (box_d B) + 1).
    exact (tr (B; corners_lt_max4 _ _ _ _ _ (Q_lt_plus_one _))).
  - intro q. split.
    + intro h. refine (Trunc_rec _ h). intros [B g].
      pose proof (min4_corners_gt _ _ _ _ _ g) as m.
      apply tr. exists (Q_mid q (min4 (box_a B) (box_b B) (box_c B) (box_d B))).
      exact (Q_mid_lt_l _ _ m, tr (B; corners_gt_min4 _ _ _ _ _ (Q_mid_lt_r _ _ m))).
    + intro h. refine (Trunc_rec _ h). intros [r [p h']].
      refine (Trunc_functor (-1) (fun B => _) h'). destruct B as [B g].
      exact (B; corners_gt_down _ _ _ _ _ _ p g).
  - intro r. split.
    + intro h. refine (Trunc_rec _ h). intros [B l].
      pose proof (max4_corners_lt _ _ _ _ _ l) as m.
      apply tr. exists (Q_mid (max4 (box_a B) (box_b B) (box_c B) (box_d B)) r).
      exact (Q_mid_lt_r _ _ m, tr (B; corners_lt_max4 _ _ _ _ _ (Q_mid_lt_l _ _ m))).
    + intro h. refine (Trunc_rec _ h). intros [q [p h']].
      refine (Trunc_functor (-1) (fun B => _) h'). destruct B as [B l].
      exact (B; corners_lt_up _ _ _ _ _ _ p l).
  - intros q hl hu. refine (Trunc_rec _ hl). intros [B g].
    refine (Trunc_rec _ hu). intros [B' l].
    exact (corners_disjoint x y q B B' g l).
  - intros q r p. refine (Trunc_functor (-1) _ (box_decide x y q r p)).
    intros [h | h]; [left | right]; exact (tr h).
Defined. (* data: its value is computed with *)

Example cut_mult_lower (x y : Cut) (q : Q) : lower (cut_mult x y) q = mult_lower x y q := idpath.

(** * 3. Commutativity and one *)

Definition box_swap {x y : Cut} (B : Box x y) : Box y x
  := Build_Box y x (box_c B) (box_d B) (box_a B) (box_b B)
       (box_lc B) (box_ud B) (box_la B) (box_ub B).

Lemma mult_lower_swap (x y : Cut) (q : Q) : mult_lower x y q -> mult_lower y x q.
Proof.
  intro h. refine (Trunc_functor (-1) (fun B => _) h). destruct B as [B [[g1 g2] [g3 g4]]].
  exists (box_swap B). cbn.
  exact ((Q_lt_rewrite_r (Q_mult_comm _ _) g1, Q_lt_rewrite_r (Q_mult_comm _ _) g3),
         (Q_lt_rewrite_r (Q_mult_comm _ _) g2, Q_lt_rewrite_r (Q_mult_comm _ _) g4)).
Qed.

Lemma mult_upper_swap (x y : Cut) (r : Q) : mult_upper x y r -> mult_upper y x r.
Proof.
  intro h. refine (Trunc_functor (-1) (fun B => _) h). destruct B as [B [[g1 g2] [g3 g4]]].
  exists (box_swap B). cbn.
  exact ((Q_lt_rewrite_l (Q_mult_comm _ _) g1, Q_lt_rewrite_l (Q_mult_comm _ _) g3),
         (Q_lt_rewrite_l (Q_mult_comm _ _) g2, Q_lt_rewrite_l (Q_mult_comm _ _) g4)).
Qed.

Theorem cut_mult_comm `{Univalence} (x y : Cut) : cut_mult x y = cut_mult y x.
Proof.
  apply path_cut; intro q; split; first [apply mult_lower_swap | apply mult_upper_swap].
Qed.

Definition cut_one : Cut := Q_cut 1.

Example cut_one_lower : lower cut_one 0 := idpath.
