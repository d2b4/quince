(** Addition and multiplication of Dedekind cuts are strongly
    extensional for the apartness of CutsApart, so the cuts are an
    apartness ring and a pseudo-ordered ring, under [Univalence] alone.
    For multiplication, the first half of the HoTT Book's Theorem 11.2.4
    comes first: a positive product forces its first factor apart from
    zero, by reading the sign of a rational box around the factors.

    Original. The statements are the HoTT Book's (first edition,
    section 11.2.1: Theorem 11.2.4 and Definition 11.2.7), cited for
    their statements only; the proofs are written fresh.

    Contents:
    1. Strong extensionality of addition
    2. Strong extensionality of multiplication
    3. Examples

    Layer: Numbers.
    Dependencies: Rationals, RationalsOrderedField, RationalsTactic,
    RationalsMinMax, Linarith, Cuts, CutsAdd, CutsMult, CutsBox,
    CutsOrder, CutsOrderAlg, CutsRing, CutsApart, Hierarchy
    Operations, Notations, Orders, Apartness, Monoid, Group, Ring,
    ApartRing, PseudoOrder, PseudoOrderedRing; HoTT Basics, Types,
    Truncations.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Apartness Monoid Group Ring
  ApartRing PseudoOrder PseudoOrderedRing.
From Quince.Numbers Require Import Rationals RationalsOrderedField RationalsTactic
  RationalsMinMax Linarith Cuts CutsAdd CutsMult CutsBox CutsOrder CutsOrderAlg CutsRing
  CutsApart.
Local Open Scope hierarchy_scope.

(** * 1. Strong extensionality of addition *)

Section Univalent.
  Context `{Univalence}.

  Lemma cut_plus_lt_cancel_r (x y z : Cut) : cut_lt (x + z) (y + z) -> cut_lt x y.
  Proof.
    intro h. pose proof (cut_plus_lt_r _ _ (- z) h) as k.
    exact (transport (fun w => cut_lt w _) (group_op_inv_cancel_r (op := plus) x z)
             (transport (fun w => cut_lt _ w) (group_op_inv_cancel_r (op := plus) y z) k)).
  Qed.

  Lemma cut_plus_lt_l (z x y : Cut) : cut_lt x y -> cut_lt (z + x) (z + y).
  Proof.
    intro h.
    exact (transport (fun w => cut_lt w _) (abgroup_comm (op := plus) x z)
             (transport (fun w => cut_lt _ w) (abgroup_comm (op := plus) y z)
                (cut_plus_lt_r _ _ z h))).
  Qed.

  Lemma cut_plus_lt_cancel_l (x y z : Cut) : cut_lt (z + x) (z + y) -> cut_lt x y.
  Proof.
    intro h. apply (cut_plus_lt_cancel_r x y z).
    exact (transport (fun w => cut_lt w _) (abgroup_comm (op := plus) z x)
             (transport (fun w => cut_lt _ w) (abgroup_comm (op := plus) z y) h)).
  Qed.

  Lemma cut_plus_apart_ext (x1 y1 x2 y2 : Cut)
    : x1 + y1 ≶ x2 + y2 -> merely ((x1 ≶ x2) + (y1 ≶ y2)).
  Proof.
    intros [h | h].
    - refine (Trunc_functor (-1) _ (cut_lt_cotrans _ _ (x2 + y1) h)). intros [k | k].
      + exact (inl (inl (cut_plus_lt_cancel_r _ _ _ k))).
      + exact (inr (inl (cut_plus_lt_cancel_l _ _ _ k))).
    - refine (Trunc_functor (-1) _ (cut_lt_cotrans _ _ (x2 + y1) h)). intros [k | k].
      + exact (inr (inr (cut_plus_lt_cancel_l _ _ _ k))).
      + exact (inl (inr (cut_plus_lt_cancel_r _ _ _ k))).
  Qed.

  Lemma cut_apart_plus_r (x y z : Cut) : x ≶ y -> x + z ≶ y + z.
  Proof.
    intros [h | h]; [left | right]; exact (cut_plus_lt_r _ _ _ h).
  Qed.

  Lemma cut_apart_sub_zero (x y : Cut) : x ≶ y -> x + - y ≶ 0.
  Proof.
    intro h.
    exact (transport (fun w => _ ≶ w) (group_inv_r (op := plus) y) (cut_apart_plus_r _ _ (- y) h)).
  Qed.

  Lemma cut_apart_of_sub_zero (x y : Cut) : x + - y ≶ 0 -> x ≶ y.
  Proof.
    intro h.
    exact (transport (fun w => w ≶ _) (group_inv_op_cancel_r (op := plus) x y)
             (transport (fun w => _ ≶ w) (monoid_unit_l (op := plus) y)
                (cut_apart_plus_r _ _ y h))).
  Qed.

End Univalent.

(** * 2. Strong extensionality of multiplication *)

Local Lemma Q_pos_of_mult_pos (a c : Q) : 0 < c -> 0 < a * c -> 0 < a.
Proof.
  intros pc h. destruct (Q_le_lt_dec a 0) as [n | p].
  - apply Empty_rec. refine (Q_lt_not_le _ _ h _).
    refine (transport (fun w => a * c ≤ w) _ (Q_mult_le_r c a 0 (Q_lt_le _ _ pc) n)). q_ring.
  - exact p.
Qed.

Local Lemma Q_neg_of_mult_pos (b c : Q) : c ≤ 0 -> 0 < b * c -> b < 0.
Proof.
  intros nc h. destruct (Q_le_lt_dec 0 b) as [n | p].
  - apply Empty_rec. refine (Q_lt_not_le _ _ h _).
    refine (transport (fun w => b * c ≤ w) _ (Q_mult_le_r_nonpos c 0 b nc n)). q_ring.
  - exact p.
Qed.

(** The first half of the HoTT Book's Theorem 11.2.4: a box around [x]
    and [y] whose corner products are positive puts [x] on one side of
    zero, read off the sign of the box's lower bound for [y]. *)
Lemma cut_mult_pos_apart (x y : Cut) : cut_lt 0 (x * y) -> x ≶ 0.
Proof.
  intro h. refine (Trunc_rec _ h). intros [q [u l]]. change (0 < q) in u.
  refine (Trunc_rec _ l). intros [B [[ac ad] [bc bd]]].
  destruct (Q_le_lt_dec (box_c B) 0) as [nc | pc].
  - left. apply tr. exists (box_b B). split.
    + exact (box_ub B).
    + change (box_b B < 0). refine (Q_neg_of_mult_pos _ _ nc _). linarith.
  - right. apply tr. exists (box_a B). split.
    + change (0 < box_a B). refine (Q_pos_of_mult_pos _ _ pc _). linarith.
    + exact (box_la B).
Qed.

Section Univalent.
  Context `{Univalence}.

  Lemma cut_neg_pos_inv (x : Cut) : cut_lt 0 (- x) -> cut_lt x 0.
  Proof.
    intro h. pose proof (cut_plus_lt_r _ _ x h) as k.
    exact (transport (fun w => cut_lt w _) (monoid_unit_l (op := plus) x)
             (transport (fun w => cut_lt _ w) (group_inv_l (op := plus) x) k)).
  Qed.

  Lemma cut_mult_apart_zero (x y : Cut) : x * y ≶ 0 -> x ≶ 0.
  Proof.
    intros [h | h].
    - pose proof (transport (fun w => cut_lt 0 w) (ring_neg_mult_l x y)^ (cut_neg_pos _ h)) as k.
      destruct (cut_mult_pos_apart _ _ k) as [n | p].
      + right. exact (transport (fun w => cut_lt 0 w) (ring_neg_neg x) (cut_neg_pos _ n)).
      + left. exact (cut_neg_pos_inv _ p).
    - exact (cut_mult_pos_apart x y h).
  Qed.

  Lemma cut_mult_apart_ext (x1 y1 x2 y2 : Cut)
    : x1 * y1 ≶ x2 * y2 -> merely ((x1 ≶ x2) + (y1 ≶ y2)).
  Proof.
    intro h. refine (Trunc_functor (-1) _ (apart_cotransitive _ _ h (x2 * y1))). intros [k | k].
    - left. apply cut_apart_of_sub_zero. apply (cut_mult_apart_zero _ y1).
      refine (transport (fun w => w ≶ 0) _ (cut_apart_sub_zero _ _ k)).
      refine (_ @ (ring_distr_r x1 (- x2) y1)^).
      exact (ap (plus (x1 * y1)) (ring_neg_mult_l x2 y1)^).
    - right. apply cut_apart_of_sub_zero. apply (cut_mult_apart_zero _ x2).
      refine (transport (fun w => w ≶ 0) _ (cut_apart_sub_zero _ _ k)).
      refine (_ @ cring_mult_comm x2 _).
      refine (_ @ (ring_distr_l x2 y1 (- y2))^).
      exact (ap (plus (x2 * y1)) (ring_neg_mult_r x2 y2)^).
  Qed.

  Global Instance isapartring_cut : IsApartRing Cut.
  Proof.
    snapply Build_IsApartRing.
    - exact _.
    - exact isapart_cut.
    - exact cut_plus_apart_ext.
    - exact cut_mult_apart_ext.
  Qed.

  Global Instance ispseudoorderedring_cut : IsPseudoOrderedRing Cut.
  Proof.
    snapply Build_IsPseudoOrderedRing.
    - exact isapartring_cut.
    - exact isfullpseudoorder_cut.
    - exact cut_plus_lt_l.
    - exact cut_mult_pos.
  Qed.

End Univalent.

(** * 3. Examples *)

(** One is apart from zero, so the product of one and one is too, and
    so is one plus zero. *)
Example cut_one_one_apart_zero `{Univalence} : (1 : Cut) ≶ 0.
Proof.
  refine (cut_mult_apart_zero 1 1 _).
  exact (transport (fun w : Cut => w ≶ 0) (monoid_unit_l (A := Cut) (op := mult) (unit := one) one)^
           (inr cut_zero_lt_one)).
Qed.
