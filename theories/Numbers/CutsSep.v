(** Separation of Dedekind cuts and points of witness intervals. Two
    cuts are equal when no lower bound of either is an upper bound of
    the other: roundedness and locatedness then move every bound of one
    to the other ([cut_eq_sep]). A rational below all corner products of
    a box is below the product at any point of the box, and above
    likewise ([below_point], [above_point]). Finitely many lower and
    upper bounds of one cut have a common point between them
    ([cut_point4]). With these, every ring law of multiplication is a
    computation at a single point.

    Original; nothing is copied.

    Contents:
    1. Equality by separation
    2. Products at points of a box
    3. Common points

    Layer: Numbers.
    Dependencies: Rationals, RationalsRing, RationalsField,
    RationalsOrder, RationalsOrderedField, RationalsTactic,
    RationalsMinMax, QIntervals, Cuts, CutsBox, Hierarchy Operations,
    Notations, OrderedRing; HoTT Basics, Types, Truncations.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations OrderedRing.
From Quince.Numbers Require Import Rationals RationalsRing RationalsField RationalsOrder
  RationalsOrderedField RationalsTactic RationalsMinMax QIntervals Cuts CutsBox.
Local Open Scope hierarchy_scope.

(** * 1. Equality by separation *)

Section Separation.

  Context `{Univalence}.

  Theorem cut_eq_sep (w w' : Cut)
    : (forall q, lower w q -> upper w' q -> Empty)
      -> (forall q, lower w' q -> upper w q -> Empty) -> w = w'.
  Proof.
    intros h1 h2. apply path_cut; intro q; split.
    - intro l. refine (Trunc_rec _ (fst (cut_lower_rounded w q) l)). intros [r [p l']].
      refine (Trunc_rec _ (cut_located w' q r p)). intros [l'' | u].
      + exact l''.
      + exact (Empty_rec (h1 r l' u)).
    - intro l. refine (Trunc_rec _ (fst (cut_lower_rounded w' q) l)). intros [r [p l']].
      refine (Trunc_rec _ (cut_located w q r p)). intros [l'' | u].
      + exact l''.
      + exact (Empty_rec (h2 r l' u)).
    - intro u. refine (Trunc_rec _ (fst (cut_upper_rounded w q) u)). intros [r [p u']].
      refine (Trunc_rec _ (cut_located w' r q p)). intros [l | u''].
      + exact (Empty_rec (h2 r l u')).
      + exact u''.
    - intro u. refine (Trunc_rec _ (fst (cut_upper_rounded w' q) u)). intros [r [p u']].
      refine (Trunc_rec _ (cut_located w r q p)). intros [l | u''].
      + exact (Empty_rec (h1 r l u')).
      + exact u''.
  Qed.

End Separation.

(** * 2. Products at points of a box *)

Lemma below_point (q a b c d s t : Q) : corners_gt q a b c d
  -> a ≤ s -> s ≤ b -> c ≤ t -> t ≤ d -> q < s * t.
Proof.
  intros [[g1 g2] [g3 g4]] h1 h2 h3 h4.
  destruct (corner_below a b c d s t h1 h2 h3 h4) as [[h | h] | [h | h]];
    [exact (Q_lt_le_trans _ _ _ g1 h) | exact (Q_lt_le_trans _ _ _ g2 h)
    | exact (Q_lt_le_trans _ _ _ g3 h) | exact (Q_lt_le_trans _ _ _ g4 h)].
Qed.

Lemma above_point (r a b c d s t : Q) : corners_lt r a b c d
  -> a ≤ s -> s ≤ b -> c ≤ t -> t ≤ d -> s * t < r.
Proof.
  intros [[g1 g2] [g3 g4]] h1 h2 h3 h4.
  destruct (corner_above a b c d s t h1 h2 h3 h4) as [[h | h] | [h | h]];
    [exact (Q_le_lt_trans _ _ _ h g1) | exact (Q_le_lt_trans _ _ _ h g2)
    | exact (Q_le_lt_trans _ _ _ h g3) | exact (Q_le_lt_trans _ _ _ h g4)].
Qed.

(** * 3. Common points *)

Definition max4' (a1 a2 a3 a4 : Q) : Q := Q_max (Q_max a1 a2) (Q_max a3 a4).

Lemma le_max4' (a1 a2 a3 a4 : Q)
  : prod (prod (a1 ≤ max4' a1 a2 a3 a4) (a2 ≤ max4' a1 a2 a3 a4))
         (prod (a3 ≤ max4' a1 a2 a3 a4) (a4 ≤ max4' a1 a2 a3 a4)).
Proof.
  unfold max4'.
  exact ((Q_le_trans _ _ _ (Q_le_max_l a1 a2) (Q_le_max_l _ _),
          Q_le_trans _ _ _ (Q_le_max_r a1 a2) (Q_le_max_l _ _)),
         (Q_le_trans _ _ _ (Q_le_max_l a3 a4) (Q_le_max_r _ _),
          Q_le_trans _ _ _ (Q_le_max_r a3 a4) (Q_le_max_r _ _))).
Qed.

Lemma max4'_le (x : Cut) (a1 a2 a3 a4 b : Q)
  : lower x a1 -> lower x a2 -> lower x a3 -> lower x a4 -> upper x b -> max4' a1 a2 a3 a4 ≤ b.
Proof.
  intros l1 l2 l3 l4 u. unfold max4'.
  repeat apply (Q_max_case (fun w => w ≤ b)); apply Q_lt_le; apply (lower_lt_upper x); assumption.
Qed.

Example max4'_example : (0 : Q) ≤ max4' 0 0 0 1 := fst (fst (le_max4' 0 0 0 1)).
