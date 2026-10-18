(** Minimum and maximum of rationals, by the decidable order, and the
    mixed strict and non-strict order lemmas that interval arithmetic
    on the rationals uses: decision of [≤] against [<], transitivity
    through either, rewriting, sums, differences, negation, and
    multiplication by a factor of known sign.

    Original; the statement names follow Rocq Stdlib's QArith and
    RIneq where a name exists there; nothing is copied.

    Contents:
    1. Mixed transitivity and decision
    2. Sums and negation
    3. Products by a factor of known sign
    4. [Q_min] and [Q_max]

    Layer: Numbers.
    Dependencies: Rationals, RationalsRing, RationalsField,
    RationalsOrder, RationalsOrderedField, RationalsTactic, Hierarchy
    Operations, Notations, Orders, OrderedRing; HoTT Basics, Types;
    Stdlib Setoid, Morphisms, Ring.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing.
From Quince.Numbers Require Import Rationals RationalsRing RationalsField RationalsOrder
  RationalsOrderedField RationalsTactic.
From Stdlib Require Import Setoid Morphisms Ring.
Local Open Scope hierarchy_scope.

(** * 1. Mixed transitivity and decision *)

Lemma Q_lt_le (x y : Q) : x < y -> x ≤ y.
Proof. exact (strict_ordered_ring_lt_le x y). Qed.

Lemma Q_lt_not_le (x y : Q) : x < y -> y ≤ x -> Empty.
Proof. intros p q. exact (snd (fst (Q_lt_iff x y) p) q). Qed.

Lemma Q_le_lt_dec (x y : Q) : (x ≤ y) + (y < x).
Proof.
  destruct (Q_trichotomy x y) as [[p | e] | p].
  - exact (inl (Q_lt_le x y p)).
  - destruct e. exact (inl (Q_le_refl x)).
  - exact (inr p).
Defined.

Lemma Q_lt_le_trans (x y z : Q) : x < y -> y ≤ z -> x < z.
Proof.
  intros p q. destruct (Q_trichotomy x z) as [[r | e] | r].
  - exact r.
  - destruct e. exact (Empty_rec (Q_lt_not_le x y p q)).
  - exact (Empty_rec (Q_lt_not_le z y (Q_lt_trans _ _ _ r p) q)).
Qed.

Lemma Q_le_lt_trans (x y z : Q) : x ≤ y -> y < z -> x < z.
Proof.
  intros p q. destruct (Q_trichotomy x z) as [[r | e] | r].
  - exact r.
  - destruct e. exact (Empty_rec (Q_lt_not_le y x q p)).
  - exact (Empty_rec (Q_lt_not_le y x (Q_lt_trans _ _ _ q r) p)).
Qed.

Lemma Q_le_rewrite_l {x x' y : Q} : x = x' -> x ≤ y -> x' ≤ y.
Proof. intros []. exact idmap. Qed.

Lemma Q_le_rewrite_r {x y y' : Q} : y = y' -> x ≤ y -> x ≤ y'.
Proof. intros []. exact idmap. Qed.

(** * 2. Sums and negation *)

Lemma Q_lt_rewrite_l {x x' y : Q} : x = x' -> x < y -> x' < y.
Proof. intros []. exact idmap. Qed.

Lemma Q_lt_rewrite_r {x y y' : Q} : y = y' -> x < y -> x < y'.
Proof. intros []. exact idmap. Qed.

Lemma Q_lt_add_pos (r d : Q) : 0 < d -> r < r + d.
Proof.
  intro p. exact (Q_lt_rewrite_l (Q_plus_0_r r) (strict_ordered_ring_plus_lt_l r 0 d p)).
Qed.

Lemma Q_sub_pos_lt (r d : Q) : 0 < d -> r - d < r.
Proof.
  intro p. refine (Q_lt_rewrite_r (_ : r - d + d = r) (Q_lt_add_pos _ d p)). q_ring.
Qed.

Lemma Q_lt_sub_pos (q q' : Q) : q < q' -> 0 < q' - q.
Proof.
  intro p. refine (Q_lt_rewrite_l (_ : q - q = 0) (strict_ordered_ring_plus_lt_r q q' (- q) p)).
  q_ring.
Qed.

Lemma Q_plus_lt_compat (a b c d : Q) : a < b -> c < d -> a + c < b + d.
Proof.
  intros p p'.
  exact (Q_lt_trans _ _ _ (strict_ordered_ring_plus_lt_r a b c p)
           (strict_ordered_ring_plus_lt_l b c d p')).
Qed.

Lemma Q_neg_lt (a b : Q) : a < b -> - b < - a.
Proof.
  intro p. refine (Q_lt_rewrite_l (_ : a + (- a - b) = - b)
                     (Q_lt_rewrite_r (_ : b + (- a - b) = - a)
                        (strict_ordered_ring_plus_lt_r a b _ p))); q_ring.
Qed.


Lemma Q_plus_le_r (x y z : Q) : x ≤ y -> x + z ≤ y + z.
Proof.
  intro p. refine (Q_le_rewrite_l (Q_plus_comm z x) (Q_le_rewrite_r (Q_plus_comm z y) _)).
  exact (Q_plus_le_l z x y p).
Qed.

Lemma Q_plus_le_compat (a b c d : Q) : a ≤ b -> c ≤ d -> a + c ≤ b + d.
Proof. intros p q. exact (Q_le_trans _ _ _ (Q_plus_le_r a b c p) (Q_plus_le_l b c d q)). Qed.

Lemma Q_neg_le (a b : Q) : a ≤ b -> - b ≤ - a.
Proof.
  intro p. refine (Q_le_rewrite_l (_ : a + (- a - b) = - b)
                     (Q_le_rewrite_r (_ : b + (- a - b) = - a) (Q_plus_le_r a b _ p))); q_ring.
Qed.

Lemma Q_le_sub_nonneg (y z : Q) : y ≤ z -> 0 ≤ z - y.
Proof.
  intro p. exact (Q_le_rewrite_l (Q_plus_neg_r y) (Q_plus_le_r y z (- y) p)).
Qed.

(** * 3. Products by a factor of known sign *)

Lemma Q_mult_le_l (x y z : Q) : 0 ≤ x -> y ≤ z -> x * y ≤ x * z.
Proof.
  intros px p.
  pose proof (ordered_ring_mult_nonneg x (z - y) px (Q_le_sub_nonneg y z p)) as h.
  refine (Q_le_rewrite_l (_ : 0 + x * y = x * y)
            (Q_le_rewrite_r (_ : x * (z - y) + x * y = x * z) (Q_plus_le_r _ _ (x * y) h)));
    q_ring.
Qed.

Lemma Q_mult_le_r (x y z : Q) : 0 ≤ x -> y ≤ z -> y * x ≤ z * x.
Proof.
  intros px p. exact (Q_le_rewrite_l (Q_mult_comm x y)
                        (Q_le_rewrite_r (Q_mult_comm x z) (Q_mult_le_l x y z px p))).
Qed.

Lemma Q_mult_le_l_nonpos (x y z : Q) : x ≤ 0 -> y ≤ z -> x * z ≤ x * y.
Proof.
  intros px p.
  assert (n0 : - (0 : Q) = 0) by q_ring.
  pose proof (Q_le_rewrite_l n0 (Q_neg_le x 0 px)) as nx.
  pose proof (Q_neg_le _ _ (Q_mult_le_l (- x) y z nx p)) as h.
  refine (Q_le_rewrite_l (_ : - (- x * z) = x * z) (Q_le_rewrite_r (_ : - (- x * y) = x * y) h));
    q_ring.
Qed.

Lemma Q_mult_le_r_nonpos (x y z : Q) : x ≤ 0 -> y ≤ z -> z * x ≤ y * x.
Proof.
  intros px p. exact (Q_le_rewrite_l (Q_mult_comm x z)
                        (Q_le_rewrite_r (Q_mult_comm x y) (Q_mult_le_l_nonpos x y z px p))).
Qed.

Lemma Q_pos_ne_zero (x : Q) : 0 < x -> x <> 0.
Proof. intros p e. destruct e^. exact (Q_lt_irrefl 0 p). Qed.

Lemma Q_inv_pos (x : Q) : 0 < x -> 0 < / x.
Proof.
  intro p. pose proof (Q_mult_inv x (Q_pos_ne_zero x p)) as h.
  destruct (Q_trichotomy 0 (/ x)) as [[l | e] | g]; [exact l | |].
  - destruct e. refine (Empty_rec (Q_one_ne_zero (h^ @ _))). q_ring.
  - pose proof (Q_mult_lt_l x (/ x) 0 p g) as h'.
    refine (Empty_rec (Q_lt_irrefl 0 (Q_lt_trans _ _ _ (_ : (0 : Q) < 1) _))); [reflexivity |].
    assert (z : x * 0 = 0) by q_ring.
    exact (Q_lt_rewrite_l h (Q_lt_rewrite_r z h')).
Qed.

(** * 4. [Q_min] and [Q_max] *)

Definition Q_min (a b : Q) : Q := match Q_le_lt_dec a b with inl _ => a | inr _ => b end.
Definition Q_max (a b : Q) : Q := match Q_le_lt_dec a b with inl _ => b | inr _ => a end.

Lemma Q_min_case (P : Q -> Type) (a b : Q) : P a -> P b -> P (Q_min a b).
Proof. intros pa pb. unfold Q_min. destruct (Q_le_lt_dec a b); assumption. Qed.

Lemma Q_max_case (P : Q -> Type) (a b : Q) : P a -> P b -> P (Q_max a b).
Proof. intros pa pb. unfold Q_max. destruct (Q_le_lt_dec a b); assumption. Qed.

Lemma Q_min_le_l (a b : Q) : Q_min a b ≤ a.
Proof. unfold Q_min. destruct (Q_le_lt_dec a b) as [p | p]; [exact (Q_le_refl a) | exact (Q_lt_le _ _ p)]. Qed.

Lemma Q_min_le_r (a b : Q) : Q_min a b ≤ b.
Proof. unfold Q_min. destruct (Q_le_lt_dec a b) as [p | p]; [exact p | exact (Q_le_refl b)]. Qed.

Lemma Q_le_max_l (a b : Q) : a ≤ Q_max a b.
Proof. unfold Q_max. destruct (Q_le_lt_dec a b) as [p | p]; [exact p | exact (Q_le_refl a)]. Qed.

Lemma Q_le_max_r (a b : Q) : b ≤ Q_max a b.
Proof. unfold Q_max. destruct (Q_le_lt_dec a b) as [p | p]; [exact (Q_le_refl b) | exact (Q_lt_le _ _ p)]. Qed.

Lemma Q_lt_min (q a b : Q) : q < a -> q < b -> q < Q_min a b.
Proof. exact (Q_min_case (fun w => q < w) a b). Qed.

Lemma Q_max_lt (q a b : Q) : a < q -> b < q -> Q_max a b < q.
Proof. exact (Q_max_case (fun w => w < q) a b). Qed.

Example Q_min_example : Q_min 0 1 = 0 := idpath.
Example Q_max_example : Q_max 0 1 = 1 := idpath.
