(** Pseudo-ordered rings: apartness rings with a full pseudo-order in
    which translation preserves [<] and products of positive elements
    are positive. Translation then reflects [<] and preserves [≤], and
    adding a positive element increases;
    negation reverses [<]; [x < y] exactly when [0 < y - x]; multiplying
    by a positive element on either side preserves [<]; products of
    non-negative elements are non-negative, because a negative product
    is apart from zero and so has both factors apart from zero, hence
    positive; squares are non-negative, so [0 ≤ 1], and [0 < 1] as soon
    as [1 ≶ 0]. No finite type carries one; the rationals do
    ([Numbers/RationalsConstructive]).

    Re-proved from Coq-HoTT Classes.interfaces.orders
    ([PseudoSemiRingOrder], [FullPseudoSemiRingOrder]) and
    Classes.orders.rings and Classes.orders.semirings ([flip_lt_negate],
    [flip_neg_negate], [flip_pos_minus], [pos_mult_compat],
    [nonneg_mult_compat], [square_nonneg], [le_0_1], [lt_0_1]; the
    modules name no author) onto the Quince tower: a property class over
    [IsApartRing] and [IsFullPseudoOrder] for rings, so the partial
    subtraction field of the semiring class is not needed and the strong
    extensionality of multiplication comes from the apartness ring.

    Contents:
    1. Pseudo-ordered rings [IsPseudoOrderedRing]
    2. Translation and negation
    3. Products
    4. Squares and one

    Layer: Hierarchy.

    Provenance: Coq-HoTT; module HoTT.Classes.interfaces.orders,
    Classes.orders.rings, Classes.orders.semirings; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 1540 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Apartness Monoid Group Ring
  ApartRing PseudoOrder.
Local Open Scope hierarchy_scope.

(** * 1. Pseudo-ordered rings *)

Class IsPseudoOrderedRing (A : Type)
  `{Plus A, Mult A, Zero A, One A, Neg A, Apart A, Le A, Lt A} := {
  pseudo_ordered_ring_apartring :: IsApartRing A ;
  pseudo_ordered_ring_order :: IsFullPseudoOrder A ;
  pseudo_ordered_ring_plus_lt_l : forall x y z : A, y < z -> x + y < x + z ;
  pseudo_ordered_ring_mult_pos : forall x y : A, 0 < x -> 0 < y -> 0 < x * y }.

Global Instance ishprop_ispseudoorderedring `{Funext} {A : Type}
  `{Plus A, Mult A, Zero A, One A, Neg A, Apart A, Le A, Lt A}
  : IsHProp (IsPseudoOrderedRing A).
Proof.
  apply hprop_allpath. intros [a1 a2 a3 a4] [b1 b2 b3 b4].
  destruct (path_ishprop a1 b1), (path_ishprop a2 b2), (path_ishprop a3 b3),
    (path_ishprop a4 b4).
  reflexivity.
Qed.

Section PseudoOrderedRingLemmas.

  Context {A : Type} `{IsPseudoOrderedRing A}.

  (** * 2. Translation and negation *)

  Lemma pseudo_plus_lt_r (x y z : A) (p : x < y) : x + z < y + z.
  Proof.
    refine (transport (fun w => w < _) (abgroup_comm (op := plus) z x) _).
    refine (transport (fun w => _ < w) (abgroup_comm (op := plus) z y) _).
    exact (pseudo_ordered_ring_plus_lt_l z x y p).
  Qed.

  Lemma pseudo_plus_lt_cancel_l (x y z : A) (p : x + y < x + z) : y < z.
  Proof.
    refine (transport (fun w => w < _) (group_inv_op_cancel_l (op := plus) x y) _).
    refine (transport (fun w => _ < w) (group_inv_op_cancel_l (op := plus) x z) _).
    exact (pseudo_ordered_ring_plus_lt_l (- x) _ _ p).
  Qed.

  Lemma pseudo_lt_plus_pos (x d : A) (p : 0 < d) : x < x + d.
  Proof.
    refine (transport (fun w => w < x + d) (monoid_unit_r (op := plus) x) _).
    exact (pseudo_ordered_ring_plus_lt_l x 0 d p).
  Qed.

  Lemma pseudo_plus_le_l (x y z : A) (p : y ≤ z) : x + y ≤ x + z.
  Proof.
    apply not_lt_le_flip. intro q. exact (le_not_lt_flip y z p (pseudo_plus_lt_cancel_l x z y q)).
  Qed.

  Lemma pseudo_lt_neg (x y : A) (p : x < y) : - y < - x.
  Proof.
    pose proof (pseudo_plus_lt_r x y (- x - y) p) as q.
    refine (transport (fun w => w < _) _ (transport (fun w => _ < w) _ q)).
    - exact (sg_assoc (op := plus) _ _ _ @ ap (fun w => w - y) (group_inv_r (op := plus) x)
             @ monoid_unit_l (op := plus) _).
    - refine (ap (plus y) (abgroup_comm (op := plus) _ _) @ sg_assoc (op := plus) _ _ _ @ _).
      exact (ap (fun w => w - x) (group_inv_r (op := plus) y) @ monoid_unit_l (op := plus) _).
  Qed.

  Lemma pseudo_lt_neg_cancel (x y : A) (p : - y < - x) : x < y.
  Proof.
    exact (transport (fun w => w < _) (ring_neg_neg x)
             (transport (fun w => _ < w) (ring_neg_neg y) (pseudo_lt_neg _ _ p))).
  Qed.

  Lemma pseudo_neg_pos (x : A) (p : x < 0) : 0 < - x.
  Proof.
    exact (transport (fun w => w < _) (group_inv_unit (op := plus)) (pseudo_lt_neg x 0 p)).
  Qed.

  Lemma pseudo_pos_neg (x : A) (p : 0 < x) : - x < 0.
  Proof.
    exact (transport (fun w => _ < w) (group_inv_unit (op := plus)) (pseudo_lt_neg 0 x p)).
  Qed.

  Lemma pseudo_lt_minus_pos (x y : A) : x < y <-> 0 < y - x.
  Proof.
    split; intro p.
    - exact (transport (fun w => w < _) (group_inv_r (op := plus) x) (pseudo_plus_lt_r x y (- x) p)).
    - pose proof (pseudo_plus_lt_r _ _ x p) as q.
      refine (transport (fun w => w < _) (monoid_unit_l (op := plus) x) _).
      refine (transport (fun w => _ < w) _ q).
      refine ((sg_assoc (op := plus) _ _ _)^ @ ap (plus y) (group_inv_l (op := plus) x) @ _).
      exact (monoid_unit_r (op := plus) y).
  Qed.

  (** * 3. Products *)

  Lemma pseudo_mult_lt_l (x y z : A) (p : 0 < x) (q : y < z) : x * y < x * z.
  Proof.
    apply (snd (pseudo_lt_minus_pos _ _)).
    refine (transport (fun w => _ < w) _ (pseudo_ordered_ring_mult_pos _ _ p
              (fst (pseudo_lt_minus_pos _ _) q))).
    exact (ring_distr_l _ _ _ @ ap (plus (x * z)) (ring_neg_mult_r x y)).
  Qed.

  Lemma pseudo_mult_lt_r (x y z : A) (p : 0 < x) (q : y < z) : y * x < z * x.
  Proof.
    apply (snd (pseudo_lt_minus_pos _ _)).
    refine (transport (fun w => _ < w) _ (pseudo_ordered_ring_mult_pos _ _
              (fst (pseudo_lt_minus_pos _ _) q) p)).
    exact (ring_distr_r _ _ _ @ ap (plus (z * x)) (ring_neg_mult_l y x)).
  Qed.

  Local Lemma pos_of_apart_nonneg (x : A) (a : x ≶ 0) (h : 0 ≤ x) : 0 < x.
  Proof.
    destruct (apart_total_lt x 0 a) as [p | p]; [elim (le_not_lt_flip 0 x h p) | exact p].
  Qed.

  Lemma pseudo_mult_nonneg (x y : A) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y.
  Proof.
    apply not_lt_le_flip. intro p.
    pose proof (lt_apart _ _ p) as a.
    pose proof (pos_of_apart_nonneg x (mult_apart_zero_l x y a) hx) as px.
    pose proof (pos_of_apart_nonneg y (mult_apart_zero_r x y a) hy) as py.
    exact (pseudo_order_antisym _ _ (p, pseudo_ordered_ring_mult_pos x y px py)).
  Qed.

  (** * 4. Squares and one *)

  Lemma pseudo_square_nonneg (x : A) : 0 ≤ x * x.
  Proof.
    apply not_lt_le_flip. intro p.
    destruct (apart_total_lt x 0 (mult_apart_zero_l x x (lt_apart _ _ p))) as [q | q].
    - pose proof (pseudo_ordered_ring_mult_pos _ _ (pseudo_neg_pos x q) (pseudo_neg_pos x q)) as r.
      refine (pseudo_order_antisym _ _ (p, transport (fun w => _ < w) _ r)).
      exact (ring_neg_mult_l _ _ @ ap neg (ring_neg_mult_r _ _) @ ring_neg_neg _).
    - exact (pseudo_order_antisym _ _ (p, pseudo_ordered_ring_mult_pos x x q q)).
  Qed.

  Lemma pseudo_zero_le_one : (0 : A) ≤ 1.
  Proof.
    exact (transport (fun w => 0 ≤ w) (monoid_unit_l (op := mult) one) (pseudo_square_nonneg one)).
  Qed.

  Lemma pseudo_zero_lt_one (h : (1 : A) ≶ 0) : (0 : A) < 1.
  Proof. exact (pos_of_apart_nonneg one h pseudo_zero_le_one). Qed.

End PseudoOrderedRingLemmas.
