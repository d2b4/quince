(** The ordered field of HoTT Book chapter 11. A constructive ordered
    field is a constructive field ([IsField]) whose apartness carries a
    pseudo-ordered ring ([IsPseudoOrderedRing]) and whose order is a
    lattice order for a minimum and a maximum ([IsLatticeOrder]). No
    trichotomy is assumed: two elements are apart exactly when one is
    below the other, and [≤] is the negation of the flipped [<]. Then
    [0 < 1], the reciprocal of a positive element is positive and of a
    negative element negative, it reverses [<] between positive
    elements, [0 < 2], and halves add up. In a lattice order whose
    order is a full pseudo-order, [x ⊔ y < z] when [x < z] and
    [y < z], and dually for [⊓]. The ordered fields of
    [OrderedRing], with decidable trichotomy, are instances
    ([DecidablePseudoOrder]), and so are the rationals
    ([Numbers/RationalsConstructive]).

    Re-proved from Coq-HoTT Classes.interfaces.orders ([OrderedField])
    and Classes.orders.fields ([pos_recip_compat], [neg_recip_compat],
    [flip_lt_recip], [field_split2]; the modules name no author),
    Classes.orders.lattices ([join_lt_l_l], [join_lt_l_r], [join_lt_r],
    [meet_lt_r_l], [meet_lt_r_r], [meet_lt_l]) and
    HoTT Book section 11.2 (Definition 11.2.7, ordered fields) onto the
    Quince tower: a property class over the field, pseudo-ordered ring
    and lattice order classes, with the reciprocal [Recip] curried over
    the apartness proof (since 2026-10-21; before, the total [Inv]).
    The Book's Definition 11.2.7 (first edition, p. 380) lists other
    axioms, (i) to (vi), among them that [x] is invertible exactly when
    [x # 0]; the class's fields are Coq-HoTT's, and this file does not
    prove that the two lists agree.
    Halves are [cof_half], multiplication by the reciprocal of [2].

    Contents:
    1. Constructive ordered fields [IsConstructiveOrderedField]
    2. Inverses of positive and negative elements
    3. Two and halves
    4. Strict inequalities with meet and join

    Layer: Hierarchy.

    Provenance: Coq-HoTT; module HoTT.Classes.interfaces.orders,
    Classes.orders.fields; HoTT Book section 11.2; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 295 upstream lines; reproved.

    Provenance: Coq-HoTT; module HoTT.Classes.orders.lattices (join_lt_l_l,
    join_lt_l_r, join_lt_r, meet_lt_r_l, meet_lt_r_r, meet_lt_l); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 656 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Apartness Monoid Ring ApartRing
  Field ConstructiveField PseudoOrder PseudoOrderedRing LatticeOfOrder.
Local Open Scope hierarchy_scope.

(** * 1. Constructive ordered fields *)

Class IsConstructiveOrderedField (A : Type)
  `{Plus A, Mult A, Zero A, One A, Neg A, Apart A} `{!Recip A} `{Le A, Lt A, Meet A, Join A} := {
  cof_field :: IsField A ;
  cof_ring_order :: IsPseudoOrderedRing A ;
  cof_lattice_order :: IsLatticeOrder A }.

Global Instance ishprop_isconstructiveorderedfield `{Funext} {A : Type}
  `{Plus A, Mult A, Zero A, One A, Neg A, Apart A} `{!Recip A} `{Le A, Lt A, Meet A, Join A}
  : IsHProp (IsConstructiveOrderedField A).
Proof.
  apply hprop_allpath. intros [a1 a2 a3] [b1 b2 b3].
  destruct (path_ishprop a1 b1), (path_ishprop a2 b2), (path_ishprop a3 b3).
  reflexivity.
Qed.

Section ConstructiveOrderedFieldLemmas.

  Context {A : Type} `{IsConstructiveOrderedField A}.

  Lemma cof_zero_lt_one : (0 : A) < 1.
  Proof. exact (pseudo_zero_lt_one field_nontrivial). Qed.

  (** * 2. Inverses of positive and negative elements *)

  Lemma cof_recip_pos (x : A) (a : x ≶ 0) (p : 0 < x) : 0 < recip x a.
  Proof.
    destruct (apart_total_lt _ _ (field_recip_apart_zero x a)) as [q | q]; [| exact q].
    pose proof (pseudo_mult_lt_l x _ _ p q) as r.
    refine (Empty_rec (pseudo_order_antisym _ _ (cof_zero_lt_one, _))).
    exact (transport (fun w => w < _) (field_recip_r x a)
             (transport (fun w => _ < w) (ring_mult_0_r x) r)).
  Qed.

  Lemma cof_recip_neg (x : A) (a : x ≶ 0) (p : x < 0) : recip x a < 0.
  Proof.
    pose proof (pseudo_neg_pos x p) as n.
    pose proof (cof_recip_pos (- x) (lt_apart_flip 0 _ n) n) as q.
    pose proof (pseudo_pos_neg _ (transport (fun w => 0 < w) (field_recip_neg x a _) q)) as r.
    exact (transport (fun w => w < 0) (ring_neg_neg _) r).
  Qed.

  Lemma cof_recip_lt (x y : A) (ax : x ≶ 0) (ay : y ≶ 0) (py : 0 < y) (p : y < x)
    : recip x ax < recip y ay.
  Proof.
    pose proof (transitivity py p : 0 < x) as px.
    pose proof (pseudo_mult_lt_l _ _ _
                  (pseudo_ordered_ring_mult_pos _ _ (cof_recip_pos x ax px) (cof_recip_pos y ay py))
                  p) as q.
    refine (transport (fun w => w < _) _ (transport (fun w => _ < w) _ q)).
    - refine ((sg_assoc (op := mult) _ _ _)^ @ ap (mult (recip x ax)) (field_recip_l y ay) @ _).
      exact (monoid_unit_r (op := mult) _).
    - refine (ap (fun w => w * x) (cring_mult_comm _ _) @ (sg_assoc (op := mult) _ _ _)^ @ _).
      exact (ap (mult (recip y ay)) (field_recip_l x ax) @ monoid_unit_r (op := mult) _).
  Qed.

  (** * 3. Two and halves *)

  Lemma cof_two_pos : (0 : A) < 2.
  Proof.
    refine (transitivity cof_zero_lt_one _).
    refine (transport (fun w => w < _) (monoid_unit_r (op := plus) one) _).
    exact (pseudo_ordered_ring_plus_lt_l one _ _ cof_zero_lt_one).
  Qed.

  Definition cof_two_apart : (2 : A) ≶ 0 := lt_apart_flip 0 2 cof_two_pos.

  (** Half of [x]. *)
  Definition cof_half (x : A) : A := x * recip 2 cof_two_apart.

  Lemma cof_half_plus_half (x : A) : cof_half x + cof_half x = x.
  Proof.
    refine (ap011 plus (monoid_unit_r (op := mult) _)^ (monoid_unit_r (op := mult) _)^ @ _).
    refine ((ring_distr_l _ _ _)^ @ _).
    exact (field_div_mult x 2 cof_two_apart).
  Qed.

End ConstructiveOrderedFieldLemmas.

(** * 4. Strict inequalities with meet and join *)

Section LatticeStrict.

  Context {A : Type} `{Apart A, Le A, Lt A, Meet A, Join A}
    `{!IsLatticeOrder A} `{!IsFullPseudoOrder A}.

  Lemma join_lt_of_lt_l (x y z : A) (p : z < x) : z < x ⊔ y.
  Proof. exact (pseudo_lt_le_trans z x _ p (join_ub_l x y)). Qed.

  Lemma join_lt_of_lt_r (x y z : A) (p : z < y) : z < x ⊔ y.
  Proof. exact (pseudo_lt_le_trans z y _ p (join_ub_r x y)). Qed.

  Lemma meet_lt_of_lt_l (x y z : A) (p : x < z) : x ⊓ y < z.
  Proof. exact (pseudo_le_lt_trans _ x z (meet_lb_l x y) p). Qed.

  Lemma meet_lt_of_lt_r (x y z : A) (p : y < z) : x ⊓ y < z.
  Proof. exact (pseudo_le_lt_trans _ y z (meet_lb_r x y) p). Qed.

  (** By cotransitivity [x ⊔ y] is below [z] or above both [x] and
      [y]; above both, [x < y] would make it at most [y], so [y ≤ x]
      and it is at most [x]. *)
  Lemma join_lt (x y z : A) (p : x < z) (q : y < z) : x ⊔ y < z.
  Proof.
    refine (Trunc_rec _ (pseudo_order_cotrans x z p (x ⊔ y))). intros [px | done].
    2: exact done.
    refine (Trunc_rec _ (pseudo_order_cotrans y z q (x ⊔ y))). intros [py | done].
    2: exact done.
    assert (yx : y ≤ x).
    { apply (snd (le_iff_not_lt_flip y x)). intro xy.
      pose proof (join_lub x y y (lt_le x y xy) (reflexivity y)) as e.
      exact (Empty_rec (pseudo_order_antisym y y (pseudo_lt_le_trans y _ y py e,
                                                    pseudo_lt_le_trans y _ y py e))). }
    pose proof (join_lub x y x (reflexivity x) yx) as e.
    exact (Empty_rec (pseudo_order_antisym x x (pseudo_lt_le_trans x _ x px e,
                                                  pseudo_lt_le_trans x _ x px e))).
  Qed.

  Lemma lt_meet (x y z : A) (p : z < x) (q : z < y) : z < x ⊓ y.
  Proof.
    refine (Trunc_rec _ (pseudo_order_cotrans z x p (x ⊓ y))). intros [done | px].
    1: exact done.
    refine (Trunc_rec _ (pseudo_order_cotrans z y q (x ⊓ y))). intros [done | py].
    1: exact done.
    assert (xy : x ≤ y).
    { apply (snd (le_iff_not_lt_flip x y)). intro yx.
      pose proof (meet_glb x y y (lt_le y x yx) (reflexivity y)) as e.
      exact (Empty_rec (pseudo_order_antisym y y (pseudo_le_lt_trans y _ y e py,
                                                    pseudo_le_lt_trans y _ y e py))). }
    pose proof (meet_glb x y x (reflexivity x) xy) as e.
    exact (Empty_rec (pseudo_order_antisym x x (pseudo_le_lt_trans x _ x e px,
                                                  pseudo_le_lt_trans x _ x e px))).
  Qed.

End LatticeStrict.
