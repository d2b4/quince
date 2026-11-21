(** The converse of Numbers/BookOrderedField: a field with the HoTT
    Book's list of Definition 11.2.7 is an [IsConstructiveOrderedField],
    so the Book's ordered fields and the Coq-HoTT axioms of
    Hierarchy/ConstructiveOrderedField agree. The reciprocal of an
    element apart from [0] is the inverse that clause (ii) gives. The
    apartness is tight: elements not apart are not below one another,
    so each is below the other and they are equal. Addition and
    multiplication are strongly extensional: from [x₁ + y₁ ≶ x₂ + y₂],
    cotransitivity at [x₂ + y₁] gives [x₁ + y₁ ≶ x₂ + y₁] or
    [x₂ + y₂ ≶ x₂ + y₁], and a common summand cancels; for products,
    [x * z ≶ y * z] gives [(x - y) * z ≶ 0], so [(x - y) * z] is
    invertible, and with it [x - y]. The apartness is the untruncated
    sum of the two strict orders, since they exclude each other.

    Original. HoTT Book, first edition (current online build),
    Definition 11.2.7 and Remark 11.2.5, p. 380, rendered 2026-11-12,
    statements only; the Book does not compare its list with another.
    The reciprocal is not made an instance, and neither is the
    Theorem, since Numbers/BookOrderedField's instance goes the other
    way.

    Contents:
    1. Order and apartness
    2. Strong extensionality
    3. The reciprocal and the Theorem
    4. The rationals

    Layer: Numbers.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Apartness Monoid Ring ApartRing
  ConstructiveField LatticeOfOrder ConstructiveOrderedField.
From Quince.Numbers Require Import Rationals RationalsOrderedField RationalsMinMax
  RationalsConstructive BookOrderedField.
Local Open Scope hierarchy_scope.

Section BookConverse.

  Context {F : Type} `{IsBookOrderedField F}.

  (** * 1. Order and apartness *)

  Lemma bof_lt_antisym (x y : F) : ~ ((x < y) * (y < x)).
  Proof.
    intros [p q]. exact (bof_lt_irrefl x (bof_lt_trans x y x p q)).
  Qed.

  (** Clause (vi) without the truncation: the two cases exclude each
      other, so their sum is a proposition. *)
  Lemma bof_apart_iff_sum (x y : F) : x ≶ y <-> (x < y) + (y < x).
  Proof.
    split.
    - intro a.
      assert (h : IsHProp ((x < y) + (y < x))).
      { apply ishprop_sum; [exact _ | exact _ | exact (fun p q => bof_lt_antisym x y (p, q))]. }
      exact (Trunc_rec idmap (fst (bof_apart_iff_lt x y) a)).
    - intro s. exact (snd (bof_apart_iff_lt x y) (tr s)).
  Qed.

  Lemma bof_tight (x y : F) (n : ~ (x ≶ y)) : x = y.
  Proof.
    apply (antisymmetry le).
    - apply (snd (bof_le_iff_not_lt x y)). intro p.
      exact (n (snd (bof_apart_iff_sum x y) (inr p))).
    - apply (snd (bof_le_iff_not_lt y x)). intro p.
      exact (n (snd (bof_apart_iff_sum x y) (inl p))).
  Qed.

  Lemma bof_lt_plus_l (x y z : F) (p : y < z) : x + y < x + z.
  Proof.
    refine (transport (fun w => w < _) (abgroup_comm (op := plus) y x) _).
    refine (transport (fun w => _ < w) (abgroup_comm (op := plus) z x) _).
    exact (fst (bof_lt_iff_plus y z x) p).
  Qed.

  Lemma bof_mult_pos (x y : F) (px : 0 < x) (py : 0 < y) : 0 < x * y.
  Proof.
    refine (transport (fun w => w < _) (ring_mult_0_l y) _).
    exact (fst (bof_lt_iff_mult 0 x y py) px).
  Qed.

  (** * 2. Strong extensionality *)

  Lemma bof_apart_plus_r (x y z : F) (a : x ≶ y) : x + z ≶ y + z.
  Proof.
    apply (snd (bof_apart_iff_sum _ _)).
    destruct (fst (bof_apart_iff_sum x y) a) as [p | p];
      [left | right]; exact (fst (bof_lt_iff_plus _ _ z) p).
  Qed.

  Lemma bof_apart_plus_cancel_r (x y z : F) (a : x + z ≶ y + z) : x ≶ y.
  Proof.
    apply (snd (bof_apart_iff_sum _ _)).
    destruct (fst (bof_apart_iff_sum _ _) a) as [p | p];
      [left | right]; exact (snd (bof_lt_iff_plus _ _ z) p).
  Qed.

  (** A factor of a product apart from [0] is apart from [0]: the
      product's inverse times the other factor is its inverse. *)
  Lemma bof_mult_apart_zero_l (x y : F) (a : x * y ≶ 0) : x ≶ 0.
  Proof.
    destruct (snd (bof_invertible_iff_apart _) a) as [w p].
    apply (fst (bof_invertible_iff_apart x)).
    exact (y * w; sg_assoc (op := mult) x y w @ p).
  Qed.

  Lemma bof_apart_mult_cancel_r (x y z : F) (a : x * z ≶ y * z) : x ≶ y.
  Proof.
    pose proof (bof_apart_plus_r _ _ (- (y * z)) a) as b.
    rewrite (group_inv_r (op := plus) (y * z)) in b.
    rewrite <- (ring_neg_mult_l y z), <- (ring_distr_r x (- y) z) in b.
    pose proof (bof_apart_plus_r _ _ y (bof_mult_apart_zero_l _ _ b)) as c.
    rewrite (monoid_unit_l (op := plus) (unit := zero) y) in c.
    rewrite <- (sg_assoc (op := plus) x (- y) y), (group_inv_l (op := plus) y),
      (monoid_unit_r (op := plus) (unit := zero) x) in c.
    exact c.
  Qed.

  Lemma bof_plus_ext (x1 y1 x2 y2 : F) (a : x1 + y1 ≶ x2 + y2)
    : merely ((x1 ≶ x2) + (y1 ≶ y2)).
  Proof.
    refine (Trunc_functor (-1) (functor_sum _ _) (bof_apart_cotrans _ _ (x2 + y1) a)).
    - exact (bof_apart_plus_cancel_r x1 x2 y1).
    - intro b. apply bof_apart_symm. apply (bof_apart_plus_cancel_r _ _ x2).
      rewrite (abgroup_comm (op := plus) y2 x2), (abgroup_comm (op := plus) y1 x2). exact b.
  Qed.

  Lemma bof_mult_ext (x1 y1 x2 y2 : F) (a : x1 * y1 ≶ x2 * y2)
    : merely ((x1 ≶ x2) + (y1 ≶ y2)).
  Proof.
    refine (Trunc_functor (-1) (functor_sum _ _) (bof_apart_cotrans _ _ (x2 * y1) a)).
    - exact (bof_apart_mult_cancel_r x1 x2 y1).
    - intro b. apply bof_apart_symm. apply (bof_apart_mult_cancel_r _ _ x2).
      rewrite (cring_mult_comm y2 x2), (cring_mult_comm y1 x2). exact b.
  Qed.

  (** * 3. The reciprocal and the Theorem *)

  (** The inverse that clause (ii) gives an element apart from [0]. *)
  Definition bof_recip : Recip F
    := fun x a => (snd (bof_invertible_iff_apart x) a).1.

  Lemma bof_mult_recip (x : F) (a : x ≶ 0) : x * bof_recip x a = 1.
  Proof.
    exact (snd (bof_invertible_iff_apart x) a).2.
  Qed.

  (** A field with the Book's list is a constructive ordered field. *)
  Theorem isconstructiveorderedfield_bof
    : @IsConstructiveOrderedField F _ _ _ _ _ _ bof_recip _ _ _ _.
  Proof.
    assert (ap : IsApart F).
    { constructor.
      - exact _.
      - intros x p. exact (bof_apart_irrefl x p).
      - exact bof_apart_symm.
      - intros x y a z.
        refine (Trunc_functor (-1) (functor_sum idmap _) (bof_apart_cotrans x y z a)).
        exact (bof_apart_symm y z). }
    assert (ar : IsApartRing F).
    { constructor; [exact _ | exact ap | exact bof_plus_ext | exact bof_mult_ext]. }
    constructor.
    - constructor; [exact _ | exact ar | | exact bof_mult_recip].
      exact (snd (bof_apart_iff_sum 1 0) (inr bof_zero_lt_one)).
    - constructor; [exact ar | | exact bof_lt_plus_l | exact bof_mult_pos].
      constructor; [ | exact _ | exact bof_le_iff_not_lt].
      constructor; [ | exact _ | | exact (fun x y p z => bof_lt_weakly_linear x y z p)
                   | exact bof_apart_iff_sum].
      + exact (Build_IsTightApart F _ ap bof_tight).
      + exact bof_lt_antisym.
    - exact _.
  Qed.

End BookConverse.

(** * 4. The rationals *)

(** At the rationals, the reciprocal from the Book's list is the
    rationals' own. *)
Example bof_recip_Q `{Funext} (x : Q) (a : x ≶ 0)
  : @bof_recip Q _ _ _ _ _ apart_Q _ _ Q_meet Q_join isbookorderedfield_Q x a
    = recip (Recip := recip_Q) x a.
Proof.
  apply (@field_recip_unique Q _ _ _ _ _ apart_Q recip_Q
           (@cof_field Q _ _ _ _ _ apart_Q recip_Q _ _ Q_meet Q_join isconstructiveorderedfield_Q)).
  exact (bof_mult_recip x a).
Qed.
