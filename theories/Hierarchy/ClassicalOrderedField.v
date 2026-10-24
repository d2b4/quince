(** Constructive ordered fields with a decidable order are ordered
    fields. Let [A] be a constructive ordered field
    ([IsConstructiveOrderedField]) whose strict order [<] is decidable.
    Then the apartness [x ≶ 0] is decidable, since it holds exactly
    when [x < 0] or [0 < x]; the inverse is the reciprocal where
    [x ≶ 0] and zero elsewhere, and makes [A] a decidable field, since
    the apartness is tight; [A] is a strictly ordered ring, since
    [~ (y ≤ x)] is [~ ~ (x < y)], which the decision removes; and
    deciding [x < y] and [y < x] gives trichotomy, the third case by
    tightness. So [A] is an ordered field of [OrderedRing]. Under
    [ExcludedMiddle] every strict order of a pseudo-order is decidable,
    since it is a proposition, so every constructive ordered field is
    an ordered field. This is the converse of [DecidablePseudoOrder]'s
    [isconstructiveorderedfield_decidable]. The Dedekind cuts are the
    instance (Numbers/CutsField), and [Q] computes with it
    (Numbers/RationalsConstructive).

    Original.

    Contents:
    1. The decided apartness and the inverse
    2. The decidable field
    3. The strictly ordered ring and trichotomy
    4. The ordered field, and under excluded middle

    Layer: Hierarchy.
    Dependencies: Operations, Notations, Orders, Apartness, Monoid,
    Ring, Field, OrderedRing, PseudoOrder, PseudoOrderedRing,
    ConstructiveOrderedField, HoTT Basics, Types, Truncations,
    ExcludedMiddle.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders Apartness Monoid Ring Field
  OrderedRing PseudoOrder PseudoOrderedRing ConstructiveOrderedField.
Local Open Scope hierarchy_scope.

Section ClassicalOrderedField.

  Context {A : Type} `{IsConstructiveOrderedField A} `{forall x y : A, Decidable (x < y)}.

  (** * 1. The decided apartness and the inverse *)

  Definition apart_zero_dec (x : A) : Decidable (x ≶ 0).
  Proof.
    destruct (dec (x < 0)) as [l | nl]; [exact (inl (snd (pseudo_order_apart_iff x 0) (inl l))) |].
    destruct (dec (0 < x)) as [g | ng]; [exact (inl (snd (pseudo_order_apart_iff x 0) (inr g))) |].
    right. intro a. destruct (apart_total_lt x 0 a) as [l | g]; [exact (nl l) | exact (ng g)].
  Defined. (* data: [inv_of_recip] computes through it *)

  (** A named definition, not an instance, as [Field]'s
      [recip_of_inv] is: the two would give every field two inverses. *)
  Definition inv_of_recip : Inv A
    := fun x => match apart_zero_dec x with inl a => recip x a | inr _ => 0 end.

  (** The inverse of an element apart from zero is its reciprocal,
      whichever apartness proof is given. *)
  Lemma inv_of_recip_apart (x : A) (a : x ≶ 0) : inv_of_recip x = recip x a.
  Proof.
    unfold inv_of_recip. destruct (apart_zero_dec x) as [b | nb]; [| elim (nb a)].
    exact (ap (recip x) (path_ishprop b a)).
  Qed.

  Lemma inv_of_recip_zero : inv_of_recip 0 = 0.
  Proof.
    unfold inv_of_recip. destruct (apart_zero_dec 0) as [a | na]; [| reflexivity].
    elim (irreflexivity 0 a).
  Qed.

  (** Not apart from zero is zero. *)
  Lemma apart_zero_of_ne (x : A) (ne : x <> 0) : x ≶ 0.
  Proof.
    destruct (apart_zero_dec x) as [a | na]; [exact a |]. elim (ne (tight_apart x 0 na)).
  Qed.

  (** * 2. The decidable field *)

  Definition isdecfield_recip : @IsDecField A _ _ _ _ _ inv_of_recip.
  Proof.
    snapply Build_IsDecField.
    - exact _.
    - exact (apart_ne 1 0 field_nontrivial).
    - exact inv_of_recip_zero.
    - intros x ne. change (x * inv_of_recip x = 1).
      refine (ap (mult x) (inv_of_recip_apart x (apart_zero_of_ne x ne)) @ _).
      exact (field_mult_recip x _).
  Qed.

  (** * 3. The strictly ordered ring and trichotomy *)

  Definition isstrictorderedring_pseudo : IsStrictOrderedRing A.
  Proof.
    snapply Build_IsStrictOrderedRing.
    - snapply Build_IsOrderedRing.
      + exact _.
      + exact _.
      + exact pseudo_plus_le_l.
      + exact pseudo_zero_le_one.
      + exact pseudo_mult_nonneg.
    - exact _.
    - intros x y. split.
      + intro p. exact (lt_le x y p, fun q => le_not_lt_flip y x q p).
      + intros [_ n]. destruct (dec (x < y)) as [p | np]; [exact p |].
        elim (n (not_lt_le_flip y x np)).
    - exact cof_zero_lt_one.
    - exact pseudo_mult_lt_l.
    - exact pseudo_mult_lt_r.
  Qed.

  Definition trichotomy_dec_lt (x y : A) : ((x < y) + (x = y)) + (y < x)
    := match dec (x < y) with
       | inl l => inl (inl l)
       | inr nl => match dec (y < x) with
                   | inl g => inr g
                   | inr ng => inl (inr (nlt_antisym x y nl ng))
                   end
       end.

  (** * 4. The ordered field *)

  Definition isorderedfield_dec_lt : @IsOrderedField A _ _ _ _ _ inv_of_recip _ _
    := {| ordered_field_decfield := isdecfield_recip ;
          ordered_field_strict_ordered_ring := isstrictorderedring_pseudo ;
          ordered_field_trichotomy := trichotomy_dec_lt |}.

End ClassicalOrderedField.

(** Under excluded middle, [x < y] is decided as a proposition. *)
Definition isorderedfield_classical `{ExcludedMiddle} {A : Type}
  `{IsConstructiveOrderedField A}
  : @IsOrderedField A _ _ _ _ _ inv_of_recip _ _
  := isorderedfield_dec_lt.
