(** Complete ordered fields, and the record that bundles one with the
    non-strict order read from the strict order, as Reals/Axioms.v
    defines it. The record [RealsModel] has one field for each name
    Reals/Axioms.v and Reals/Completeness.v give: the carrier, the seven
    operations and [Lt], and the structure with completeness as one
    class [IsCompleteField]. Numbers/CutsModel.v shows that the Dedekind
    cuts inhabit it, under [ExcludedMiddle] and [Univalence], and
    Reals/Model.v that [R] does.

    An ordered field's [≤] agrees with "[<] or [=]", by trichotomy, so
    any complete field gives a [RealsModel]
    ([iscompletefield_lt_or_eq]). No type in this layer carries an
    ordered field, so the examples are in Reals/Model.v and
    Numbers/CutsModel.v.

    Original. Completeness is stated as in Reals/Completeness.v, the
    least-upper-bound property in the shape of the Stdlib's
    [Raxioms.completeness]. It is not the HoTT Book's (first edition):
    section 11.2 proves the Dedekind reals Cauchy complete (Theorem
    11.2.12, p. 381) and Dedekind complete (Corollary 11.2.16, p. 383);
    Numbers/CutsModel proves this property for the cuts under
    [ExcludedMiddle] and [Univalence].

    Contents:
    1. Upper bounds of predicates, propositions under a propositional
       order, unique under an antisymmetric one; complete fields
       [IsCompleteField]
    2. The order "[<] or [=]" [lt_or_eq]; an Archimedean or complete
       field keeps its structure under it
    3. The record [RealsModel]

    Layer: Hierarchy.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring Field OrderedRing.
Local Open Scope hierarchy_scope.

(** * 1. Complete fields *)

Definition is_upper_bound_pred {A : Type} `{Le A} (E : A -> HProp) (m : A) : Type
  := forall x : A, E x -> x ≤ m.

Definition is_lub_pred {A : Type} `{Le A} (E : A -> HProp) (m : A) : Type
  := is_upper_bound_pred E m * (forall b : A, is_upper_bound_pred E b -> m ≤ b).

Global Instance ishprop_is_upper_bound_pred `{Funext} {A : Type} `{Le A}
  `{forall x y : A, IsHProp (x ≤ y)} (E : A -> HProp) (m : A)
  : IsHProp (is_upper_bound_pred E m).
Proof. unfold is_upper_bound_pred. exact _. Qed.

Global Instance ishprop_is_lub_pred `{Funext} {A : Type} `{Le A}
  `{forall x y : A, IsHProp (x ≤ y)} (E : A -> HProp) (m : A)
  : IsHProp (is_lub_pred E m).
Proof. unfold is_lub_pred. exact _. Qed.

(** Under an antisymmetric order a predicate has at most one least
    upper bound. *)
Lemma is_lub_pred_unique {A : Type} `{Le A} `{!AntiSymmetric (A:=A) (≤)}
  (E : A -> HProp) (m m' : A) : is_lub_pred E m -> is_lub_pred E m' -> m = m'.
Proof.
  intros [Hm Hlm] [Hm' Hlm']. exact (antisymmetry _ _ _ (Hlm m' Hm') (Hlm' m Hm)).
Qed.

(** An Archimedean ordered field in which a predicate merely bounded
    above and merely inhabited has a least upper bound. *)
Class IsCompleteField (A : Type)
  `{Plus A, Mult A, Zero A, One A, Neg A, Inv A, Le A, Lt A} := {
  complete_field_archimedean :: IsArchimedeanField A ;
  complete_field_lub : forall E : A -> HProp,
    merely {m : A & is_upper_bound_pred E m} -> merely {x : A & E x}
    -> {m : A & is_lub_pred E m} }.

(** * 2. The order read from the strict order *)

Definition lt_or_eq {A : Type} `{Lt A} : Le A := fun x y => ((x < y) + (x = y))%type.

Section LtOrEq.

  Context {A : Type} `{IsArchimedeanField A}.

  Lemma le_iff_lt_or_eq (x y : A) : x ≤ y <-> lt_or_eq x y.
  Proof.
    split.
    - intro h. destruct (ordered_field_trichotomy x y) as [[l | e] | g].
      + exact (inl l).
      + exact (inr e).
      + exact (Empty_rec (strict_ordered_ring_lt_not_le y x g h)).
    - intros [l | e].
      + exact (strict_ordered_ring_lt_le x y l).
      + destruct e. exact (reflexivity x).
  Qed.

  Lemma ishprop_lt_or_eq (x y : A) : IsHProp (lt_or_eq x y).
  Proof.
    apply ishprop_sum; [exact _ | exact _ |].
    intros l e. destruct e. exact (irreflexivity x l).
  Qed.

  Theorem isarchimedeanfield_lt_or_eq : @IsArchimedeanField A _ _ _ _ _ _ lt_or_eq _.
  Proof.
    pose proof le_iff_lt_or_eq as E.
    snapply Build_IsArchimedeanField; [snapply Build_IsOrderedField |].
    - exact _.
    - snapply Build_IsStrictOrderedRing; [snapply Build_IsOrderedRing | | | | |].
      + exact _.
      + snapply Build_IsPartialOrder; [snapply Build_IsPreOrder |].
        * exact ishprop_lt_or_eq.
        * intro x. exact (fst (E x x) (reflexivity x)).
        * intros x y z p q. exact (fst (E x z) (transitivity (snd (E x y) p) (snd (E y z) q))).
        * intros x y p q. exact (antisymmetry le x y (snd (E x y) p) (snd (E y x) q)).
      + intros x y z p. exact (fst (E _ _) (ordered_ring_plus_le_l x y z (snd (E y z) p))).
      + exact (fst (E _ _) ordered_ring_zero_le_one).
      + intros x y p q.
        exact (fst (E _ _) (ordered_ring_mult_nonneg x y (snd (E _ _) p) (snd (E _ _) q))).
      + exact _.
      + intros x y. split.
        * intro l. exact (inl l, fun h => strict_ordered_ring_lt_not_le x y l (snd (E y x) h)).
        * intros [h nh]. apply (snd (strict_ordered_ring_lt_iff x y)).
          exact (snd (E x y) h, fun k => nh (fst (E y x) k)).
      + exact strict_ordered_ring_zero_lt_one.
      + exact strict_ordered_ring_mult_lt_l.
      + exact strict_ordered_ring_mult_lt_r.
    - exact ordered_field_trichotomy.
    - exact archimedean_field_archimedean.
  Defined. (* data: an instance whose fields are computed with *)

End LtOrEq.

Theorem iscompletefield_lt_or_eq {A : Type} `{IsCompleteField A}
  : @IsCompleteField A _ _ _ _ _ _ lt_or_eq _.
Proof.
  snapply Build_IsCompleteField.
  - exact isarchimedeanfield_lt_or_eq.
  - intros E hb hi.
    pose proof le_iff_lt_or_eq as I.
    refine (let u := fun m (h : @is_upper_bound_pred A lt_or_eq E m) x ex => snd (I x m) (h x ex)
            in _).
    destruct (complete_field_lub E (Trunc_functor (-1) (fun p => (p.1; u p.1 p.2)) hb) hi)
      as [m [um lm]].
    exists m. split.
    + intros x ex. exact (fst (I x m) (um x ex)).
    + intros b ub. exact (fst (I m b) (lm b (u b ub))).
Defined. (* data: an instance whose fields are computed with *)

(** * 3. The record *)

(** One field for each name of Reals/Axioms.v and Reals/Completeness.v,
    in their order; [≤] is [lt_or_eq], defined as there. *)
Record RealsModel := {
  reals_carrier :> Type ;
  reals_zero :: Zero reals_carrier ;
  reals_one :: One reals_carrier ;
  reals_plus :: Plus reals_carrier ;
  reals_mult :: Mult reals_carrier ;
  reals_neg :: Neg reals_carrier ;
  reals_inv :: Inv reals_carrier ;
  reals_lt :: Lt reals_carrier ;
  reals_complete : @IsCompleteField reals_carrier _ _ _ _ _ _ lt_or_eq _ }.
