(** Ordered fields with decidable trichotomy are constructive ordered
    fields. Let [A] be an ordered field ([IsOrderedField]), so that any
    two elements compare as below, equal or above, and take the
    apartness [x <> y] (paths are decidable, for instance by
    [ordered_field_decidable_paths]). Then [<] is a pseudo-order: it is
    cotransitive by comparing the third element with the first, and
    elements are apart exactly when one is below the other; [≤] is the
    negation of the flipped [<]; with the trichotomy decided, the
    minimum and the maximum are the greatest lower and least upper
    bounds; so [A] is a constructive ordered field
    ([IsConstructiveOrderedField]). That class is Coq-HoTT's form of
    the ordered field of HoTT Book chapter 11, not the list of the
    Book's Definition 11.2.7, and ConstructiveOrderedField's header
    says how the two differ. The pseudo-order and the pseudo-ordered
    ring use no division: they are proved for any strictly ordered ring
    with decidable paths and a given trichotomy
    ([ispseudoorderedring_trichotomy]), such as the integers
    ([Numbers/IntPseudoOrder]), and taken at an ordered field after.

    Re-proved from Coq-HoTT Classes.orders.orders ([dec_strict_pseudo_order],
    [dec_pseudo_order], [dec_full_pseudo_order]) and Classes.orders.lattices
    ([total_meet_min], [total_join_max]; the modules name no author)
    onto the Quince tower: from Quince's [IsOrderedField], where
    upstream starts from a decidable strict order (for the
    pseudo-order, from a strictly ordered ring), and with the minimum
    and maximum defined by cases on the trichotomy.

    Contents:
    1. The full pseudo-order
    2. The pseudo-ordered ring
    3. Minimum and maximum
    4. The constructive ordered field

    Layer: Hierarchy.

    Provenance: Coq-HoTT; module HoTT.Classes.orders.orders,
    Classes.orders.lattices; commit fd312335d7949eb2b29aa33ad8552d5f49018a32;
    1219 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Apartness Monoid Ring ApartRing
  Field OrderedRing PseudoOrder PseudoOrderedRing LatticeOfOrder ConstructiveOrderedField.
Local Open Scope hierarchy_scope.

Section TrichotomyPseudoOrder.

  (** Sections 1 and 2 need only a strictly ordered ring whose
      trichotomy is decided; the integers are one ([Numbers/IntPseudoOrder]). *)

  Context `{Funext} {A : Type} `{IsStrictOrderedRing A} `{DecidablePaths A}
    (tri : forall x y : A, ((x < y) + (x = y)) + (y < x)).

  Local Lemma lt_ne (x y : A) (p : x < y) : x <> y.
  Proof. intro e. destruct e. exact (irreflexivity x p). Qed.

  (** * 1. The full pseudo-order *)

  Definition ispseudoorder_trichotomy : @IsPseudoOrder A apart_decidable _.
  Proof.
    constructor.
    - exact istightapart_decidable.
    - exact _.
    - intros x y [p q]. exact (irreflexivity x (transitivity p q)).
    - intros x y p z. apply tr. destruct (tri x z) as [[l | e] | g].
      + exact (inl l).
      + destruct e. exact (inr p).
      + exact (inr (transitivity g p)).
    - intros x y. split.
      + intro n. destruct (tri x y) as [[l | e] | g]; [exact (inl l) | elim (n e) | exact (inr g)].
      + intros [p | p]; [exact (lt_ne x y p) | exact (fun e => lt_ne y x p e^)].
  Qed.

  Definition isfullpseudoorder_trichotomy : @IsFullPseudoOrder A apart_decidable _ _.
  Proof.
    constructor.
    - exact ispseudoorder_trichotomy.
    - exact _.
    - intros x y. split.
      + intros p q. exact (strict_ordered_ring_lt_not_le y x q p).
      + intro n. destruct (tri x y) as [[l | e] | g].
        * exact (strict_ordered_ring_lt_le x y l).
        * destruct e. exact (reflexivity x).
        * elim (n g).
  Qed.

  (** * 2. The pseudo-ordered ring *)

  Definition ispseudoorderedring_trichotomy
    : @IsPseudoOrderedRing A _ _ _ _ _ apart_decidable _ _.
  Proof.
    constructor.
    - exact isapartring_decidable.
    - exact isfullpseudoorder_trichotomy.
    - exact strict_ordered_ring_plus_lt_l.
    - exact strict_ordered_ring_mult_pos.
  Qed.

End TrichotomyPseudoOrder.

Section DecidablePseudoOrder.

  Context `{Funext} {A : Type} `{IsOrderedField A} `{DecidablePaths A}.

  Local Notation tri := ordered_field_trichotomy.

  (** Sections 1 and 2 at an ordered field, whose trichotomy is a field. *)

  Definition ispseudoorder_decidable : @IsPseudoOrder A apart_decidable _
    := ispseudoorder_trichotomy tri.

  Definition isfullpseudoorder_decidable : @IsFullPseudoOrder A apart_decidable _ _
    := isfullpseudoorder_trichotomy tri.

  Definition ispseudoorderedring_decidable : @IsPseudoOrderedRing A _ _ _ _ _ apart_decidable _ _
    := ispseudoorderedring_trichotomy tri.

  (** * 3. Minimum and maximum *)

  Definition dec_min (x y : A) : A
    := match tri x y with inl _ => x | inr _ => y end.

  Definition dec_max (x y : A) : A
    := match tri x y with inl _ => y | inr _ => x end.

  Example dec_min_lt (x y : A) (p : x < y) : dec_min x y = x.
  Proof.
    unfold dec_min. destruct (tri x y) as [[l | e] | g]; [reflexivity | reflexivity |].
    elim (irreflexivity x (transitivity p g)).
  Qed.

  Example dec_max_lt (x y : A) (p : x < y) : dec_max x y = y.
  Proof.
    unfold dec_max. destruct (tri x y) as [[l | e] | g]; [reflexivity | reflexivity |].
    elim (irreflexivity x (transitivity p g)).
  Qed.

  Definition islatticeorder_decidable : @IsLatticeOrder A _ dec_min dec_max.
  Proof.
    constructor; [exact _ | intros x y .. ]; unfold meet, join, dec_min, dec_max;
      destruct (tri x y) as [[l | e] | g]; try intros z p q.
    all: try exact (reflexivity _).
    all: try exact (strict_ordered_ring_lt_le _ _ l).
    all: try exact (strict_ordered_ring_lt_le _ _ g).
    all: try (destruct e; exact (reflexivity _)).
    all: assumption.
  Qed.

  (** * 4. The constructive ordered field *)

  Definition isconstructiveorderedfield_decidable
    : @IsConstructiveOrderedField A _ _ _ _ _ apart_decidable recip_of_inv _ _ dec_min dec_max
    := {| cof_field := isfield_isdecfield ;
          cof_ring_order := ispseudoorderedring_decidable ;
          cof_lattice_order := islatticeorder_decidable |}.

End DecidablePseudoOrder.
