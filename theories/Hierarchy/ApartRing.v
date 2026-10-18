(** Apartness rings: rings with an apartness for which addition and
    multiplication are strongly extensional, so that results apart
    come from arguments apart. Apartness is then invariant under
    translation, both ways, and under negation; [x ≶ y] exactly when
    [x - y ≶ 0]; and a product apart from zero has both factors apart
    from zero. A ring with decidable paths is an apartness ring for the
    apartness [x <> y]. Constructive fields ([IsField]) are the
    commutative apartness rings in which elements apart from zero are
    invertible.

    Re-proved from UniMath Algebra.Apartness and
    Algebra.ConstructiveStructures ([isapbinop], [apCDRplus],
    [CDRplus_apcompat_l], [CDRplus_apcompat_r], [apCDRmult],
    [CDRmultapCDRzero]; Catherine Lelay, 2015) and Coq-HoTT
    Classes.theory.apartness and Classes.theory.fields
    ([strongleftcancellation_plus_field], [mult_apart_zero_l],
    [mult_apart_zero_r]; the modules name no author) onto the Quince
    tower: a property class over [IsRing] and [IsApart], whose two
    extensionality fields were before 2026-10-18 fields of [IsField].
    Translation, negation and the difference are stated for any
    apartness ring rather than for a field; the decidable case is
    moved from Field.v.

    Contents:
    1. Apartness rings [IsApartRing]
    2. Translation, negation and differences
    3. Products apart from zero
    4. Decidable paths give an apartness ring

    Layer: Hierarchy.
    Dependencies: Operations, Notations, Orders, Apartness, Monoid,
    Ring, HoTT Basics, Types, Truncations.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md, and from UniMath,
    whose notice is kept verbatim in docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Apartness Monoid Ring.
Local Open Scope hierarchy_scope.

(** * 1. Apartness rings *)

Class IsApartRing (A : Type) `{Plus A, Mult A, Zero A, One A, Neg A, Apart A} := {
  apartring_ring :: IsRing A ;
  apartring_apart :: IsApart A ;
  apartring_plus_ext : forall x1 y1 x2 y2 : A,
    x1 + y1 ≶ x2 + y2 -> merely ((x1 ≶ x2) + (y1 ≶ y2)) ;
  apartring_mult_ext : forall x1 y1 x2 y2 : A,
    x1 * y1 ≶ x2 * y2 -> merely ((x1 ≶ x2) + (y1 ≶ y2)) }.

Global Instance ishprop_isapartring `{Funext} {A : Type}
  `{Plus A, Mult A, Zero A, One A, Neg A, Apart A}
  : IsHProp (IsApartRing A).
Proof.
  apply hprop_allpath. intros [r a pe me] [r' a' pe' me'].
  destruct (path_ishprop r r'), (path_ishprop a a'),
    (path_ishprop pe pe'), (path_ishprop me me').
  reflexivity.
Qed.

Section ApartRingLemmas.

  Context {A : Type} `{IsApartRing A}.

  (** * 2. Translation, negation and differences *)

  Lemma apart_plus_cancel_r (x y z : A) (a : x + z ≶ y + z) : x ≶ y.
  Proof.
    refine (Trunc_rec _ (apartring_plus_ext _ _ _ _ a)).
    intros [b | b]; [exact b | elim (irreflexivity z b)].
  Qed.

  Lemma apart_plus_cancel_l (x y z : A) (a : z + x ≶ z + y) : x ≶ y.
  Proof.
    refine (Trunc_rec _ (apartring_plus_ext _ _ _ _ a)).
    intros [b | b]; [elim (irreflexivity z b) | exact b].
  Qed.

  Local Lemma plus_neg_cancel (w z : A) : (w + z) - z = w.
  Proof.
    exact ((sg_assoc (op := plus) _ _ _)^ @ ap (plus w) (group_inv_r (op := plus) z)
           @ monoid_unit_r (op := plus) w).
  Qed.

  Lemma apart_plus_r (x y z : A) (a : x ≶ y) : x + z ≶ y + z.
  Proof.
    apply (apart_plus_cancel_r _ _ (- z)).
    exact (transport (fun w => w ≶ _) (plus_neg_cancel x z)^
             (transport (fun w => _ ≶ w) (plus_neg_cancel y z)^ a)).
  Qed.

  Lemma apart_plus_l (x y z : A) (a : x ≶ y) : z + x ≶ z + y.
  Proof.
    refine (transport (fun w => w ≶ _) (abgroup_comm (op := plus) x z) _).
    refine (transport (fun w => _ ≶ w) (abgroup_comm (op := plus) y z) _).
    exact (apart_plus_r x y z a).
  Qed.

  Lemma apart_neg (x y : A) (a : x ≶ y) : - x ≶ - y.
  Proof.
    pose proof (apart_plus_r x y (- x - y) a) as b.
    refine (symmetry _ _ (transport (fun w => w ≶ _) _ (transport (fun w => _ ≶ w) _ b))).
    - exact (sg_assoc (op := plus) _ _ _ @ ap (fun w => w - y) (group_inv_r (op := plus) x)
             @ monoid_unit_l (op := plus) _).
    - refine (ap (plus y) (abgroup_comm (op := plus) _ _) @ sg_assoc (op := plus) _ _ _ @ _).
      exact (ap (fun w => w - x) (group_inv_r (op := plus) y) @ monoid_unit_l (op := plus) _).
  Qed.

  Lemma apart_neg_cancel (x y : A) (a : - x ≶ - y) : x ≶ y.
  Proof.
    exact (transport (fun w => w ≶ _) (ring_neg_neg x)
             (transport (fun w => _ ≶ w) (ring_neg_neg y) (apart_neg _ _ a))).
  Qed.

  Lemma apart_minus_zero (x y : A) : x ≶ y <-> x - y ≶ 0.
  Proof.
    split; intro a.
    - exact (transport (fun w => _ ≶ w) (group_inv_r (op := plus) y) (apart_plus_r x y (- y) a)).
    - apply (apart_plus_cancel_r _ _ (- y)).
      exact (transport (fun w => _ ≶ w) (group_inv_r (op := plus) y)^ a).
  Qed.

  (** * 3. Products apart from zero *)

  Lemma apart_mult_cancel_r (x y z : A) (a : x * z ≶ y * z) : x ≶ y.
  Proof.
    refine (Trunc_rec _ (apartring_mult_ext _ _ _ _ a)).
    intros [b | b]; [exact b | elim (irreflexivity z b)].
  Qed.

  Lemma apart_mult_cancel_l (x y z : A) (a : z * x ≶ z * y) : x ≶ y.
  Proof.
    refine (Trunc_rec _ (apartring_mult_ext _ _ _ _ a)).
    intros [b | b]; [elim (irreflexivity z b) | exact b].
  Qed.

  Lemma mult_apart_zero_l (x y : A) (a : x * y ≶ 0) : x ≶ 0.
  Proof.
    apply (apart_mult_cancel_r _ _ y).
    exact (transport (fun w => _ ≶ w) (ring_mult_0_l y)^ a).
  Qed.

  Lemma mult_apart_zero_r (x y : A) (a : x * y ≶ 0) : y ≶ 0.
  Proof.
    apply (apart_mult_cancel_l _ _ x).
    exact (transport (fun w => _ ≶ w) (ring_mult_0_r x)^ a).
  Qed.

End ApartRingLemmas.

(** * 4. Decidable paths give an apartness ring *)

Section DecidableApartRing.

  Context `{Funext} {A : Type} `{IsRing A} `{DecidablePaths A}.

  (** Strong extensionality of a binary operation follows from
      decidable paths: if both arguments agreed the results would. *)
  Lemma decidable_ext (f : A -> A -> A) (x1 y1 x2 y2 : A)
    : f x1 y1 <> f x2 y2 -> merely ((x1 <> x2) + (y1 <> y2)).
  Proof.
    intro ne.
    destruct (dec (x1 = x2)) as [ex | nx].
    - destruct (dec (y1 = y2)) as [ey | ny].
      + destruct ex, ey. elim (ne idpath).
      + exact (tr (inr ny)).
    - exact (tr (inl nx)).
  Qed.

  Definition isapartring_decidable : @IsApartRing A _ _ _ _ _ apart_decidable.
  Proof.
    constructor.
    - exact _.
    - exact isapart_decidable.
    - exact (decidable_ext plus).
    - exact (decidable_ext mult).
  Defined.

End DecidableApartRing.

Example isapartring_bool `{Funext}
  : @IsApartRing Bool plus_bool_xor mult_bool_and' zero_bool one_bool neg_bool apart_decidable
  := @isapartring_decidable _ Bool _ _ _ _ _ (@cring_ring _ _ _ _ _ _ iscommutativering_bool) _.
