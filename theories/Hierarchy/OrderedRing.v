(** Ordered rings, strictly ordered rings, ordered fields and
    Archimedean fields as property classes over the ring operations,
    [Le] and [Lt]. The reals of Reals/Axioms.v, the Dedekind cuts,
    are the instance; this file has no example of its own, since no finite
    type carries an ordered ring.

    Re-proved from Coq-HoTT Classes.interfaces.orders (SemiRingOrder,
    StrictSemiRingOrder, OrderedField) onto the Quince tower, in the
    shape of Mathlib's IsOrderedRing and IsStrictOrderedRing, and of its
    linear ordered field, a Field with a LinearOrder and
    IsStrictOrderedRing (Mathlib at 56a00585 has no LinearOrderedField
    class). Differences: the order is a partial order with
    a strict order coupled by x < y iff x ≤ y and not y ≤ x, where
    upstream's PseudoSemiRingOrder is built on an apartness; the
    ordered field has decidable trichotomy, which upstream's
    constructive OrderedField of HoTT book chapter 11 does not; the
    Archimedean property is stated through the natural numbers, where
    upstream's ArchimedeanProperty (Classes.interfaces.archimedean)
    goes through the rationals.

    Contents:
    1. The natural numbers in any type with 0, 1 and + [of_nat]; its
       laws into a semiring
    2. Ordered rings [IsOrderedRing]; translation and cancellation
    3. Strictly ordered rings [IsStrictOrderedRing]; strict
       translation, adding a positive element, positivity of products
    4. Ordered fields [IsOrderedField]; trichotomy is a proposition
    5. Archimedean fields [IsArchimedeanField]

    Layer: Hierarchy.

    Provenance: Coq-HoTT; module HoTT.Classes.interfaces.orders; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 199 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring Field.
Local Open Scope hierarchy_scope.

(** * 1. The natural numbers in a type with zero, one and addition *)

Fixpoint of_nat {A : Type} `{Plus A, Zero A, One A} (n : nat) : A :=
  match n with
  | O => 0
  | S n => 1 + of_nat n
  end.

Example of_nat_two_bool
  : @of_nat Bool plus_bool_xor zero_bool one_bool (S (S O)) = false := idpath.

Example of_nat_three_bool
  : @of_nat Bool plus_bool_xor zero_bool one_bool (S (S (S O))) = true := idpath.

(** [of_nat] preserves zero, one, addition and multiplication into any
    semiring; that it is the unique such map is Numbers/Nat. *)
Section OfNat.

  Context {A : Type} `{IsSemiRing A}.

  Definition of_nat_zero : of_nat (A := A) O = 0 := idpath.
  Definition of_nat_one : of_nat (A := A) (S O) = 1 := monoid_unit_r 1.

  Lemma of_nat_add (n m : nat) : of_nat (A := A) (n + m) = of_nat n + of_nat m.
  Proof.
    induction n as [| n IH].
    - exact (monoid_unit_l _)^.
    - cbn. refine (ap (plus one) IH @ _). exact (sg_assoc (op := plus) one _ _).
  Qed.

  Lemma of_nat_mul (n m : nat) : of_nat (A := A) (n * m) = of_nat n * of_nat m.
  Proof.
    induction n as [| n IH].
    - exact (semiring_absorb_l _)^.
    - cbn. refine (of_nat_add m (n * m) @ _). refine (ap (plus _) IH @ _).
      refine (_ @ (semiring_distr_r one (of_nat n) (of_nat m))^).
      exact (ap (fun w => w + _) (monoid_unit_l _)^).
  Qed.

End OfNat.

(** * 2. Ordered rings *)

Class IsOrderedRing (A : Type) `{Plus A, Mult A, Zero A, One A, Neg A, Le A} := {
  ordered_ring_ring :: IsRing A ;
  ordered_ring_partial_order :: IsPartialOrder A ;
  ordered_ring_plus_le_l : forall x y z : A, y ≤ z -> x + y ≤ x + z ;
  ordered_ring_zero_le_one : (0 : A) ≤ 1 ;
  ordered_ring_mult_nonneg : forall x y : A, 0 ≤ x -> 0 ≤ y -> 0 ≤ x * y }.

Global Instance ishprop_isorderedring `{Funext} {A : Type}
  `{Plus A, Mult A, Zero A, One A, Neg A, Le A}
  : IsHProp (IsOrderedRing A).
Proof.
  apply hprop_allpath. intros [a1 a2 a3 a4 a5] [b1 b2 b3 b4 b5].
  destruct (path_ishprop a1 b1), (path_ishprop a2 b2), (path_ishprop a3 b3),
    (path_ishprop a4 b4), (path_ishprop a5 b5).
  reflexivity.
Qed.

Section OrderedRingLemmas.

  Context {A : Type} `{IsOrderedRing A}.

  Lemma ordered_ring_plus_le_r (x y z : A) (p : x ≤ y) : x + z ≤ y + z.
  Proof.
    refine (transport (fun w => w ≤ _) (abgroup_comm (op := plus) z x) _).
    refine (transport (fun w => _ ≤ w) (abgroup_comm (op := plus) z y) _).
    exact (ordered_ring_plus_le_l z x y p).
  Qed.

  (** Translation by [- x] undoes translation by [x]. *)
  Lemma ordered_ring_plus_le_cancel_l (x y z : A) (p : x + y ≤ x + z) : y ≤ z.
  Proof.
    pose proof (ordered_ring_plus_le_l (- x) _ _ p) as q.
    assert (e : forall w : A, - x + (x + w) = w).
    { intro w.
      refine (sg_assoc (op := plus) (- x) x w @ _).
      refine (ap (fun v => v + w)
                (group_inv_l (op := plus) (unit := zero) (inv := neg) x) @ _).
      exact (monoid_unit_l (op := plus) (unit := zero) w). }
    exact (transport (fun w => w ≤ _) (e y) (transport (fun w => _ ≤ w) (e z) q)).
  Qed.

  Lemma ordered_ring_plus_le (x y z w : A) (p : x ≤ y) (q : z ≤ w) : x + z ≤ y + w.
  Proof.
    exact (transitivity (ordered_ring_plus_le_r x y z p) (ordered_ring_plus_le_l y z w q)).
  Qed.

  Lemma ordered_ring_plus_nonneg (x y : A) (p : 0 ≤ x) (q : 0 ≤ y) : 0 ≤ x + y.
  Proof.
    exact (transport (fun v => v ≤ x + y) (monoid_unit_l (op := plus) (unit := zero) 0)
             (ordered_ring_plus_le 0 x 0 y p q)).
  Qed.

End OrderedRingLemmas.

(** * 3. Strictly ordered rings *)

Class IsStrictOrderedRing (A : Type)
  `{Plus A, Mult A, Zero A, One A, Neg A, Le A, Lt A} := {
  strict_ordered_ring_ordered_ring :: IsOrderedRing A ;
  strict_ordered_ring_strict_order :: IsStrictOrder A ;
  strict_ordered_ring_lt_iff : forall x y : A,
    (x < y) <-> ((x ≤ y) * (~ (y ≤ x)))%type ;
  strict_ordered_ring_zero_lt_one : (0 : A) < 1 ;
  strict_ordered_ring_mult_lt_l : forall x y z : A, 0 < x -> y < z -> x * y < x * z ;
  strict_ordered_ring_mult_lt_r : forall x y z : A, 0 < x -> y < z -> y * x < z * x }.

Global Instance ishprop_isstrictorderedring `{Funext} {A : Type}
  `{Plus A, Mult A, Zero A, One A, Neg A, Le A, Lt A}
  : IsHProp (IsStrictOrderedRing A).
Proof.
  apply hprop_allpath. intros [a1 a2 a3 a4 a5 a6] [b1 b2 b3 b4 b5 b6].
  destruct (path_ishprop a1 b1), (path_ishprop a2 b2), (path_ishprop a3 b3),
    (path_ishprop a4 b4), (path_ishprop a5 b5), (path_ishprop a6 b6).
  reflexivity.
Qed.

Section StrictOrderedRingLemmas.

  Context {A : Type} `{IsStrictOrderedRing A}.

  Definition strict_ordered_ring_lt_le (x y : A) (p : x < y) : x ≤ y
    := fst (fst (strict_ordered_ring_lt_iff x y) p).

  Definition strict_ordered_ring_lt_not_le (x y : A) (p : x < y) : ~ (y ≤ x)
    := snd (fst (strict_ordered_ring_lt_iff x y) p).

  Lemma strict_ordered_ring_plus_lt_l (x y z : A) (p : y < z) : x + y < x + z.
  Proof.
    apply (snd (strict_ordered_ring_lt_iff _ _)). split.
    - exact (ordered_ring_plus_le_l x y z (strict_ordered_ring_lt_le y z p)).
    - intro q.
      exact (strict_ordered_ring_lt_not_le y z p
               (ordered_ring_plus_le_cancel_l x z y q)).
  Qed.

  Lemma strict_ordered_ring_plus_lt_r (x y z : A) (p : x < y) : x + z < y + z.
  Proof.
    refine (transport (fun w => w < _) (abgroup_comm (op := plus) z x) _).
    refine (transport (fun w => _ < w) (abgroup_comm (op := plus) z y) _).
    exact (strict_ordered_ring_plus_lt_l z x y p).
  Qed.

  Lemma strict_ordered_ring_lt_plus_pos (x d : A) (p : 0 < d) : x < x + d.
  Proof.
    refine (transport (fun w => w < x + d) (monoid_unit_r (op := plus) x) _).
    exact (strict_ordered_ring_plus_lt_l x 0 d p).
  Qed.

  Lemma strict_ordered_ring_mult_pos (x y : A) (p : 0 < x) (q : 0 < y) : 0 < x * y.
  Proof.
    refine (transport (fun w => w < _) (ring_mult_0_r x) _).
    exact (strict_ordered_ring_mult_lt_l x 0 y p q).
  Qed.

End StrictOrderedRingLemmas.

(** * 4. Ordered fields *)

Class IsOrderedField (A : Type)
  `{Plus A, Mult A, Zero A, One A, Neg A, Inv A, Le A, Lt A} := {
  ordered_field_decfield :: IsDecField A ;
  ordered_field_strict_ordered_ring :: IsStrictOrderedRing A ;
  ordered_field_trichotomy : forall x y : A, ((x < y) + (x = y)) + (y < x) }.

(** Trichotomy is a proposition: the three cases exclude each other. *)
Global Instance ishprop_trichotomy {A : Type}
  `{Plus A, Mult A, Zero A, One A, Neg A, Le A, Lt A}
  `{!IsStrictOrderedRing A} (x y : A)
  : IsHProp (((x < y) + (x = y)) + (y < x)).
Proof.
  apply ishprop_sum.
  - apply ishprop_sum.
    + exact _.
    + exact _.
    + intros p e. exact (irreflexivity x (transport (fun w => x < w) e^ p)).
  - exact _.
  - intros [p | e] q.
    + exact (irreflexivity x (transitivity p q)).
    + exact (irreflexivity y (transport (fun w => y < w) e q)).
Qed.

Global Instance ishprop_isorderedfield `{Funext} {A : Type}
  `{Plus A, Mult A, Zero A, One A, Neg A, Inv A, Le A, Lt A}
  : IsHProp (IsOrderedField A).
Proof.
  apply hprop_allpath. intros [f s t] [f' s' t'].
  destruct (path_ishprop f f'), (path_ishprop s s'), (path_ishprop t t').
  reflexivity.
Qed.

(** * 5. Archimedean fields *)

Class IsArchimedeanField (A : Type)
  `{Plus A, Mult A, Zero A, One A, Neg A, Inv A, Le A, Lt A} := {
  archimedean_field_ordered_field :: IsOrderedField A ;
  archimedean_field_archimedean : forall x : A, merely { n : nat & x < of_nat n } }.

Global Instance ishprop_isarchimedeanfield `{Funext} {A : Type}
  `{Plus A, Mult A, Zero A, One A, Neg A, Inv A, Le A, Lt A}
  : IsHProp (IsArchimedeanField A).
Proof.
  apply hprop_allpath. intros [f a] [f' a'].
  destruct (path_ishprop f f'), (path_ishprop a a').
  reflexivity.
Qed.
