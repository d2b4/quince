(** The rationals in every field of characteristic zero. A ring has
    characteristic zero when no [of_nat (S n)] is zero; a strictly
    ordered ring has. In a decidable field of characteristic zero the
    positive integers are invertible, so the universal property of the
    localisation (RationalsLocalization.v: [Q] is the integers localised
    at the positive ones) gives a ring homomorphism [Q_to_field] from
    [Q], which is the only one. In an ordered field it is [of_Q].

    Re-proved from Coq-HoTT Classes.interfaces.rationals
    ([RationalsToField], [rationals_to_field_mor], [rationals_initial])
    and Classes.interfaces.canonical_names ([FieldCharacteristic]); from
    math-classes, by Eelis van der Weegen, Bas Spitters and Robbert
    Krebbers. The targets are decidable fields ([IsDecField]), not
    fields over an apartness, and characteristic zero is the property
    class [IsCharZero], not the characteristic as a relation; the map is
    the localisation's recursor rather than a field of an interface.

    Contents:
    1. Characteristic zero
    2. [Q] into a decidable field of characteristic zero
    3. Ordered fields

    Layer: Algebra.
    Dependencies: RingHom, IntInitial, LocalizationRec,
    RationalsLocalization; Numbers Int, IntOrder, OfInt, Rationals,
    RationalsRing, RationalsField, RationalsOrderedField, OfQ;
    Hierarchy Operations, Notations, Monoid, Ring, Orders, Field,
    OrderedRing, OrderedField; HoTT Basics, Types, Spaces.Nat, Spaces.Int.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Orders Field.
From Quince.Hierarchy Require Import OrderedRing OrderedField.
From Quince.Numbers Require Import Int IntOrder OfInt Rationals RationalsRing RationalsField.
From Quince.Numbers Require Import RationalsOrderedField OfQ.
From Quince.Algebra Require Import RingHom IntInitial LocalizationRec RationalsLocalization.

Local Open Scope hierarchy_scope.

(** * 1. Characteristic zero *)

Class IsCharZero (A : Type) `{Plus A, Zero A, One A} :=
  char_zero : forall n : nat, of_nat (A := A) (S n) <> 0.

Global Instance ischarzero_strict_ordered_ring {A : Type} `{IsStrictOrderedRing A}
  : IsCharZero A
  := fun n e => strict_order_irreflexive (A := A) 0 (transport (fun w => 0 < w) e (of_nat_pos n)).

Example ischarzero_Q : IsCharZero Q := _.

(** A positive integer is not zero in a ring of characteristic zero. *)
Lemma of_int_pos_ne_zero {A : Type} `{IsRing A} `{!IsCharZero A} (s : Int) (p : int_pos s)
  : of_int (A := A) s <> 0.
Proof.
  destruct (int_pos_to_nat s p) as [n e]. destruct e.
  rewrite of_int_of_nat. exact (char_zero n).
Qed.

(** * 2. [Q] into a decidable field of characteristic zero *)

Section ToField.

  Context {F : Type} `{IsDecField F} `{!IsCharZero F}.

  Lemma of_int_pos_mult_inv (s : Int) (p : int_pos s) : of_int (A := F) s * / of_int s = 1.
  Proof. exact (decfield_mult_inv _ (of_int_pos_ne_zero s p)). Qed.

  Definition Q_to_field : Q -> F
    := loc_rec int_pos of_int (fun s _ => / of_int s) of_int_pos_mult_inv o Q_to_loc.

  Global Instance isringhom_Q_to_field : IsRingHom Q_to_field := _.

  Lemma Q_to_field_unique (h : Q -> F) `{!IsRingHom h} (q : Q) : h q = Q_to_field q.
  Proof. exact (ringhom_Q_unique h Q_to_field q). Qed.

  Lemma Q_to_field_of_int (z : Int) : Q_to_field (of_int z) = of_int z.
  Proof. exact (ringhom_of_int Q_to_field z). Qed.

  (** On a fraction the map computes to the quotient of the images. *)
  Example Q_to_field_frac (n d : Int) (p : int_pos d)
    : Q_to_field (frac n d p) = of_int n / of_int d
    := idpath.

End ToField.

(** * 3. Ordered fields *)

Lemma Q_to_field_of_Q {F : Type} `{IsOrderedField F} (q : Q) : Q_to_field q = of_Q q.
Proof. exact (of_Q_unique Q_to_field q). Qed.

(** On [Q] itself the map is the identity. *)
Lemma Q_to_field_id (q : Q) : Q_to_field q = q.
Proof. exact (Q_to_field_unique idmap q)^. Qed.
