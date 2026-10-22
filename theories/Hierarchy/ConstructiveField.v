(** Inverses in a constructive field. In a field ([IsField]) the
    inverse of an element apart from zero is a two-sided inverse, and
    the only one: [x y = 1] forces [y = / x]. The inverse is apart from
    zero, since [x (/ x) = 1] is apart from zero; a product of elements
    apart from zero is apart from zero, since multiplying it by an
    inverse gives a factor back; so multiplication by an element apart
    from zero cancels. Uniqueness gives the inverse of one, of a
    product, of a negative and of an inverse, and two quotients are
    equal exactly when the cross products are.

    Re-proved from Coq-HoTT Classes.theory.fields ([recip_inverse'],
    [recip_proper], [mult_apart_zero], [recip_apart_zero],
    [recip_distr_alt], [apart_negate], [recip_negate],
    [recip_involutive], [equal_quotients]; the module names no author)
    and UniMath Algebra.ConstructiveStructures ([CDRmultapCDRzero],
    [islinv_CDRinv], [isrinv_CDRinv]; Catherine Lelay, 2015) onto the
    Quince tower: the inverse is the total [Inv], constrained on
    elements apart from zero, rather than a function on the subtype of
    such elements, so the statements carry the apartness hypotheses.

    Contents:
    1. Two-sided inverses and their uniqueness
    2. Products apart from zero and cancellation
    3. Inverses of one, products, negatives and inverses
    4. Equality of quotients

    Layer: Hierarchy.
    Dependencies: Operations, Notations, Orders, Apartness, Monoid,
    Ring, ApartRing, Field, HoTT Basics, Types, Truncations.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md, and from UniMath,
    whose notice is kept verbatim in docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Apartness Monoid Group Ring
  ApartRing Field.
Local Open Scope hierarchy_scope.

Section ConstructiveField.

  Context {A : Type} `{IsField A}.

  (** * 1. Two-sided inverses and their uniqueness *)

  Lemma field_inv_r (x : A) (a : x ≶ 0) : x * / x = 1.
  Proof. exact (field_mult_inv x a). Qed.

  Lemma field_inv_l (x : A) (a : x ≶ 0) : / x * x = 1.
  Proof. exact (cring_mult_comm _ _ @ field_mult_inv x a). Qed.

  Lemma field_inv_unique (x y : A) (a : x ≶ 0) (p : x * y = 1) : y = / x.
  Proof.
    refine ((monoid_unit_l (op := mult) y)^ @ _).
    refine (ap (fun w => w * y) (field_inv_l x a)^ @ _).
    refine ((sg_assoc (op := mult) _ _ _)^ @ ap (mult (/ x)) p @ _).
    exact (monoid_unit_r (op := mult) _).
  Qed.

  Lemma field_inv_apart_zero (x : A) (a : x ≶ 0) : / x ≶ 0.
  Proof.
    apply (mult_apart_zero_r x).
    exact (transport (fun w => w ≶ 0) (field_inv_r x a)^ field_nontrivial).
  Qed.

  (** * 2. Products apart from zero and cancellation *)

  Lemma field_mult_apart_zero (x y : A) (a : x ≶ 0) (b : y ≶ 0) : x * y ≶ 0.
  Proof.
    apply (apart_mult_cancel_l _ _ (/ x)).
    refine (transport (fun w => w ≶ _) _ (transport (fun w => _ ≶ w) (ring_mult_0_r _)^ b)).
    refine ((monoid_unit_l (op := mult) y)^ @ ap (fun w => w * y) (field_inv_l x a)^ @ _).
    exact (sg_assoc (op := mult) _ _ _)^.
  Qed.

  Lemma field_mult_cancel_l (x y z : A) (a : x ≶ 0) (p : x * y = x * z) : y = z.
  Proof.
    refine ((monoid_unit_l (op := mult) y)^ @ _ @ monoid_unit_l (op := mult) z).
    refine (ap (fun w => w * y) (field_inv_l x a)^ @ _ @ ap (fun w => w * z) (field_inv_l x a)).
    refine ((sg_assoc (op := mult) _ _ _)^ @ _ @ sg_assoc (op := mult) _ _ _).
    exact (ap (mult (/ x)) p).
  Qed.

  (** * 3. Inverses of one, products, negatives and inverses *)

  Lemma mult_interchange (a b c d : A) : (a * b) * (c * d) = (a * c) * (b * d).
  Proof.
    refine ((sg_assoc (op := mult) _ _ _)^ @ _ @ sg_assoc (op := mult) _ _ _).
    apply ap. refine (sg_assoc (op := mult) _ _ _ @ _ @ (sg_assoc (op := mult) _ _ _)^).
    exact (ap (fun w => w * d) (cring_mult_comm b c)).
  Qed.

  Lemma field_inv_one : / (1 : A) = 1.
  Proof. exact (field_inv_unique one one field_nontrivial (monoid_unit_l (op := mult) one))^. Qed.

  Lemma field_inv_mult (x y : A) (a : x ≶ 0) (b : y ≶ 0) : / (x * y) = / x * / y.
  Proof.
    symmetry. apply (field_inv_unique _ _ (field_mult_apart_zero x y a b)).
    refine (mult_interchange _ _ _ _ @ _).
    refine (ap011 mult (field_inv_r x a) (field_inv_r y b) @ _).
    exact (monoid_unit_l (op := mult) one).
  Qed.

  Lemma field_neg_apart_zero (x : A) (a : x ≶ 0) : - x ≶ 0.
  Proof.
    exact (transport (fun w => _ ≶ w) (group_inv_unit (op := plus)) (apart_neg x 0 a)).
  Qed.

  Lemma field_inv_neg (x : A) (a : x ≶ 0) : / (- x) = - (/ x).
  Proof.
    symmetry. apply (field_inv_unique _ _ (field_neg_apart_zero x a)).
    refine (ring_neg_mult_l _ _ @ ap neg (ring_neg_mult_r _ _) @ ring_neg_neg _ @ _).
    exact (field_inv_r x a).
  Qed.

  Lemma field_inv_inv (x : A) (a : x ≶ 0) : / (/ x) = x.
  Proof. exact (field_inv_unique _ _ (field_inv_apart_zero x a) (field_inv_l x a))^. Qed.

  (** * 4. Equality of quotients *)

  Lemma field_div_mult (x y : A) (b : y ≶ 0) : (x / y) * y = x.
  Proof.
    refine ((sg_assoc (op := mult) _ _ _)^ @ ap (mult x) (field_inv_l y b) @ _).
    exact (monoid_unit_r (op := mult) x).
  Qed.

  Lemma field_equal_quotients (a b c d : A) (hb : b ≶ 0) (hd : d ≶ 0)
    : a / b = c / d <-> a * d = c * b.
  Proof.
    split; intro p.
    - refine (ap (fun w => w * d) (field_div_mult a b hb)^ @ _).
      refine (ap (fun w => w * b * d) p @ _).
      refine (_ @ ap (fun w => w * b) (field_div_mult c d hd)).
      refine ((sg_assoc (op := mult) _ _ _)^ @ _ @ sg_assoc (op := mult) _ _ _).
      exact (ap (mult (c / d)) (cring_mult_comm b d)).
    - refine ((monoid_unit_r (op := mult) _)^ @ _).
      refine (ap (mult (a / b)) (field_inv_r d hd)^ @ _).
      refine (mult_interchange _ _ _ _ @ ap (fun w => w * (/ b * / d)) p @ _).
      refine (ap (mult (c * b)) (cring_mult_comm _ _) @ mult_interchange _ _ _ _ @ _).
      refine (ap (mult (c / d)) (field_inv_r b hb) @ _).
      exact (monoid_unit_r (op := mult) _).
  Qed.

End ConstructiveField.
