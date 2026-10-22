(** Inverses in a constructive field. In a field ([IsField]) the
    reciprocal of an element apart from zero is a two-sided inverse,
    and the only one: [x y = 1] forces [y = recip x a]; so it does not
    depend on the apartness proof, and equal elements have equal
    reciprocals ([field_recip_path]). The reciprocal is apart from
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
    Quince tower: the reciprocal [recip x a] takes the apartness proof
    [a] as an argument, rather than a point of the subtype of such
    elements (since 2026-10-21; before, the total [Inv] with apartness
    hypotheses).

    Contents:
    1. Two-sided inverses, their uniqueness, independence of the proof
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

  (** * 1. Two-sided inverses, their uniqueness, independence of the proof *)

  Lemma field_recip_r (x : A) (a : x ≶ 0) : x * recip x a = 1.
  Proof. exact (field_mult_recip x a). Qed.

  Lemma field_recip_l (x : A) (a : x ≶ 0) : recip x a * x = 1.
  Proof. exact (cring_mult_comm _ _ @ field_mult_recip x a). Qed.

  Lemma field_recip_unique (x y : A) (a : x ≶ 0) (p : x * y = 1) : y = recip x a.
  Proof.
    refine ((monoid_unit_l (op := mult) y)^ @ _).
    refine (ap (fun w => w * y) (field_recip_l x a)^ @ _).
    refine ((sg_assoc (op := mult) _ _ _)^ @ ap (mult (recip x a)) p @ _).
    exact (monoid_unit_r (op := mult) _).
  Qed.

  (** Equal elements have equal reciprocals, whatever the proofs. *)
  Lemma field_recip_path (x y : A) (a : x ≶ 0) (b : y ≶ 0) (p : x = y)
    : recip x a = recip y b.
  Proof. destruct p. exact (field_recip_unique x _ b (field_recip_r x a)). Qed.

  Lemma field_recip_apart_zero (x : A) (a : x ≶ 0) : recip x a ≶ 0.
  Proof.
    apply (mult_apart_zero_r x).
    exact (transport (fun w => w ≶ 0) (field_recip_r x a)^ field_nontrivial).
  Qed.

  (** * 2. Products apart from zero and cancellation *)

  Lemma field_mult_apart_zero (x y : A) (a : x ≶ 0) (b : y ≶ 0) : x * y ≶ 0.
  Proof.
    apply (apart_mult_cancel_l _ _ (recip x a)).
    refine (transport (fun w => w ≶ _) _ (transport (fun w => _ ≶ w) (ring_mult_0_r _)^ b)).
    refine ((monoid_unit_l (op := mult) y)^ @ ap (fun w => w * y) (field_recip_l x a)^ @ _).
    exact (sg_assoc (op := mult) _ _ _)^.
  Qed.

  Lemma field_mult_cancel_l (x y z : A) (a : x ≶ 0) (p : x * y = x * z) : y = z.
  Proof.
    refine ((monoid_unit_l (op := mult) y)^ @ _ @ monoid_unit_l (op := mult) z).
    refine (ap (fun w => w * y) (field_recip_l x a)^ @ _
            @ ap (fun w => w * z) (field_recip_l x a)).
    refine ((sg_assoc (op := mult) _ _ _)^ @ _ @ sg_assoc (op := mult) _ _ _).
    exact (ap (mult (recip x a)) p).
  Qed.

  (** * 3. Inverses of one, products, negatives and inverses *)

  Lemma mult_interchange (a b c d : A) : (a * b) * (c * d) = (a * c) * (b * d).
  Proof.
    refine ((sg_assoc (op := mult) _ _ _)^ @ _ @ sg_assoc (op := mult) _ _ _).
    apply ap. refine (sg_assoc (op := mult) _ _ _ @ _ @ (sg_assoc (op := mult) _ _ _)^).
    exact (ap (fun w => w * d) (cring_mult_comm b c)).
  Qed.

  Lemma field_recip_one (a : (1 : A) ≶ 0) : recip 1 a = 1.
  Proof. exact (field_recip_unique one one a (monoid_unit_l (op := mult) one))^. Qed.

  Lemma field_recip_mult (x y : A) (a : x ≶ 0) (b : y ≶ 0) (c : x * y ≶ 0)
    : recip (x * y) c = recip x a * recip y b.
  Proof.
    symmetry. apply (field_recip_unique _ _ c).
    refine (mult_interchange _ _ _ _ @ _).
    refine (ap011 mult (field_recip_r x a) (field_recip_r y b) @ _).
    exact (monoid_unit_l (op := mult) one).
  Qed.

  Lemma field_neg_apart_zero (x : A) (a : x ≶ 0) : - x ≶ 0.
  Proof.
    exact (transport (fun w => _ ≶ w) (group_inv_unit (op := plus)) (apart_neg x 0 a)).
  Qed.

  Lemma field_recip_neg (x : A) (a : x ≶ 0) (b : - x ≶ 0) : recip (- x) b = - recip x a.
  Proof.
    symmetry. apply (field_recip_unique _ _ b).
    refine (ring_neg_mult_l _ _ @ ap neg (ring_neg_mult_r _ _) @ ring_neg_neg _ @ _).
    exact (field_recip_r x a).
  Qed.

  Lemma field_recip_recip (x : A) (a : x ≶ 0) (b : recip x a ≶ 0) : recip (recip x a) b = x.
  Proof. exact (field_recip_unique _ _ b (field_recip_l x a))^. Qed.

  (** * 4. Equality of quotients *)

  Lemma field_div_mult (x y : A) (b : y ≶ 0) : (x * recip y b) * y = x.
  Proof.
    refine ((sg_assoc (op := mult) _ _ _)^ @ ap (mult x) (field_recip_l y b) @ _).
    exact (monoid_unit_r (op := mult) x).
  Qed.

  Lemma field_equal_quotients (a b c d : A) (hb : b ≶ 0) (hd : d ≶ 0)
    : a * recip b hb = c * recip d hd <-> a * d = c * b.
  Proof.
    split; intro p.
    - refine (ap (fun w => w * d) (field_div_mult a b hb)^ @ _).
      refine (ap (fun w => w * b * d) p @ _).
      refine (_ @ ap (fun w => w * b) (field_div_mult c d hd)).
      refine ((sg_assoc (op := mult) _ _ _)^ @ _ @ sg_assoc (op := mult) _ _ _).
      exact (ap (mult (c * recip d hd)) (cring_mult_comm b d)).
    - refine ((monoid_unit_r (op := mult) _)^ @ _).
      refine (ap (mult (a * recip b hb)) (field_recip_r d hd)^ @ _).
      refine (mult_interchange _ _ _ _ @ ap (fun w => w * (recip b hb * recip d hd)) p @ _).
      refine (ap (mult (c * b)) (cring_mult_comm _ _) @ mult_interchange _ _ _ _ @ _).
      refine (ap (mult (c * recip d hd)) (field_recip_r b hb) @ _).
      exact (monoid_unit_r (op := mult) _).
  Qed.

End ConstructiveField.
