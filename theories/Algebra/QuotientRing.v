(** Quotient rings. An ideal [I] of a ring is a normal subgroup of the
    additive group, which is abelian, so the cosets of [I] form the
    additive group of the quotient. Multiplication descends: if
    [-x + x'] lies in [I] so does [-(x y) + x' y = (-x + x') y], since
    [I] is a right ideal, and dually on the other side since it is a
    left ideal. The ring laws hold on classes, so the quotient is a
    ring, commutative when the ring is. The projection is a ring
    homomorphism; under Univalence its kernel is [I]. A ring
    homomorphism vanishing on [I] factors through the quotient by a
    unique homomorphism.

    Re-proved from Coq-HoTT Algebra.Rings.QuotientRing
    ([QuotientRing], [rng_quotient_map], [issurj_rng_quotient_map],
    [QuotientRing_ind_hprop], [QuotientRing_rec]; the module names no
    author) onto the Quince tower, over the quotient group of
    [QuotientGroup] with operation-class instances on its carrier.
    [issurj_rng_quotient_map] and [QuotientRing_ind_hprop] are not
    restated: [qr_class] is [QuotientGroup]'s [qclass], surjective by
    [issurj_qclass], and induction into propositions is the kernel's
    [Quotient_ind_hprop].

    Contents:
    1. The quotient ring
    2. The projection
    3. The universal property
    4. Commutative quotients

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.Rings.QuotientRing; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 184 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring AlgebraStructures.
From Quince.Algebra Require Import GroupHom Subgroup NormalSubgroup QuotientGroup RingHom Ideal.

Local Open Scope hierarchy_scope.

Global Instance isnormal_ideal {A : Type} `{IsRing A} (I : A -> Type) `{!IsIdeal I}
  : IsNormalSubgroup (A := A) plus zero neg I := isnormal_abelian I.

(** * 1. The quotient ring *)

Section QuotientRing.

  Context {A : Type} `{IsRing A} (I : A -> Type) `{!IsIdeal I}.

  Definition qr_carrier : Type := quotient (op := plus) (inv := neg) I.

  Definition qr_class (x : A) : qr_carrier := qclass (op := plus) (inv := neg) I x.

  Global Instance plus_qr : Plus qr_carrier := qmul (op := plus) (e := zero) (inv := neg) I.
  Global Instance zero_qr : Zero qr_carrier := qone (op := plus) (e := zero) (inv := neg) I.
  Global Instance neg_qr : Neg qr_carrier := qinv (op := plus) (e := zero) (inv := neg) I.
  Global Instance one_qr : One qr_carrier := qr_class 1.

  Global Instance mult_qr : Mult qr_carrier.
  Proof.
    srapply (Quotient_rec2 (qrel (op := plus) (inv := neg) I) qr_carrier (fun x y => qr_class (x * y))).
    - intros x x' y r. apply qglue. unfold qrel, coset in *.
      refine (transport I _ (ideal_mult_r I _ y r)).
      exact (ring_distr_r _ _ y @ ap (fun w => w + _) (ring_neg_mult_l x y)).
    - intros x y y' r. apply qglue. unfold qrel, coset in *.
      refine (transport I _ (ideal_mult_l I x _ r)).
      exact (ring_distr_l x _ _ @ ap (fun w => w + _) (ring_neg_mult_r x y)).
  Defined. (* data: an instance whose fields are computed with *)

  Example qr_plus_class (x y : A) : qr_class x + qr_class y = qr_class (x + y) := idpath.

  Example qr_mult_class (x y : A) : qr_class x * qr_class y = qr_class (x * y) := idpath.

  Global Instance isring_qr : IsRing qr_carrier.
  Proof.
    snrefine (Build_IsRing _ _ _ _ _ _ (Build_IsAbGroup _ _ _ _ _ _)
                (Build_IsMonoid _ _ _ (Build_IsSemiGroup _ _ _ _) _ _) _ _).
    - exact (isgroup_quotient I).
    - srapply Quotient_ind2_hprop. intros x y. exact (ap qr_class (abgroup_comm x y)).
    - exact _.
    - srapply Quotient_ind3_hprop. intros x y z. exact (ap qr_class (sg_assoc (op := mult) x y z)).
    - srapply Quotient_ind_hprop. intro x. exact (ap qr_class (monoid_unit_l (op := mult) x)).
    - srapply Quotient_ind_hprop. intro x. exact (ap qr_class (monoid_unit_r (op := mult) x)).
    - srapply Quotient_ind3_hprop. intros x y z. exact (ap qr_class (ring_distr_l x y z)).
    - srapply Quotient_ind3_hprop. intros x y z. exact (ap qr_class (ring_distr_r x y z)).
  Qed.

  Definition quotient_ring : Ring := Build_Ring qr_carrier _ _ _ _ _ isring_qr.

  Example quotient_ring_one : @one quotient_ring _ = qr_class 1 := idpath.

  (** * 2. The projection *)

  Global Instance isringhom_qr_class : IsRingHom qr_class
    := Build_IsRingHom _ _ _ _ _ _ _ _ qr_class (fun _ _ => idpath) (fun _ _ => idpath) idpath.

  Lemma qr_class_ideal (x : A) : I x -> qr_class x = 0.
  Proof. exact (qclass_normal I x). Qed.

  Theorem kernel_qr_class `{Univalence} (x : A) : qr_class x = 0 <-> I x.
  Proof. exact (kernel_qclass I x). Qed.

  (** * 3. The universal property *)

  Context {B : Type} `{IsRing B} (f : A -> B) `{!IsRingHom f} (vanish : forall x, I x -> f x = 0).

  Definition qr_rec : qr_carrier -> B
    := quotient_rec (op := plus) (e := zero) (inv := neg) (eB := zero) (invB := neg) I f vanish.

  Example qr_rec_class (x : A) : qr_rec (qr_class x) = f x := idpath.

  Global Instance isringhom_qr_rec : IsRingHom qr_rec.
  Proof.
    constructor.
    - srapply Quotient_ind2_hprop. exact (ringhom_plus f).
    - srapply Quotient_ind2_hprop. exact (ringhom_mult f).
    - exact (ringhom_one f).
  Qed.

  Theorem qr_rec_unique (g : qr_carrier -> B) (h : forall x, g (qr_class x) = f x)
    : forall q, g q = qr_rec q.
  Proof. srapply Quotient_ind_hprop. exact h. Qed.

End QuotientRing.

(** * 4. Commutative quotients *)

Global Instance iscommutativering_qr {A : Type} `{IsCommutativeRing A} (I : A -> Type) `{!IsIdeal I}
  : IsCommutativeRing (qr_carrier I).
Proof.
  refine (Build_IsCommutativeRing _ _ _ _ _ _ (isring_qr I) _).
  srapply Quotient_ind2_hprop. intros x y. exact (ap (qr_class I) (cring_mult_comm x y)).
Qed.
