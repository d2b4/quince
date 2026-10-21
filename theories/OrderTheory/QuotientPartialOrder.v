(** Quotients of a partial order by a downward closed set: all its
    elements are identified to a single point, which becomes the least
    element.  The quotient is taken through Coq-HoTT's set quotient by
    any relation equivalent to "equal, or both in the set", and the
    canonical such relation is an instance.

    Translated from UniMath.OrderTheory.Posets.QuotientPoset
    (Niels van der Weide), sections 1, 2 and 4, into the Coq-HoTT
    foundation.  Upstream proves the lower-set quotient and the general
    quotient separately; here the general one is proved once and the
    canonical one is an instance.  Univalence is used to compare
    propositions, for the order on the quotient.  Section 3 (the smash
    lower set) is in SmashLowerSet.v.

    Contents:
    1. Downward closed sets and the induced relation [lower_set_rel]
    2. The order on the quotient [quotient_partial_order]
    3. The class map is monotone; the quotient is pointed
    4. The canonical quotient [lower_set_quotient_partial_order]

    Layer: OrderTheory.
    Dependencies: Preorders, PartialOrder, MonotoneMaps,
    PointedPartialOrder, HoTT Basics, Types, Truncations,
    Colimits.Quotient, Universes.HProp, Universes.TruncType.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient Universes.HProp
  Universes.TruncType.
From Quince.OrderTheory Require Import Preorders PartialOrder MonotoneMaps PointedPartialOrder.

(** * 1. Downward closed sets and the induced relation *)

Section LowerSetRel.

  Context {X : Type} (R : PartialOrder X) (I : hsubtype X).

  (** Upstream's form of downward closure, derived from Preorders.v's. *)
  Definition downward_closed_below (HI : IsDownwardClosed R I) {x y : X}
      (p : R x y) (iy : I y) : I x :=
    HI (y; iy) x p.

  (** Two elements are identified when they are equal or both lie in [I]. *)
  Definition lower_set_rel (x y : X) : Type := merely ((x = y) + (I x * I y)).

  Global Instance ishprop_lower_set_rel (x y : X) : IsHProp (lower_set_rel x y) := _.

  Global Instance reflexive_lower_set_rel : Reflexive lower_set_rel :=
    fun x => tr (inl idpath).

  Global Instance symmetric_lower_set_rel : Symmetric lower_set_rel.
  Proof.
    intros x y. refine (Trunc_rec _). intros [p | [ix iy]].
    - exact (tr (inl p^)).
    - exact (tr (inr (iy, ix))).
  Qed.

  Global Instance transitive_lower_set_rel : Transitive lower_set_rel.
  Proof.
    intros x y z p q. revert p. refine (Trunc_rec _). intros [p | [ix iy]].
    - destruct p. exact q.
    - revert q. refine (Trunc_rec _). intros [q | [_ iz]].
      + destruct q. exact (tr (inr (ix, iy))).
      + exact (tr (inr (ix, iz))).
  Qed.

End LowerSetRel.

(** * 2. The order on the quotient *)

Section QuotientOrder.

  Context `{Univalence} {X : Type} (R : PartialOrder X) (I : hsubtype X)
    (HI : IsDownwardClosed R I)
    (E : Relation X) `{forall x y, IsHProp (E x y)}
    (HE : forall x y, E x y <-> lower_set_rel I x y).

  (** On representatives: in the collapsed set, or below. *)
  Definition qrel_el (x y : X) : HProp := hor (I x) (R x y).

  Lemma qrel_el_left (x x' y : X) (p : E x x') : qrel_el x y = qrel_el x' y.
  Proof.
    apply path_hprop. apply equiv_iff_hprop.
    - refine (Trunc_rec _). intro q. refine (Trunc_rec _ (fst (HE x x') p)).
      intros [e | [ix ix']].
      + destruct e. exact (tr q).
      + exact (tr (inl ix')).
    - refine (Trunc_rec _). intro q. refine (Trunc_rec _ (fst (HE x x') p)).
      intros [e | [ix ix']].
      + destruct e. exact (tr q).
      + exact (tr (inl ix)).
  Qed.

  Lemma qrel_el_right (x y y' : X) (p : E y y') : qrel_el x y = qrel_el x y'.
  Proof.
    apply path_hprop. apply equiv_iff_hprop.
    - refine (Trunc_rec _). intro q. refine (Trunc_rec _ (fst (HE y y') p)).
      intros [e | [iy iy']].
      + destruct e. exact (tr q).
      + destruct q as [ix | r].
        * exact (tr (inl ix)).
        * exact (tr (inl (downward_closed_below R I HI r iy))).
    - refine (Trunc_rec _). intro q. refine (Trunc_rec _ (fst (HE y y') p)).
      intros [e | [iy iy']].
      + destruct e. exact (tr q).
      + destruct q as [ix | r].
        * exact (tr (inl ix)).
        * exact (tr (inl (downward_closed_below R I HI r iy'))).
  Qed.

  Definition qrel : X / E -> X / E -> HProp :=
    Quotient_rec2 E HProp qrel_el qrel_el_left qrel_el_right.

  Example qrel_class (x y : X) : qrel (class_of E x) (class_of E y) = qrel_el x y := idpath.

  Lemma qrel_refl (a : X / E) : qrel a a.
  Proof.
    revert a. srapply Quotient_ind_hprop. intro x. exact (tr (inr (po_refl R x))).
  Qed.

  Lemma qrel_trans (a b c : X / E) : qrel a b -> qrel b c -> qrel a c.
  Proof.
    revert a b c. srapply Quotient_ind3_hprop. intros x y z p q.
    revert p. refine (Trunc_rec _). intros [ix | r].
    - exact (tr (inl ix)).
    - revert q. refine (Trunc_rec _). intros [iy | s].
      + exact (tr (inl (downward_closed_below R I HI r iy))).
      + exact (tr (inr (po_trans R r s))).
  Qed.

  Lemma qrel_antisymm (a b : X / E) : qrel a b -> qrel b a -> a = b.
  Proof.
    revert a b. srapply Quotient_ind2_hprop. intros x y p q.
    apply qglue. apply (snd (HE x y)).
    revert p. refine (Trunc_rec _). intros [ix | r].
    - revert q. refine (Trunc_rec _). intros [iy | s].
      + exact (tr (inr (ix, iy))).
      + exact (tr (inr (ix, downward_closed_below R I HI s ix))).
    - revert q. refine (Trunc_rec _). intros [iy | s].
      + exact (tr (inr (downward_closed_below R I HI r iy, iy))).
      + exact (tr (inl (po_antisymm R r s))).
  Qed.

  Definition quotient_partial_order : PartialOrder (X / E).
  Proof.
    refine (make_partial_order (fun a b => qrel a b) _ qrel_antisymm _).
    constructor.
    - exact qrel_refl.
    - exact qrel_trans.
  Defined. (* data: its value is computed with *)

  (** * 3. The class map is monotone; the quotient is pointed *)

  Definition class_of_is_monotone_po : is_monotone_po R quotient_partial_order (class_of E) :=
    fun x y r => tr (inr r).

  Lemma quotient_bottom (b : bottom_element R) : bottom_element quotient_partial_order.
  Proof.
    exists (class_of E b.1).
    srapply Quotient_ind_hprop. intro y. exact (tr (inr (b.2 y))).
  Defined. (* data: the bottom element, which lower_set_quotient_collapses reduces *)

  Definition quotient_ppo (b : bottom_element R) : PointedPartialOrder (X / E) :=
    pointed_from_bottom_element quotient_partial_order (quotient_bottom b).

End QuotientOrder.

(** * 4. The canonical quotient *)

Section LowerSetQuotient.

  Context `{Univalence} {X : Type} (R : PartialOrder X) (I : hsubtype X)
    (HI : IsDownwardClosed R I).

  Definition lower_set_quotient_partial_order : PartialOrder (X / lower_set_rel I) :=
    quotient_partial_order R I HI (lower_set_rel I) (fun x y => (idmap, idmap)).

  Definition lower_set_quotient_ppo (b : bottom_element R)
    : PointedPartialOrder (X / lower_set_rel I) :=
    quotient_ppo R I HI (lower_set_rel I) (fun x y => (idmap, idmap)) b.

  (** Every element of [I] becomes the least element. *)
  Example lower_set_quotient_collapses (x : X) (ix : I x) (b : bottom_element R)
    : class_of (lower_set_rel I) x = ppo_bottom (lower_set_quotient_ppo b) :=
    po_antisymm lower_set_quotient_partial_order
      (x := class_of (lower_set_rel I) x) (y := ppo_bottom (lower_set_quotient_ppo b))
      (tr (inl ix)) (ppo_is_bottom (lower_set_quotient_ppo b) _).

End LowerSetQuotient.
