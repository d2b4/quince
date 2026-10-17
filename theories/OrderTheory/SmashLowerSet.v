(** The lower set of the smash product of two pointed partial orders:
    the pairs with a bottom coordinate.  It is downward closed, so the
    quotient of the product collapsing it is a pointed partial order,
    the smash product.

    Translated from UniMath.OrderTheory.Posets.QuotientPoset
    (Niels van der Weide), section 3, into the Coq-HoTT foundation.
    Kept apart from QuotientPartialOrder.v for the file-size budget;
    the smash product itself is the quotient, which upstream does not
    name.

    Contents:
    1. The smash lower set [smash_set] and its downward closure
    2. The smash product [smash_ppo]

    Layer: OrderTheory.
    Dependencies: Preorders, PartialOrder, MonotoneMaps,
    PointedPartialOrder, QuotientPartialOrder, HoTT Basics, Types,
    Truncations, Colimits.Quotient.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient.
From Quince.OrderTheory Require Import
  Preorders PartialOrder MonotoneMaps PointedPartialOrder QuotientPartialOrder.

Section Smash.

  Context `{Univalence} {X Y : Type} (RX : PointedPartialOrder X) (RY : PointedPartialOrder Y).

  (** * 1. The smash lower set *)

  Definition smash_set : hsubtype (X * Y) :=
    fun xy => hor (fst xy = ppo_bottom RX) (snd xy = ppo_bottom RY).

  Lemma smash_set_is_downward_closed : IsDownwardClosed (prod_ppo RX RY) smash_set.
  Proof.
    intros [[x2 y2] s] [x1 y1] [p1 p2]. cbn in *.
    revert s. refine (Trunc_rec _). intros [q | q].
    - apply tr. left.
      exact (po_antisymm RX (transport (fun z => RX x1 z) q p1) (ppo_is_bottom RX x1)).
    - apply tr. right.
      exact (po_antisymm RY (transport (fun z => RY y1 z) q p2) (ppo_is_bottom RY y1)).
  Qed.

  (** * 2. The smash product *)

  Definition smash_ppo : PointedPartialOrder ((X * Y) / lower_set_rel smash_set) :=
    lower_set_quotient_ppo (prod_ppo RX RY) smash_set smash_set_is_downward_closed
      (ppo_bottom_element (prod_ppo RX RY)).

  Example smash_bottom_left (y : Y)
    : class_of (lower_set_rel smash_set) (ppo_bottom RX, y) = ppo_bottom smash_ppo :=
    lower_set_quotient_collapses (prod_ppo RX RY) smash_set smash_set_is_downward_closed
      (ppo_bottom RX, y) (tr (inl idpath)) _.

End Smash.
