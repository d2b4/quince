(** Lifting a partial order: adding a new least element.  The lift is
    a pointed partial order, is functorial in strict monotone maps, and
    carries a comonad structure on pointed partial orders through the
    counit (collapse the new bottom onto the old one) and the
    duplication.

    Translated from UniMath.OrderTheory.Posets.LiftPoset
    (Niels van der Weide) into the Coq-HoTT foundation.

    Contents:
    1. The order on the lift [lift_partial_order], [lift_ppo]
    2. Functoriality [lift_map_is_strict_monotone]
    3. The comonad structure: counit and duplication

    Layer: OrderTheory.

    Provenance: UniMath; module UniMath.OrderTheory.Posets.LiftPoset; commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 169 upstream lines; mechanical.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.OrderTheory Require Import PartialOrder MonotoneMaps PointedPartialOrder.

(** * 1. The order on the lift *)

Definition lift_rel {X : Type} (R : X -> X -> Type) : X + Unit -> X + Unit -> Type :=
  fun a b =>
    match a, b with
    | inl x, inl y => R x y
    | inl _, inr _ => Empty
    | inr _, _ => Unit
    end.

Section Lift.

  Context {X : Type} (R : PartialOrder X).

  Definition lift_partial_order : PartialOrder (X + Unit).
  Proof.
    refine (make_partial_order (lift_rel R) _ _ _).
    - constructor.
      + intros [x | []]; cbn.
        * exact (po_refl R x).
        * exact tt.
      + intros [x | []] [y | []] [z | []] p q; cbn in *; try exact tt;
          try destruct p; try destruct q.
        exact (po_trans R p q).
    - intros [x | []] [y | []] p q; cbn in *; try destruct p; try destruct q.
      + exact (ap inl (po_antisymm R p q)).
      + reflexivity.
    - intros [x | []] [y | []]; exact _.
  Defined. (* data: its value is computed with *)

  Definition lift_ppo : PointedPartialOrder (X + Unit) :=
    Build_PointedPartialOrder lift_partial_order (inr tt) (fun _ => tt).

End Lift.

(** * 2. Functoriality *)

Lemma lift_map_is_strict_monotone {X Y : Type} {RX : PartialOrder X} {RY : PartialOrder Y}
    {f : X -> Y} (Hf : is_monotone_po RX RY f)
  : is_strict_monotone (lift_ppo RX) (lift_ppo RY) (functor_sum f idmap).
Proof.
  split.
  - intros [x | []] [y | []] p; cbn in *; try exact tt; try destruct p.
    exact (Hf x y p).
  - reflexivity.
Qed.

(** * 3. The comonad structure *)

Section Comonad.

  Context {X : Type} (R : PointedPartialOrder X).

  (** The counit sends the new bottom to the old one. *)
  Definition lift_counit : X + Unit -> X :=
    fun a => match a with inl x => x | inr _ => ppo_bottom R end.

  Lemma lift_counit_is_strict_monotone : is_strict_monotone (lift_ppo R) R lift_counit.
  Proof.
    split.
    - intros [x | []] [y | []] p; cbn in *; try destruct p.
      + exact p.
      + exact (ppo_is_bottom R y).
      + exact (po_refl R _).
    - reflexivity.
  Qed.

  Definition lift_dupl : X + Unit -> (X + Unit) + Unit :=
    fun a => match a with inl x => inl (inl x) | inr _ => inr tt end.

  Lemma lift_dupl_is_strict_monotone
    : is_strict_monotone (lift_ppo R) (lift_ppo (lift_ppo R)) lift_dupl.
  Proof.
    split.
    - intros [x | []] [y | []] p; cbn in *; try destruct p; try exact tt. exact p.
    - reflexivity.
  Qed.

End Comonad.
