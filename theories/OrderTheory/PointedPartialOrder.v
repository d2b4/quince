(** Pointed partial orders: partial orders with a least element, as a
    record; the least element is unique.  Strict monotone maps preserve
    the order and the least element.  Two pointed orders on the same
    type are equal when the identity is monotone both ways.

    Translated from UniMath.OrderTheory.Posets.PointedPosets
    (Niels van der Weide), sections 1 to 5, into the Coq-HoTT
    foundation.  Sections 6 to 8 are in PointedPartialOrderMaps.v.
    Records replace the upstream sigma types; upstream's
    [transportf_bottom_element], a transport lemma for the sigma type,
    is not needed and not ported.

    Contents:
    1. Bottom elements and pointed partial orders [PointedPartialOrder]
    2. The unit, product and Boolean pointed orders
    3. Strict monotone maps [is_strict_monotone], [StrictMonotoneMap]
    4. Equality of pointed partial orders
    5. Examples of strict monotone maps

    Layer: OrderTheory.

    Provenance: UniMath; module UniMath.OrderTheory.Posets.PointedPosets
    (sections 1-5); commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 529
    upstream lines; adapted.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.OrderTheory Require Import PartialOrder MonotoneMaps.

(** * 1. Bottom elements and pointed partial orders *)

Definition bottom_element {X : Type} (R : PartialOrder X) : Type :=
  { x : X & forall y, R x y }.

Lemma path_bottom_element `{Funext} {X : Type} (R : PartialOrder X)
    (b1 b2 : bottom_element R) : b1 = b2.
Proof.
  apply path_sigma_hprop. exact (po_antisymm R (b1.2 b2.1) (b2.2 b1.1)).
Qed.

Global Instance ishprop_bottom_element `{Funext} {X : Type} (R : PartialOrder X)
  : IsHProp (bottom_element R).
Proof.
  apply hprop_allpath. exact (path_bottom_element R).
Qed.

Record PointedPartialOrder (X : Type) := {
  ppo_order :> PartialOrder X ;
  ppo_bottom : X ;
  ppo_is_bottom : forall y, ppo_order ppo_bottom y
}.

Arguments ppo_order {X} _.
Arguments ppo_bottom {X} _.
Arguments ppo_is_bottom {X} _ _.
Arguments Build_PointedPartialOrder {X} _ _ _.

Definition ppo_bottom_element {X : Type} (R : PointedPartialOrder X) : bottom_element R :=
  (ppo_bottom R; ppo_is_bottom R).

Definition pointed_from_bottom_element {X : Type} (R : PartialOrder X) (b : bottom_element R)
  : PointedPartialOrder X :=
  Build_PointedPartialOrder R b.1 b.2.

(** * 2. The unit, product and Boolean pointed orders *)

Definition unit_ppo : PointedPartialOrder Unit :=
  Build_PointedPartialOrder unit_partial_order tt (fun _ => tt).

Definition prod_ppo {X Y : Type} (RX : PointedPartialOrder X) (RY : PointedPartialOrder Y)
  : PointedPartialOrder (X * Y) :=
  Build_PointedPartialOrder (prod_partial_order RX RY) (ppo_bottom RX, ppo_bottom RY)
    (fun y => (ppo_is_bottom RX (fst y), ppo_is_bottom RY (snd y))).

Definition bool_ppo : PointedPartialOrder Bool :=
  Build_PointedPartialOrder bool_partial_order false
    (fun b => match b with true => tt | false => tt end).

(** * 3. Strict monotone maps *)

Definition is_strict_monotone {X Y : Type}
    (RX : PointedPartialOrder X) (RY : PointedPartialOrder Y) (f : X -> Y) : Type :=
  is_monotone_po RX RY f * (f (ppo_bottom RX) = ppo_bottom RY).

Global Instance ishprop_is_strict_monotone `{Funext} {X Y : Type}
    (RX : PointedPartialOrder X) (RY : PointedPartialOrder Y) (f : X -> Y)
  : IsHProp (is_strict_monotone RX RY f).
Proof.
  pose proof (ishset_partial_order RY). unfold is_strict_monotone. exact _.
Qed.

Definition strict_monotone_is_monotone {X Y : Type}
    {RX : PointedPartialOrder X} {RY : PointedPartialOrder Y} {f : X -> Y}
    (Hf : is_strict_monotone RX RY f) : is_monotone_po RX RY f := fst Hf.

Definition strict_monotone_on_bottom {X Y : Type}
    {RX : PointedPartialOrder X} {RY : PointedPartialOrder Y} {f : X -> Y}
    (Hf : is_strict_monotone RX RY f) : f (ppo_bottom RX) = ppo_bottom RY := snd Hf.

Record StrictMonotoneMap {X Y : Type}
    (RX : PointedPartialOrder X) (RY : PointedPartialOrder Y) := {
  smm_fun :> X -> Y ;
  smm_is_strict_monotone : is_strict_monotone RX RY smm_fun
}.

Arguments smm_fun {X Y RX RY} _ _.
Arguments smm_is_strict_monotone {X Y RX RY} _.
Arguments Build_StrictMonotoneMap {X Y RX RY} _ _.

Definition issig_strict_monotone_map {X Y : Type}
    (RX : PointedPartialOrder X) (RY : PointedPartialOrder Y)
  : { f : X -> Y & is_strict_monotone RX RY f } <~> StrictMonotoneMap RX RY := ltac:(issig).

Section StrictMonotoneMapFacts.

  Context `{Funext} {X Y : Type} {RX : PointedPartialOrder X} {RY : PointedPartialOrder Y}.

  Lemma path_strict_monotone_map {f g : StrictMonotoneMap RX RY} (p : forall x, f x = g x)
    : f = g.
  Proof.
    destruct f as [f Hf], g as [g Hg].
    assert (e : f = g) by (apply path_forall; exact p).
    destruct e. apply ap. apply path_ishprop.
  Qed.

  Global Instance ishset_strict_monotone_map : IsHSet (StrictMonotoneMap RX RY).
  Proof.
    pose proof (ishset_partial_order RY).
    exact (istrunc_equiv_istrunc _ (issig_strict_monotone_map RX RY)).
  Qed.

  Definition smm_to_monotone_map (f : StrictMonotoneMap RX RY) : MonotoneMap RX RY :=
    Build_MonotoneMap f (strict_monotone_is_monotone (smm_is_strict_monotone f)).

End StrictMonotoneMapFacts.

(** * 4. Equality of pointed partial orders *)

Lemma path_pointed_partial_order `{Univalence} {X : Type}
    {R R' : PointedPartialOrder X}
    (p : is_monotone_po R R' idmap) (q : is_monotone_po R' R idmap)
  : R = R'.
Proof.
  destruct R as [R b Hb], R' as [R' b' Hb'].
  assert (e : R = R') by exact (path_partial_order p q). destruct e.
  assert (eb : b = b') by exact (po_antisymm R (Hb b') (Hb' b)). destruct eb.
  assert (eH : Hb = Hb') by apply path_ishprop. destruct eH.
  reflexivity.
Qed.

Definition path_pointed_partial_order_strict `{Univalence} {X : Type}
    {R R' : PointedPartialOrder X}
    (p : is_strict_monotone R R' idmap) (q : is_strict_monotone R' R idmap)
  : R = R' :=
  path_pointed_partial_order (fst p) (fst q).

(** * 5. Examples of strict monotone maps *)

Section Examples.

  Definition id_is_strict_monotone {X : Type} (R : PointedPartialOrder X)
    : is_strict_monotone R R idmap :=
    (id_is_monotone_po R, idpath).

  Definition comp_is_strict_monotone {X Y Z : Type}
      {RX : PointedPartialOrder X} {RY : PointedPartialOrder Y} {RZ : PointedPartialOrder Z}
      {f : X -> Y} {g : Y -> Z}
      (Hf : is_strict_monotone RX RY f) (Hg : is_strict_monotone RY RZ g)
    : is_strict_monotone RX RZ (g o f) :=
    (comp_is_monotone_po (fst Hf) (fst Hg), ap g (snd Hf) @ snd Hg).

  Definition fst_is_strict_monotone {X Y : Type}
      (RX : PointedPartialOrder X) (RY : PointedPartialOrder Y)
    : is_strict_monotone (prod_ppo RX RY) RX fst :=
    (fst_is_monotone_po RX RY, idpath).

  Definition snd_is_strict_monotone {X Y : Type}
      (RX : PointedPartialOrder X) (RY : PointedPartialOrder Y)
    : is_strict_monotone (prod_ppo RX RY) RY snd :=
    (snd_is_monotone_po RX RY, idpath).

  Definition pair_is_strict_monotone {W X Y : Type}
      {RW : PointedPartialOrder W} {RX : PointedPartialOrder X} {RY : PointedPartialOrder Y}
      {f : W -> X} {g : W -> Y}
      (Hf : is_strict_monotone RW RX f) (Hg : is_strict_monotone RW RY g)
    : is_strict_monotone RW (prod_ppo RX RY) (fun w => (f w, g w)) :=
    (pair_is_monotone_po (fst Hf) (fst Hg), path_prod' (snd Hf) (snd Hg)).

  Definition const_bottom_is_strict_monotone {X Y : Type}
      (RX : PointedPartialOrder X) (RY : PointedPartialOrder Y)
    : is_strict_monotone RX RY (fun _ => ppo_bottom RY) :=
    (fun x y _ => po_refl RY _, idpath).

End Examples.
