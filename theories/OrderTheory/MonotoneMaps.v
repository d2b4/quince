(** Monotone maps between partial orders: the predicate, the record of
    monotone maps and its set-ness, equality of two orders on the same
    type through monotone identities, and the standard examples:
    identity, composition, projections and pairing for products,
    equalizers and dependent products.

    Translated from UniMath.OrderTheory.Posets.MonotoneFunctions
    (Niels van der Weide), sections 1 to 3, into the Coq-HoTT
    foundation.  Section 4 (the order on monotone maps) is in
    MonotoneMapOrder.v.  Equality of orders needs univalence for the
    path between propositions.

    Contents:
    1. Monotone maps [is_monotone_po], [MonotoneMap]
    2. Equality of partial orders via monotone identities
    3. Examples of monotone maps

    Layer: OrderTheory.
    Dependencies: PartialOrder, HoTT Basics, Types, Universes.HSet.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Universes.HSet.
From Quince.OrderTheory Require Import PartialOrder.

(** * 1. Monotone maps *)

Definition is_monotone_po {X Y : Type} (RX : PartialOrder X) (RY : PartialOrder Y)
    (f : X -> Y) : Type :=
  forall x y, RX x y -> RY (f x) (f y).

Global Instance ishprop_is_monotone_po `{Funext} {X Y : Type}
    (RX : PartialOrder X) (RY : PartialOrder Y) (f : X -> Y)
  : IsHProp (is_monotone_po RX RY f).
Proof.
  unfold is_monotone_po. exact _.
Qed.

Record MonotoneMap {X Y : Type} (RX : PartialOrder X) (RY : PartialOrder Y) := {
  monotone_map_fun :> X -> Y ;
  monotone_map_monotone : is_monotone_po RX RY monotone_map_fun
}.

Arguments monotone_map_fun {X Y RX RY} _ _.
Arguments monotone_map_monotone {X Y RX RY} _.
Arguments Build_MonotoneMap {X Y RX RY} _ _.

Definition issig_monotone_map {X Y : Type} (RX : PartialOrder X) (RY : PartialOrder Y)
  : { f : X -> Y & is_monotone_po RX RY f } <~> MonotoneMap RX RY := ltac:(issig).

Section MonotoneMapFacts.

  Context `{Funext} {X Y : Type} {RX : PartialOrder X} {RY : PartialOrder Y}.

  Lemma path_monotone_map {f g : MonotoneMap RX RY} (p : forall x, f x = g x) : f = g.
  Proof.
    destruct f as [f Hf], g as [g Hg].
    assert (e : f = g) by (apply path_forall; exact p).
    destruct e. apply ap. apply path_ishprop.
  Qed.

  Global Instance ishset_monotone_map : IsHSet (MonotoneMap RX RY).
  Proof.
    pose proof (ishset_partial_order RY).
    exact (istrunc_equiv_istrunc _ (issig_monotone_map RX RY)).
  Qed.

End MonotoneMapFacts.

(** * 2. Equality of partial orders via monotone identities *)

(** A preorder structure on a mere relation is a proposition. *)
Definition issig_preorder {X : Type} (R : Relation X)
  : { _ : Reflexive R & Transitive R } <~> PreOrder R := ltac:(issig).

Global Instance ishprop_preorder `{Funext} {X : Type} (R : Relation X)
    `{forall x y, IsHProp (R x y)}
  : IsHProp (PreOrder R).
Proof.
  refine (istrunc_equiv_istrunc _ (issig_preorder R)).
  napply istrunc_sigma.
  - unfold Reflexive. exact _.
  - intro. unfold Transitive. exact _.
Qed.

Lemma path_partial_order `{Univalence} {X : Type} {R R' : PartialOrder X}
    (p : is_monotone_po R R' idmap) (q : is_monotone_po R' R idmap)
  : R = R'.
Proof.
  pose proof (ishset_partial_order R).
  destruct R as [R pre anti mere], R' as [R' pre' anti' mere'].
  assert (e : R = R').
  { apply path_forall; intro x; apply path_forall; intro y.
    apply path_universe_uncurried. exact (equiv_iff_hprop (p x y) (q x y)). }
  destruct e.
  assert (e1 : pre = pre') by apply path_ishprop. destruct e1.
  assert (e2 : anti = anti') by apply path_ishprop. destruct e2.
  assert (e3 : mere = mere') by apply path_ishprop. destruct e3.
  reflexivity.
Qed.

(** * 3. Examples of monotone maps *)

Section Examples.

  Context `{Funext}.

  Definition id_is_monotone_po {X : Type} (R : PartialOrder X) : is_monotone_po R R idmap :=
    fun x y p => p.

  Definition id_monotone_map {X : Type} (R : PartialOrder X) : MonotoneMap R R :=
    Build_MonotoneMap idmap (id_is_monotone_po R).

  Definition comp_is_monotone_po {X Y Z : Type}
      {RX : PartialOrder X} {RY : PartialOrder Y} {RZ : PartialOrder Z}
      {f : X -> Y} {g : Y -> Z}
      (Hf : is_monotone_po RX RY f) (Hg : is_monotone_po RY RZ g)
    : is_monotone_po RX RZ (g o f) :=
    fun x y p => Hg _ _ (Hf _ _ p).

  Definition comp_monotone_map {X Y Z : Type}
      {RX : PartialOrder X} {RY : PartialOrder Y} {RZ : PartialOrder Z}
      (f : MonotoneMap RX RY) (g : MonotoneMap RY RZ)
    : MonotoneMap RX RZ :=
    Build_MonotoneMap (g o f)
      (comp_is_monotone_po (monotone_map_monotone f) (monotone_map_monotone g)).

  Definition fst_is_monotone_po {X Y : Type} (RX : PartialOrder X) (RY : PartialOrder Y)
    : is_monotone_po (prod_partial_order RX RY) RX fst :=
    fun a b p => fst p.

  Definition fst_monotone_map {X Y : Type} (RX : PartialOrder X) (RY : PartialOrder Y)
    : MonotoneMap (prod_partial_order RX RY) RX :=
    Build_MonotoneMap fst (fst_is_monotone_po RX RY).

  Definition snd_is_monotone_po {X Y : Type} (RX : PartialOrder X) (RY : PartialOrder Y)
    : is_monotone_po (prod_partial_order RX RY) RY snd :=
    fun a b p => snd p.

  Definition snd_monotone_map {X Y : Type} (RX : PartialOrder X) (RY : PartialOrder Y)
    : MonotoneMap (prod_partial_order RX RY) RY :=
    Build_MonotoneMap snd (snd_is_monotone_po RX RY).

  Definition pair_is_monotone_po {W X Y : Type}
      {RW : PartialOrder W} {RX : PartialOrder X} {RY : PartialOrder Y}
      {f : W -> X} {g : W -> Y}
      (Hf : is_monotone_po RW RX f) (Hg : is_monotone_po RW RY g)
    : is_monotone_po RW (prod_partial_order RX RY) (fun w => (f w, g w)) :=
    fun w w' p => (Hf _ _ p, Hg _ _ p).

  Definition pair_monotone_map {W X Y : Type}
      {RW : PartialOrder W} {RX : PartialOrder X} {RY : PartialOrder Y}
      (f : MonotoneMap RW RX) (g : MonotoneMap RW RY)
    : MonotoneMap RW (prod_partial_order RX RY) :=
    Build_MonotoneMap (fun w => (f w, g w))
      (pair_is_monotone_po (monotone_map_monotone f) (monotone_map_monotone g)).

  Definition equalizer_pr1_is_monotone_po {X Y : Type} (RX : PartialOrder X) `{IsHSet Y}
      (f g : X -> Y)
    : is_monotone_po (equalizer_partial_order RX f g) RX pr1 :=
    fun a b p => p.

  Definition equalizer_pr1_monotone_map {X Y : Type} (RX : PartialOrder X) `{IsHSet Y}
      (f g : X -> Y)
    : MonotoneMap (equalizer_partial_order RX f g) RX :=
    Build_MonotoneMap pr1 (equalizer_pr1_is_monotone_po RX f g).

  Definition equalizer_map_is_monotone_po {X Y W : Type} (RX : PartialOrder X) `{IsHSet Y}
      (f g : X -> Y) (RW : PartialOrder W) {h : W -> X}
      (Hh : is_monotone_po RW RX h) (e : forall w, f (h w) = g (h w))
    : is_monotone_po RW (equalizer_partial_order RX f g) (fun w => (h w; e w)) :=
    fun w w' p => Hh _ _ p.

  Definition depfun_pr_is_monotone_po {I : Type} {Y : I -> Type}
      (RY : forall i, PartialOrder (Y i)) (i : I)
    : is_monotone_po (depfun_partial_order RY) (RY i) (fun f => f i) :=
    fun f g p => p i.

  Definition depfun_pair_is_monotone_po {W I : Type} {Y : I -> Type}
      {RW : PartialOrder W} {RY : forall i, PartialOrder (Y i)}
      (fs : forall i, W -> Y i) (Hfs : forall i, is_monotone_po RW (RY i) (fs i))
    : is_monotone_po RW (depfun_partial_order RY) (fun w i => fs i w) :=
    fun w w' p i => Hfs i _ _ p.

End Examples.
