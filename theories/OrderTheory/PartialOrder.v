(** Partial orders on a type, bundled as a record over the hierarchy's
    [IsPartialOrder], with the unit, product, dependent-product,
    equalizer, Boolean and discrete orders.

    Translated from UniMath.OrderTheory.Posets.Basics
    (Niels van der Weide) into the Coq-HoTT foundation.  Upstream
    works with partial orders on sets; here the carrier is any type,
    and being a set follows from the order (as for DCPOs in DCPOs.v).
    The record replaces the upstream sigma type; its laws are the one
    field [po_is_partial_order], refounded on 2026-10-17 from three
    fields that restated them.

    Contents:
    1. The record [PartialOrder], its constructor from the laws, and
       the accessors
    2. The unit order
    3. Products
    4. Dependent products
    5. Equalizers
    6. The Booleans
    7. Discrete orders

    Layer: OrderTheory.

    Provenance: UniMath; module UniMath.OrderTheory.Posets.Basics; commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 203 upstream lines; adapted.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Orders.

(** * 1. The record, its constructor, and accessors *)

Record PartialOrder (X : Type) := {
  po_rel :> X -> X -> Type ;
  po_is_partial_order : @IsPartialOrder X po_rel
}.

Arguments po_rel {X} _ _ _.
Arguments po_is_partial_order {X} _.
Arguments Build_PartialOrder {X} _ _.

(** The constructor the files of this directory use: a preorder in the
    kernel's sense, antisymmetry and mereness. *)
Definition make_partial_order {X : Type} (R : X -> X -> Type)
    (pre : PreOrder R)
    (anti : forall x y, R x y -> R y x -> x = y)
    (mere : forall x y, IsHProp (R x y))
  : PartialOrder X
  := Build_PartialOrder R (ispartialorder_of_laws R pre mere anti).

Section Accessors.

  Context {X : Type} (R : PartialOrder X).

  Global Instance po_preorder : PreOrder R
    := @preorder_le X R (@partial_order_preorder X R (po_is_partial_order R)).

  Global Instance po_mere (x y : X) : IsHProp (R x y)
    := @preorder_mere X R (@partial_order_preorder X R (po_is_partial_order R)) x y.

  Definition po_antisymm {x y : X} (p : R x y) (q : R y x) : x = y
    := @antisymmetry X R (@partial_order_antisymmetric X R (po_is_partial_order R)) x y p q.

  Definition po_refl (x : X) : R x x := reflexivity x.

  Definition po_trans {x y z : X} (p : R x y) (q : R y z) : R x z := transitivity p q.

  (** The carrier of a partial order is a set. *)
  Global Instance ishset_partial_order : IsHSet X
    := @ishset_ispartialorder X R (po_is_partial_order R).

End Accessors.

(** * 2. The unit order *)

Definition unit_partial_order : PartialOrder Unit.
Proof.
  refine (make_partial_order (fun _ _ => Unit) _ _ _).
  - constructor.
    + intro x. exact tt.
    + intros x y z _ _. exact tt.
  - intros x y _ _. apply path_unit.
Defined. (* data: its value is computed with *)

(** * 3. Products *)

Section Product.

  Context {X Y : Type} (RX : PartialOrder X) (RY : PartialOrder Y).

  Definition prod_rel' : X * Y -> X * Y -> Type :=
    fun a b => RX (fst a) (fst b) * RY (snd a) (snd b).

  Definition prod_partial_order : PartialOrder (X * Y).
  Proof.
    refine (make_partial_order prod_rel' _ _ _).
    - constructor.
      + intro a. exact (po_refl RX _, po_refl RY _).
      + intros a b c [p1 p2] [q1 q2]. exact (po_trans RX p1 q1, po_trans RY p2 q2).
    - intros a b [p1 p2] [q1 q2].
      exact (path_prod a b (po_antisymm RX p1 q1) (po_antisymm RY p2 q2)).
  Defined. (* data: its value is computed with *)

  Example prod_partial_order_rel (a b : X * Y)
    : prod_partial_order a b = (RX (fst a) (fst b) * RY (snd a) (snd b))%type := idpath.

End Product.

(** * 4. Dependent products *)

Section DepProduct.

  Context `{Funext} {I : Type} {Y : I -> Type} (RY : forall i, PartialOrder (Y i)).

  Definition depfun_rel' : (forall i, Y i) -> (forall i, Y i) -> Type :=
    fun f g => forall i, RY i (f i) (g i).

  Definition depfun_partial_order : PartialOrder (forall i, Y i).
  Proof.
    refine (make_partial_order depfun_rel' _ _ _).
    - constructor.
      + intros f i. exact (po_refl (RY i) _).
      + intros f g h p q i. exact (po_trans (RY i) (p i) (q i)).
    - intros f g p q. apply path_forall. intro i. exact (po_antisymm (RY i) (p i) (q i)).
  Defined. (* data: its value is computed with *)

End DepProduct.

(** * 5. Equalizers *)

Section Equalizer.

  Context {X Y : Type} (RX : PartialOrder X) `{IsHSet Y} (f g : X -> Y).

  Definition equalizer_partial_order : PartialOrder { x : X & f x = g x }.
  Proof.
    refine (make_partial_order (fun a b => RX a.1 b.1) _ _ _).
    - constructor.
      + intro a. exact (po_refl RX _).
      + intros a b c p q. exact (po_trans RX p q).
    - intros a b p q. apply path_sigma_hprop. exact (po_antisymm RX p q).
  Defined. (* data: its value is computed with *)

End Equalizer.

(** * 6. The Booleans *)

Definition bool_rel (a b : Bool) : Type :=
  match a, b with
  | true, false => Empty
  | _, _ => Unit
  end.

Definition bool_partial_order : PartialOrder Bool.
Proof.
  refine (make_partial_order bool_rel _ _ _).
  - constructor.
    + intros [|]; exact tt.
    + intros [|] [|] [|] p q; cbn in *; try exact tt; try destruct p; destruct q.
  - intros [|] [|] p q; cbn in *; try reflexivity; try destruct p; destruct q.
Defined. (* data: its value is computed with *)

Example bool_false_le_true : bool_partial_order false true := tt.

(** * 7. Discrete orders *)

Definition discrete_partial_order (A : Type) `{IsHSet A} : PartialOrder A.
Proof.
  refine (make_partial_order paths _ _ _).
  - constructor.
    + intro x. exact idpath.
    + intros x y z p q. exact (p @ q).
  - intros x y p _. exact p.
Defined. (* data: its value is computed with *)
