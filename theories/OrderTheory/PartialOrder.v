(** Partial orders on a type: a mere, reflexive, transitive and
    antisymmetric relation, bundled as a record, with the unit,
    product, dependent-product, equalizer, Boolean and discrete orders.

    Translated from UniMath.OrderTheory.Posets.Basics
    (Niels van der Weide) into the Coq-HoTT foundation.  Upstream
    works with partial orders on sets; here the carrier is any type,
    and being a set follows from the order (as for DCPOs in DCPOs.v).
    The record replaces the upstream sigma type.

    Contents:
    1. The record [PartialOrder] and accessors
    2. The unit order
    3. Products
    4. Dependent products
    5. Equalizers
    6. The Booleans
    7. Discrete orders

    Layer: OrderTheory.
    Dependencies: HoTT Basics, Types, Universes.HSet.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Universes.HSet.

(** * 1. The record and accessors *)

Record PartialOrder (X : Type) := {
  po_rel :> X -> X -> Type ;
  po_preorder : PreOrder po_rel ;
  po_antisymm : forall x y, po_rel x y -> po_rel y x -> x = y ;
  po_mere : forall x y, IsHProp (po_rel x y)
}.

Arguments po_rel {X} _ _ _.
Arguments po_preorder {X} _.
Arguments po_antisymm {X} _ {x y} _ _.
Arguments po_mere {X} _ _ _.
Arguments Build_PartialOrder {X} _ _ _ _.

Existing Instances po_preorder po_mere.

Section Accessors.

  Context {X : Type} (R : PartialOrder X).

  Definition po_refl (x : X) : R x x := reflexivity x.

  Definition po_trans {x y z : X} (p : R x y) (q : R y z) : R x z := transitivity p q.

  (** The carrier of a partial order is a set. *)
  Global Instance ishset_partial_order : IsHSet X.
  Proof.
    snapply (ishset_hrel_subpaths (R := fun x y => R x y * R y x)).
    - intro x. exact (po_refl x, po_refl x).
    - exact _.
    - intros x y [p q]. exact (po_antisymm R p q).
  Qed.

End Accessors.

(** * 2. The unit order *)

Definition unit_partial_order : PartialOrder Unit.
Proof.
  refine (Build_PartialOrder (fun _ _ => Unit) _ _ _).
  - constructor.
    + intro x. exact tt.
    + intros x y z _ _. exact tt.
  - intros x y _ _. apply path_unit.
Defined.

(** * 3. Products *)

Section Product.

  Context {X Y : Type} (RX : PartialOrder X) (RY : PartialOrder Y).

  Definition prod_rel' : X * Y -> X * Y -> Type :=
    fun a b => RX (fst a) (fst b) * RY (snd a) (snd b).

  Definition prod_partial_order : PartialOrder (X * Y).
  Proof.
    refine (Build_PartialOrder prod_rel' _ _ _).
    - constructor.
      + intro a. exact (po_refl RX _, po_refl RY _).
      + intros a b c [p1 p2] [q1 q2]. exact (po_trans RX p1 q1, po_trans RY p2 q2).
    - intros a b [p1 p2] [q1 q2].
      exact (path_prod a b (po_antisymm RX p1 q1) (po_antisymm RY p2 q2)).
  Defined.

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
    refine (Build_PartialOrder depfun_rel' _ _ _).
    - constructor.
      + intros f i. exact (po_refl (RY i) _).
      + intros f g h p q i. exact (po_trans (RY i) (p i) (q i)).
    - intros f g p q. apply path_forall. intro i. exact (po_antisymm (RY i) (p i) (q i)).
  Defined.

End DepProduct.

(** * 5. Equalizers *)

Section Equalizer.

  Context {X Y : Type} (RX : PartialOrder X) `{IsHSet Y} (f g : X -> Y).

  Definition equalizer_partial_order : PartialOrder { x : X & f x = g x }.
  Proof.
    refine (Build_PartialOrder (fun a b => RX a.1 b.1) _ _ _).
    - constructor.
      + intro a. exact (po_refl RX _).
      + intros a b c p q. exact (po_trans RX p q).
    - intros a b p q. apply path_sigma_hprop. exact (po_antisymm RX p q).
  Defined.

End Equalizer.

(** * 6. The Booleans *)

Definition bool_rel (a b : Bool) : Type :=
  match a, b with
  | true, false => Empty
  | _, _ => Unit
  end.

Definition bool_partial_order : PartialOrder Bool.
Proof.
  refine (Build_PartialOrder bool_rel _ _ _).
  - constructor.
    + intros [|]; exact tt.
    + intros [|] [|] [|] p q; cbn in *; try exact tt; try destruct p; destruct q.
  - intros [|] [|] p q; cbn in *; try reflexivity; try destruct p; destruct q.
Defined.

Example bool_false_le_true : bool_partial_order false true := tt.

(** * 7. Discrete orders *)

Definition discrete_partial_order (A : Type) `{IsHSet A} : PartialOrder A.
Proof.
  refine (Build_PartialOrder paths _ _ _).
  - constructor.
    + intro x. exact idpath.
    + intros x y z p q. exact (p @ q).
  - intros x y p _. exact p.
Defined.
