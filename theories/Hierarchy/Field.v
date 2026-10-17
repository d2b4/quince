(** Fields and decidable fields as property classes over the ring
    operations, [Apart] and the total inverse [Inv].

    Re-proved from Coq-HoTT Classes.interfaces.abstract_algebra (the
    upper_classes section: IsField, IsDecField) onto the Quince tower.
    Differences: a field's inverse is the total [Inv] of the operation
    classes, constrained only on elements apart from zero, where
    upstream's Recip is defined on the subtype of such elements; the
    strong extensionality of addition and multiplication is stated
    directly rather than through a class. A decidable field has
    / 0 = 0, as upstream, which is the convention of the axiomatic
    reals.

    Contents:
    1. Fields [IsField]
    2. Decidable fields [IsDecField]
    3. A decidable field with decidable paths is a field under the
       apartness x <> y, and an integral domain
    4. The two-element field

    Layer: Hierarchy.
    Dependencies: Operations, Notations, Orders, Apartness, Monoid,
    Ring, HoTT Basics, Types, Truncations.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Apartness Monoid Ring.
Local Open Scope hierarchy_scope.

(** * 1. Fields *)

Class IsField (A : Type)
  `{Plus A, Mult A, Zero A, One A, Neg A, Inv A, Apart A} := {
  field_cring :: IsCommutativeRing A ;
  field_apart :: IsApart A ;
  field_plus_ext : forall x1 y1 x2 y2 : A,
    x1 + y1 ≶ x2 + y2 -> merely ((x1 ≶ x2) + (y1 ≶ y2)) ;
  field_mult_ext : forall x1 y1 x2 y2 : A,
    x1 * y1 ≶ x2 * y2 -> merely ((x1 ≶ x2) + (y1 ≶ y2)) ;
  field_nontrivial : (1 : A) ≶ 0 ;
  field_mult_inv : forall x : A, x ≶ 0 -> x / x = 1 }.

Global Instance ishprop_isfield `{Funext} {A : Type}
  `{Plus A, Mult A, Zero A, One A, Neg A, Inv A, Apart A}
  : IsHProp (IsField A).
Proof.
  apply hprop_allpath. intros [r a pe me n i] [r' a' pe' me' n' i'].
  destruct (path_ishprop r r'), (path_ishprop a a'),
    (path_ishprop pe pe'), (path_ishprop me me'),
    (path_ishprop n n'), (path_ishprop i i').
  reflexivity.
Qed.

(** * 2. Decidable fields *)

Class IsDecField (A : Type)
  `{Plus A, Mult A, Zero A, One A, Neg A, Inv A} := {
  decfield_cring :: IsCommutativeRing A ;
  decfield_nontrivial : (1 : A) <> 0 ;
  decfield_inv_0 : (/ 0 : A) = 0 ;
  decfield_mult_inv : forall x : A, x <> 0 -> x / x = 1 }.

Global Instance ishprop_isdecfield `{Funext} {A : Type}
  `{Plus A, Mult A, Zero A, One A, Neg A, Inv A}
  : IsHProp (IsDecField A).
Proof.
  apply hprop_allpath. intros [r n z i] [r' n' z' i'].
  destruct (path_ishprop r r'), (path_ishprop n n'),
    (path_ishprop z z'), (path_ishprop i i').
  reflexivity.
Qed.

(** * 3. Decidable paths make a decidable field a field *)

Section DecidableField.

  Context `{Funext} {A : Type}
    `{Plus A, Mult A, Zero A, One A, Neg A, Inv A}
    `{!IsDecField A} `{DecidablePaths A}.

  (** A product is zero only if a factor is: multiply by the inverse
      of a nonzero factor. *)
  Lemma decfield_zero_product (x y : A) (p : x * y = 0) : merely ((x = 0) + (y = 0)).
  Proof.
    destruct (dec (x = 0)) as [e | ne].
    - exact (tr (inl e)).
    - apply tr. right.
      refine ((monoid_unit_l (op := mult) (unit := one) y)^ @ _).
      refine (ap (fun w => w * y) (decfield_mult_inv x ne)^ @ _).
      refine (ap (fun w => w * y) (cring_mult_comm x (/ x)) @ _).
      refine ((sg_assoc _ _ _)^ @ _).
      refine (ap (mult (/ x)) p @ _).
      exact (ring_mult_0_r (/ x)).
  Qed.

  Definition isintegraldomain_isdecfield : IsIntegralDomain A
    := Build_IsIntegralDomain A _ _ _ _ _ _ decfield_nontrivial decfield_zero_product.

  (** Strong extensionality of a binary operation follows from
      decidable paths: if both arguments agreed the results would. *)
  Local Lemma decidable_ext (f : A -> A -> A) (x1 y1 x2 y2 : A)
    : f x1 y1 <> f x2 y2 -> merely ((x1 <> x2) + (y1 <> y2)).
  Proof.
    intro ne.
    destruct (dec (x1 = x2)) as [ex | nx].
    - destruct (dec (y1 = y2)) as [ey | ny].
      + destruct ex, ey. elim (ne idpath).
      + exact (tr (inr ny)).
    - exact (tr (inl nx)).
  Qed.

  Definition isfield_isdecfield : @IsField A _ _ _ _ _ _ apart_decidable.
  Proof.
    constructor.
    - exact _.
    - exact isapart_decidable.
    - exact (decidable_ext plus).
    - exact (decidable_ext mult).
    - exact decfield_nontrivial.
    - exact decfield_mult_inv.
  Qed.

End DecidableField.

(** * 4. The two-element field *)

Definition inv_bool : Inv Bool := idmap.

Definition isdecfield_bool
  : @IsDecField Bool plus_bool_xor mult_bool_and' zero_bool one_bool neg_bool inv_bool.
Proof.
  constructor.
  - exact iscommutativering_bool.
  - exact true_ne_false.
  - reflexivity.
  - intros [|] ne.
    + reflexivity.
    + elim (ne idpath).
Qed.

Example isfield_bool `{Funext}
  : @IsField Bool plus_bool_xor mult_bool_and' zero_bool one_bool neg_bool
      inv_bool apart_decidable
  := @isfield_isdecfield _ Bool _ _ _ _ _ _ isdecfield_bool _.

Example bool_field_inv_true : (@inv Bool inv_bool) true = true := idpath.
