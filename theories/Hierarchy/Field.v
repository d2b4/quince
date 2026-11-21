(** Fields and decidable fields as property classes over the ring
    operations: a field over [Apart] and the reciprocal [Recip] of an
    element apart from zero, a decidable field over the total inverse
    [Inv].

    Re-proved from Coq-HoTT Classes.interfaces.abstract_algebra (the
    upper_classes section: IsField, IsDecField) onto the Quince tower.
    Differences: a field's inverse is [Recip], upstream's reciprocal
    curried over the apartness proof rather than defined on the subtype
    of elements apart from zero (since 2026-10-21; before, the total
    [Inv], which the Dedekind cuts lack without excluded middle); a
    decidable field passes to a field through [recip_of_inv]; the
    strong extensionality of addition and multiplication is that of an
    apartness ring ([IsApartRing], a parent since 2026-10-18, when the
    two fields stated here directly moved there). A decidable field has
    / 0 = 0, as upstream, which is the convention of the axiomatic
    reals.

    Contents:
    1. Fields [IsField]
    2. Decidable fields [IsDecField]
    3. A decidable field with decidable paths is a field under the
       apartness x <> y, and an integral domain
    4. The two-element field

    Layer: Hierarchy.

    Provenance: Coq-HoTT; module HoTT.Classes.interfaces.abstract_algebra;
    commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 463 upstream lines;
    reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Apartness Monoid Ring ApartRing.
Local Open Scope hierarchy_scope.

(** * 1. Fields *)

Class IsField (A : Type)
  `{Plus A, Mult A, Zero A, One A, Neg A, Apart A} `{!Recip A} := {
  field_cring :: IsCommutativeRing A ;
  field_apartring :: IsApartRing A ;
  field_nontrivial : (1 : A) ≶ 0 ;
  field_mult_recip : forall (x : A) (a : x ≶ 0), x * recip x a = 1 }.

Global Instance ishprop_isfield `{Funext} {A : Type}
  `{Plus A, Mult A, Zero A, One A, Neg A, Apart A} `{!Recip A}
  : IsHProp (IsField A).
Proof.
  apply hprop_allpath. intros [r a n i] [r' a' n' i'].
  destruct (path_ishprop r r'), (path_ishprop a a'),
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

(** The reciprocal of a total inverse forgets the apartness proof. A
    named definition, not an instance: [Inv] and [Recip] together would
    give two inverses to every decidable field. *)
Definition recip_of_inv {A : Type} `{Zero A, Apart A, Inv A} : Recip A := fun x _ => / x.

Example recip_of_inv_bool
  : @recip Bool false (fun x y => x <> y) (@recip_of_inv Bool false _ idmap) true
      (fun e => false_ne_true e^) = true
  := idpath.

Section DecidableField.

  Context `{Funext} {A : Type}
    `{Plus A, Mult A, Zero A, One A, Neg A, Inv A}
    `{!IsDecField A} `{DecidablePaths A}.

  (** A product is zero only if a factor is: multiply by the inverse
      of a nonzero factor. The sum says which; Field.v's integral
      domain needs only its truncation. *)
  Lemma decfield_zero_product_dec (x y : A) (p : x * y = 0) : (x = 0) + (y = 0).
  Proof.
    destruct (dec (x = 0)) as [e | ne]; [exact (inl e) | right].
    refine ((monoid_unit_l (op := mult) (unit := one) y)^ @ _).
    refine (ap (fun w => w * y) (cring_mult_comm (/ x) x @ decfield_mult_inv x ne)^ @ _).
    exact ((sg_assoc (op := mult) _ _ _)^ @ ap (mult (/ x)) p @ ring_mult_0_r (/ x)).
  Defined. (* computes: decfield_square_one_bool (DecField) reduces through the decision *)

  Lemma decfield_zero_product (x y : A) (p : x * y = 0) : merely ((x = 0) + (y = 0)).
  Proof. exact (tr (decfield_zero_product_dec x y p)). Qed.

  Definition isintegraldomain_isdecfield : IsIntegralDomain A
    := Build_IsIntegralDomain A _ _ _ _ _ _ decfield_nontrivial decfield_zero_product.

  Definition isfield_isdecfield : @IsField A _ _ _ _ _ apart_decidable recip_of_inv.
  Proof.
    constructor.
    - exact _.
    - exact isapartring_decidable.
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
      apart_decidable (@recip_of_inv Bool zero_bool apart_decidable inv_bool)
  := @isfield_isdecfield _ Bool _ _ _ _ _ _ isdecfield_bool _.

Example bool_field_inv_true : (@inv Bool inv_bool) true = true := idpath.
