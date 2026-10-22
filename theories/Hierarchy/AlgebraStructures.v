(** Structure records for the algebra and ordered-algebra predicates: a
    carrier with coercion, its operations, and the predicate, as
    docs/standards/hierarchy.md prescribes. The monoid-like records
    carry their operation as a field, since their predicates take it as
    an explicit argument; the ring-like records carry operation
    instances. The records add no field the classes lack.

    Mechanical from the predicates of this directory; no upstream. The
    axiomatic reals of Reals/Axioms are an [ArchimedeanField]; that
    record value lives above this layer.

    Contents:
    1. Semigroups to abelian groups: [SemiGroup],
       [CommutativeSemiGroup], [Monoid], [CommutativeMonoid], [Group],
       [AbGroup]
    2. Semirings to decidable fields: [SemiRing], [Ring],
       [CommutativeRing], [IntegralDomain], [Field], [DecField]
    3. Ordered algebra: [OrderedRing], [StrictOrderedRing],
       [OrderedField], [ArchimedeanField]
    4. Examples: the two-element structures

    Layer: Hierarchy.
    Dependencies: Operations, Notations, Orders, Apartness, Monoid,
    Ring, Field, OrderedRing, HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Orders Apartness
  Monoid Ring Field OrderedRing.
Local Open Scope hierarchy_scope.

(** * 1. Semigroups to abelian groups *)

Record SemiGroup := {
  semigroup_carrier :> Type ;
  semigroup_op : semigroup_carrier -> semigroup_carrier -> semigroup_carrier ;
  semigroup_is_semigroup :: IsSemiGroup semigroup_op }.

Record CommutativeSemiGroup := {
  comsg_carrier :> Type ;
  comsg_op : comsg_carrier -> comsg_carrier -> comsg_carrier ;
  comsg_is_commutative_semigroup :: IsCommutativeSemiGroup comsg_op }.

Record Monoid := {
  monoid_carrier :> Type ;
  monoid_op : monoid_carrier -> monoid_carrier -> monoid_carrier ;
  monoid_unit : monoid_carrier ;
  monoid_is_monoid :: IsMonoid monoid_op monoid_unit }.

Record CommutativeMonoid := {
  commonoid_carrier :> Type ;
  commonoid_op : commonoid_carrier -> commonoid_carrier -> commonoid_carrier ;
  commonoid_unit : commonoid_carrier ;
  commonoid_is_commutative_monoid :: IsCommutativeMonoid commonoid_op commonoid_unit }.

Record Group := {
  group_carrier :> Type ;
  group_op : group_carrier -> group_carrier -> group_carrier ;
  group_unit : group_carrier ;
  group_inv : group_carrier -> group_carrier ;
  group_is_group :: IsGroup group_op group_unit group_inv }.

Record AbGroup := {
  abgroup_carrier :> Type ;
  abgroup_op : abgroup_carrier -> abgroup_carrier -> abgroup_carrier ;
  abgroup_unit : abgroup_carrier ;
  abgroup_inv : abgroup_carrier -> abgroup_carrier ;
  abgroup_is_abgroup :: IsAbGroup abgroup_op abgroup_unit abgroup_inv }.

(** * 2. Semirings to decidable fields *)

Record SemiRing := {
  semiring_carrier :> Type ;
  semiring_plus :: Plus semiring_carrier ;
  semiring_mult :: Mult semiring_carrier ;
  semiring_zero :: Zero semiring_carrier ;
  semiring_one :: One semiring_carrier ;
  semiring_is_semiring :: IsSemiRing semiring_carrier }.

Record Ring := {
  ring_carrier :> Type ;
  ring_plus :: Plus ring_carrier ;
  ring_mult :: Mult ring_carrier ;
  ring_zero :: Zero ring_carrier ;
  ring_one :: One ring_carrier ;
  ring_neg :: Neg ring_carrier ;
  ring_is_ring :: IsRing ring_carrier }.

Record CommutativeRing := {
  cring_carrier :> Type ;
  cring_plus :: Plus cring_carrier ;
  cring_mult :: Mult cring_carrier ;
  cring_zero :: Zero cring_carrier ;
  cring_one :: One cring_carrier ;
  cring_neg :: Neg cring_carrier ;
  cring_is_commutative_ring :: IsCommutativeRing cring_carrier }.

Record IntegralDomain := {
  intdom_carrier :> Type ;
  intdom_plus :: Plus intdom_carrier ;
  intdom_mult :: Mult intdom_carrier ;
  intdom_zero :: Zero intdom_carrier ;
  intdom_one :: One intdom_carrier ;
  intdom_neg :: Neg intdom_carrier ;
  intdom_is_integral_domain :: IsIntegralDomain intdom_carrier }.

Record Field := {
  field_carrier :> Type ;
  field_plus :: Plus field_carrier ;
  field_mult :: Mult field_carrier ;
  field_zero :: Zero field_carrier ;
  field_one :: One field_carrier ;
  field_neg :: Neg field_carrier ;
  field_apartness :: Apart field_carrier ;
  field_recip :: @Recip field_carrier field_zero field_apartness ;
  field_is_field :: IsField field_carrier }.

Record DecField := {
  decfield_carrier :> Type ;
  decfield_plus :: Plus decfield_carrier ;
  decfield_mult :: Mult decfield_carrier ;
  decfield_zero :: Zero decfield_carrier ;
  decfield_one :: One decfield_carrier ;
  decfield_neg :: Neg decfield_carrier ;
  decfield_inv :: Inv decfield_carrier ;
  decfield_is_decfield :: IsDecField decfield_carrier }.

(** * 3. Ordered algebra *)

Record OrderedRing := {
  ordered_ring_carrier :> Type ;
  ordered_ring_plus :: Plus ordered_ring_carrier ;
  ordered_ring_mult :: Mult ordered_ring_carrier ;
  ordered_ring_zero :: Zero ordered_ring_carrier ;
  ordered_ring_one :: One ordered_ring_carrier ;
  ordered_ring_neg :: Neg ordered_ring_carrier ;
  ordered_ring_le :: Le ordered_ring_carrier ;
  ordered_ring_is_ordered_ring :: IsOrderedRing ordered_ring_carrier }.

Record StrictOrderedRing := {
  strict_ordered_ring_carrier :> Type ;
  strict_ordered_ring_plus :: Plus strict_ordered_ring_carrier ;
  strict_ordered_ring_mult :: Mult strict_ordered_ring_carrier ;
  strict_ordered_ring_zero :: Zero strict_ordered_ring_carrier ;
  strict_ordered_ring_one :: One strict_ordered_ring_carrier ;
  strict_ordered_ring_neg :: Neg strict_ordered_ring_carrier ;
  strict_ordered_ring_le :: Le strict_ordered_ring_carrier ;
  strict_ordered_ring_lt :: Lt strict_ordered_ring_carrier ;
  strict_ordered_ring_is_strict_ordered_ring
    :: IsStrictOrderedRing strict_ordered_ring_carrier }.

Record OrderedField := {
  ordered_field_carrier :> Type ;
  ordered_field_plus :: Plus ordered_field_carrier ;
  ordered_field_mult :: Mult ordered_field_carrier ;
  ordered_field_zero :: Zero ordered_field_carrier ;
  ordered_field_one :: One ordered_field_carrier ;
  ordered_field_neg :: Neg ordered_field_carrier ;
  ordered_field_inv :: Inv ordered_field_carrier ;
  ordered_field_le :: Le ordered_field_carrier ;
  ordered_field_lt :: Lt ordered_field_carrier ;
  ordered_field_is_ordered_field :: IsOrderedField ordered_field_carrier }.

Record ArchimedeanField := {
  archimedean_field_carrier :> Type ;
  archimedean_field_plus :: Plus archimedean_field_carrier ;
  archimedean_field_mult :: Mult archimedean_field_carrier ;
  archimedean_field_zero :: Zero archimedean_field_carrier ;
  archimedean_field_one :: One archimedean_field_carrier ;
  archimedean_field_neg :: Neg archimedean_field_carrier ;
  archimedean_field_inv :: Inv archimedean_field_carrier ;
  archimedean_field_le :: Le archimedean_field_carrier ;
  archimedean_field_lt :: Lt archimedean_field_carrier ;
  archimedean_field_is_archimedean_field
    :: IsArchimedeanField archimedean_field_carrier }.

(** * 4. Examples: the two-element structures *)

Definition bool_xor_group : AbGroup := Build_AbGroup Bool xorb false idmap isabgroup_xorb.

Example bool_xor_group_op : abgroup_op bool_xor_group true true = false := idpath.

Definition bool_commutative_ring : CommutativeRing
  := Build_CommutativeRing Bool plus_bool_xor mult_bool_and' zero_bool one_bool neg_bool
       iscommutativering_bool.

Example bool_commutative_ring_mult : (true : bool_commutative_ring) * true = true
  := idpath.

Definition bool_decfield : DecField
  := Build_DecField Bool plus_bool_xor mult_bool_and' zero_bool one_bool neg_bool inv_bool
       isdecfield_bool.

Example bool_decfield_inv : / (true : bool_decfield) = true := idpath.
