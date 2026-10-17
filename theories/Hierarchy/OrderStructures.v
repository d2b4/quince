(** Structure records for the order and lattice predicates: a carrier
    with coercion, its operation instances, and the predicate, as
    docs/standards/hierarchy.md prescribes. A theorem about all lattices
    takes [IsLattice A]; a construction that returns a lattice, or a
    type of lattices, uses [Lattice]. The records add no field the
    classes lack.

    Mechanical from the predicates of this directory; no upstream.

    Contents:
    1. Orders: [Preorder], [Poset], [TotalOrder], [StrictOrder],
       [Apartness], [TightApartness]
    2. Lattices: [MeetSemiLattice], [JoinSemiLattice], [Lattice],
       [BoundedLattice], [DistributiveLattice], [BooleanAlgebra],
       [HeytingAlgebra]
    3. Examples: the unit orders, the Boolean lattices

    Layer: Hierarchy.
    Dependencies: Operations, Notations, Orders, Apartness, Lattice,
    BoundedLattice, DistributiveLattice, BooleanAlgebra, Heyting, HoTT
    Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Orders Apartness
  Lattice BoundedLattice DistributiveLattice BooleanAlgebra Heyting.
Local Open Scope hierarchy_scope.

(** * 1. Orders *)

Record Preorder := {
  preorder_carrier :> Type ;
  preorder_order :: Le preorder_carrier ;
  preorder_is_preorder :: IsPreOrder preorder_carrier }.

Record Poset := {
  poset_carrier :> Type ;
  poset_order :: Le poset_carrier ;
  poset_is_partial_order :: IsPartialOrder poset_carrier }.

Record TotalOrder := {
  total_order_carrier :> Type ;
  total_order_order :: Le total_order_carrier ;
  total_order_is_total_order :: IsTotalOrder total_order_carrier }.

Record StrictOrder := {
  strict_order_carrier :> Type ;
  strict_order_order :: Lt strict_order_carrier ;
  strict_order_is_strict_order :: IsStrictOrder strict_order_carrier }.

Record Apartness := {
  apartness_carrier :> Type ;
  apartness_apart :: Apart apartness_carrier ;
  apartness_is_apart :: IsApart apartness_carrier }.

Record TightApartness := {
  tight_apartness_carrier :> Type ;
  tight_apartness_apart :: Apart tight_apartness_carrier ;
  tight_apartness_is_tight_apart :: IsTightApart tight_apartness_carrier }.

(** * 2. Lattices *)

Record MeetSemiLattice := {
  meet_semilattice_carrier :> Type ;
  meet_semilattice_meet :: Meet meet_semilattice_carrier ;
  meet_semilattice_is_meet_semilattice :: IsMeetSemiLattice meet_semilattice_carrier }.

Record JoinSemiLattice := {
  join_semilattice_carrier :> Type ;
  join_semilattice_join :: Join join_semilattice_carrier ;
  join_semilattice_is_join_semilattice :: IsJoinSemiLattice join_semilattice_carrier }.

Record Lattice := {
  lattice_carrier :> Type ;
  lattice_meet :: Meet lattice_carrier ;
  lattice_join :: Join lattice_carrier ;
  lattice_is_lattice :: IsLattice lattice_carrier }.

Record BoundedLattice := {
  bounded_lattice_carrier :> Type ;
  bounded_lattice_meet :: Meet bounded_lattice_carrier ;
  bounded_lattice_join :: Join bounded_lattice_carrier ;
  bounded_lattice_top :: Top bounded_lattice_carrier ;
  bounded_lattice_bot :: Bot bounded_lattice_carrier ;
  bounded_lattice_is_bounded_lattice :: IsBoundedLattice bounded_lattice_carrier }.

Record DistributiveLattice := {
  distributive_lattice_carrier :> Type ;
  distributive_lattice_meet :: Meet distributive_lattice_carrier ;
  distributive_lattice_join :: Join distributive_lattice_carrier ;
  distributive_lattice_is_distributive_lattice
    :: IsDistributiveLattice distributive_lattice_carrier }.

Record BooleanAlgebra := {
  boolean_algebra_carrier :> Type ;
  boolean_algebra_meet :: Meet boolean_algebra_carrier ;
  boolean_algebra_join :: Join boolean_algebra_carrier ;
  boolean_algebra_top :: Top boolean_algebra_carrier ;
  boolean_algebra_bot :: Bot boolean_algebra_carrier ;
  boolean_algebra_is_boolean_algebra :: IsBooleanAlgebra boolean_algebra_carrier }.

Record HeytingAlgebra := {
  heyting_algebra_carrier :> Type ;
  heyting_algebra_meet :: Meet heyting_algebra_carrier ;
  heyting_algebra_join :: Join heyting_algebra_carrier ;
  heyting_algebra_top :: Top heyting_algebra_carrier ;
  heyting_algebra_bot :: Bot heyting_algebra_carrier ;
  heyting_algebra_is_heyting_algebra :: IsHeytingAlgebra heyting_algebra_carrier }.

(** * 3. Examples *)

Definition unit_poset : Poset := Build_Poset Unit le_unit ispartialorder_unit.

Example unit_poset_le : (tt : unit_poset) ≤ tt := tt.

Definition unit_total_order : TotalOrder
  := Build_TotalOrder Unit le_unit istotalorder_unit.

Definition bool_lattice : Lattice := Build_Lattice Bool _ _ _.

Example bool_lattice_meet : (true : bool_lattice) ⊓ false = false := idpath.

Definition bool_boolean_algebra : BooleanAlgebra
  := Build_BooleanAlgebra Bool _ _ _ _ _.

Example bool_boolean_algebra_top : ⊤ = (true : bool_boolean_algebra) := idpath.

Definition bool_heyting_algebra : HeytingAlgebra
  := Build_HeytingAlgebra Bool _ _ _ _ _.

Definition bool_tight_apartness `{Funext} : TightApartness
  := Build_TightApartness Bool apart_decidable istightapart_bool.
