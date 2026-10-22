(** A fixture file of the standards tests.
    Layer: Numbers. Dependencies: none.
    License: MIT (this repository's LICENSE). *)
Class Packed := { packed_carrier : Type ; packed_op : packed_carrier -> packed_carrier }.
Record Laws := { laws_carrier :> Type ; laws_op : laws_carrier -> laws_carrier ;
  laws_idem : forall x, laws_op (laws_op x) = laws_op x }.
Record Bundled := { bundled_carrier :> Type@{u} ; bundled_op : bundled_carrier -> bundled_carrier ;
  bundled_is :: IsIdem bundled_carrier bundled_op ; bundled_eq :: (forall x, x = x) }.
Record Family (X : Type) := { family_index : Type ; family_map : family_index -> X ;
  family_ok : forall i, is_ok (family_map i) ; family_dep : forall i j, i <> j -> family_index }.
(* Record Hidden := { hidden_carrier : Type ; hidden_law : hidden_carrier = hidden_carrier }. *)
Record Listed := { listed_carrier : Set ; listed_law : forall x : listed_carrier, x = x }.
Record Params (A : Type) := { params_op : A -> A ; params_law : forall x, params_op x = x }.
