(** The rationals as a constructive ordered field. The rationals are an
    ordered field with decidable trichotomy ([isorderedfield_Q]), and
    their apartness is [x <> y] ([apart_Q]); with the minimum and the
    maximum defined by cases on the trichotomy, Hierarchy's
    [isconstructiveorderedfield_decidable] makes them an ordered field
    in the sense of HoTT Book chapter 11, the instance against which
    the Cauchy reals of that chapter are built. The minimum and maximum
    are definitions rather than instances, so that the order of [Q]
    stays its own and is not the one derived from a meet.

    Original. HoTT Book section 11.2 for the statement.

    Contents:
    1. Minimum and maximum
    2. The constructive ordered field

    Layer: Numbers.
    Dependencies: Rationals, RationalsRing, RationalsField,
    RationalsOrder, RationalsOrderedField; Hierarchy Operations,
    Notations, Orders, Ring, Field, OrderedRing, ConstructiveOrderedField,
    DecidablePseudoOrder; HoTT Basics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Operations Notations Orders Ring Field OrderedRing
  ConstructiveOrderedField DecidablePseudoOrder.
From Quince.Numbers Require Import Rationals RationalsRing RationalsField RationalsOrder
  RationalsOrderedField.
Local Open Scope hierarchy_scope.

(** * 1. Minimum and maximum *)

Definition meet_Q : Meet Q := dec_min.

Definition join_Q : Join Q := dec_max.

Example meet_Q_zero_one : meet_Q 0 1 = 0 := dec_min_lt 0 1 strict_ordered_ring_zero_lt_one.

Example join_Q_zero_one : join_Q 0 1 = 1 := dec_max_lt 0 1 strict_ordered_ring_zero_lt_one.

(** * 2. The constructive ordered field *)

Definition isconstructiveorderedfield_Q `{Funext}
  : @IsConstructiveOrderedField Q _ _ _ _ _ _ apart_Q _ _ meet_Q join_Q
  := isconstructiveorderedfield_decidable.

(** The lemmas of the constructive hierarchy apply to [Q]. *)
Example Q_cof_half `{Funext} (x : Q) : x / 2 + x / 2 = x
  := @cof_half_plus_half Q _ _ _ _ _ _ _ _ _ meet_Q join_Q isconstructiveorderedfield_Q x.
