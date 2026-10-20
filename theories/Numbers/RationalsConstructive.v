(** The rationals as a constructive ordered field. The rationals are an
    ordered field with decidable trichotomy ([isorderedfield_Q]), and
    their apartness is [x <> y] ([apart_Q]); with the minimum and the
    maximum of [Numbers/RationalsMinMax], which are [dec_min] and
    [dec_max] at [Q], Hierarchy's [isconstructiveorderedfield_decidable]
    makes them an ordered field in the sense of HoTT Book chapter 11,
    the instance against which the Cauchy reals of that chapter are
    built.

    Original. HoTT Book section 11.2 for the statement.

    Contents:
    1. The constructive ordered field

    Layer: Numbers.
    Dependencies: Rationals, RationalsRing, RationalsField,
    RationalsOrder, RationalsOrderedField, RationalsMinMax; Hierarchy
    Operations, Notations, Orders, Ring, Field, OrderedRing,
    ConstructiveOrderedField, DecidablePseudoOrder; HoTT Basics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Operations Notations Orders Ring Field OrderedRing
  ConstructiveOrderedField DecidablePseudoOrder.
From Quince.Numbers Require Import Rationals RationalsRing RationalsField RationalsOrder
  RationalsOrderedField RationalsMinMax.
Local Open Scope hierarchy_scope.

(** * 1. The constructive ordered field *)

Definition isconstructiveorderedfield_Q `{Funext}
  : @IsConstructiveOrderedField Q _ _ _ _ _ _ apart_Q _ _ Q_meet Q_join
  := isconstructiveorderedfield_decidable.

(** The lemmas of the constructive hierarchy apply to [Q]. *)
Example Q_cof_half `{Funext} (x : Q) : x / 2 + x / 2 = x
  := @cof_half_plus_half Q _ _ _ _ _ _ _ _ _ Q_meet Q_join isconstructiveorderedfield_Q x.
