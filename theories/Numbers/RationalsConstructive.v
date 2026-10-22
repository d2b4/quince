(** The rationals as a constructive ordered field. The rationals are an
    ordered field with decidable trichotomy ([isorderedfield_Q]), and
    their apartness is [x <> y] ([apart_Q]); with the minimum and the
    maximum of [Numbers/RationalsMinMax], which are [dec_min] and
    [dec_max] at [Q], Hierarchy's [isconstructiveorderedfield_decidable]
    makes them an ordered field in the sense of HoTT Book chapter 11,
    the instance against which the Cauchy reals of that chapter are
    built. Its reciprocal [recip_Q] is the total inverse of [Q].

    Original. HoTT Book section 11.2 for the statement.

    Contents:
    1. The constructive ordered field

    Layer: Numbers.
    Dependencies: Int, Rationals, RationalsRing, RationalsField,
    RationalsOrder, RationalsOrderedField, RationalsMinMax; Hierarchy
    Operations, Notations, Orders, Ring, Field, OrderedRing,
    ConstructiveOrderedField, DecidablePseudoOrder; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Orders Ring Field OrderedRing
  ConstructiveOrderedField DecidablePseudoOrder.
From Quince.Numbers Require Import Int Rationals RationalsRing RationalsField RationalsOrder
  RationalsOrderedField RationalsMinMax.
Local Open Scope hierarchy_scope.

(** * 1. The constructive ordered field *)

(** The reciprocal of the field is the total inverse, which ignores
    the apartness proof. *)
Definition recip_Q : Recip Q := recip_of_inv.

Example recip_Q_two_thirds (a : frac 2 3 tt ≶ 0)
  : recip (Recip := recip_Q) (frac 2 3 tt) a = frac 3 2 tt
  := idpath.

Definition isconstructiveorderedfield_Q `{Funext}
  : @IsConstructiveOrderedField Q _ _ _ _ _ apart_Q recip_Q _ _ Q_meet Q_join
  := isconstructiveorderedfield_decidable.

(** The lemmas of the constructive hierarchy apply to [Q]. *)
Example Q_cof_half `{Funext} (x : Q) : x / 2 + x / 2 = x
  := @cof_half_plus_half Q _ _ _ _ _ _ recip_Q _ _ Q_meet Q_join isconstructiveorderedfield_Q x.

(** Half of [3] computes to [3 / 2]. *)
Example Q_cof_half_three `{Funext}
  : Q_eqb (@cof_half Q _ _ _ _ _ _ recip_Q _ _ Q_meet Q_join isconstructiveorderedfield_Q 3)
      (frac 3 2 tt) = true
  := idpath.
