(** The rationals as a constructive ordered field. The rationals are an
    ordered field with decidable trichotomy ([isorderedfield_Q]), and
    their apartness is [x <> y] ([apart_Q]); with the minimum and the
    maximum of [Numbers/RationalsMinMax], which are [dec_min] and
    [dec_max] at [Q], Hierarchy's [isconstructiveorderedfield_decidable]
    makes them an ordered field in the sense of HoTT Book chapter 11,
    the instance against which the Cauchy reals of that chapter are
    built. Its reciprocal [recip_Q] is the total inverse of [Q]. Back
    through Hierarchy's [ClassicalOrderedField], with [<] decided by
    computation, the inverse and the trichotomy compute.

    Original. HoTT Book section 11.2 for the statement.

    Contents:
    1. The constructive ordered field
    2. Back to an ordered field

    Layer: Numbers.
    Dependencies: Int, Rationals, RationalsField,
    RationalsOrderedField, RationalsMinMax; Hierarchy
    Operations, Notations, Orders, Field,
    ConstructiveOrderedField, DecidablePseudoOrder,
    ClassicalOrderedField; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Orders Field
 ConstructiveOrderedField DecidablePseudoOrder ClassicalOrderedField.
From Quince.Numbers Require Import Int Rationals RationalsField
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

(** * 2. Back to an ordered field *)

(** The inverse of the constructive ordered field decides the
    apartness from [<], and the inverse of [2] computes to [1 / 2]. *)
Example Q_inv_of_recip_two `{Funext}
  : Q_eqb (@inv_of_recip Q _ _ _ _ _ apart_Q recip_Q _ _ Q_meet Q_join
             isconstructiveorderedfield_Q _ 2) (frac 1 2 tt) = true
  := idpath.

Example Q_inv_of_recip_zero `{Funext}
  : Q_eqb (@inv_of_recip Q _ _ _ _ _ apart_Q recip_Q _ _ Q_meet Q_join
             isconstructiveorderedfield_Q _ 0) 0 = true
  := idpath.

(** Trichotomy decides [1 < 2]. *)
Example Q_trichotomy_dec_lt_one_two `{Funext}
  : match @trichotomy_dec_lt Q _ _ _ _ _ apart_Q recip_Q _ _ Q_meet Q_join
            isconstructiveorderedfield_Q _ 1 2 with
    | inl (inl _) => true
    | _ => false
    end = true
  := idpath.
