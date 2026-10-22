(** The integers and the rationals are countable. The integers are the
    image of [(nat + nat) + Unit], negative and positive numbers and
    zero; the rationals are the image of [Int × nat], sending [(n, k)]
    to [n / (k + 1)], since every fraction of Rationals.v has a positive
    denominator. Both domains are countable by Combinatorics/Countable.

    Adapted from agda-unimath (commit 75518656), module
    set-theory.countable-sets ([is-countable-ℤ]); Egbert Rijke, Fredrik
    Bakke and the agda-unimath contributors. The rationals' case is not
    in that module; it is original here, by the surjection from
    fractions.

    Contents:
    1. The integers
    2. The rationals

    Layer: Numbers.
    Dependencies: Int, Rationals; Combinatorics Maybe, Countable; HoTT
    Basics, Types, Truncations.Core, Truncations.Connectedness,
    Colimits.Quotient, Spaces.Int.

    License: MIT; adapted from agda-unimath, whose notice is kept
    verbatim in docs/sources/licenses/agda-unimath.md. *)

From HoTT Require Import Basics Types Truncations.Core Truncations.Connectedness
  Colimits.Quotient Spaces.Int.
From Quince.Combinatorics Require Import Countable.
From Quince.Numbers Require Import Int Rationals.

(** * 1. The integers *)

(** Negative numbers on the left, positive on the right, then zero. *)
Definition int_of_sum (z : (nat + nat) + Unit) : Int
  := match z with
     | inl (inl n) => negS n
     | inl (inr n) => posS n
     | inr _ => zero
     end.

Example int_of_sum_example : int_of_sum (inl (inr 2%nat)) = posS 2%nat
  := idpath.

Global Instance issurj_int_of_sum : IsSurjection int_of_sum.
Proof.
  apply BuildIsSurjection. intros [n | | n].
  - exact (tr (inl (inl n); idpath)).
  - exact (tr (inr tt; idpath)).
  - exact (tr (inl (inr n); idpath)).
Qed.

Theorem countable_int : IsCountable Int.
Proof.
  exact (countable_image int_of_sum
           (countable_sum countable_nat_sum_nat countable_unit)).
Qed.

(** * 2. The rationals *)

(** [(n, k)] is the rational [n / (k + 1)]. *)
Definition rat_of_pair (z : Int * nat) : Q := frac (fst z) (posS (snd z)) tt.

Example rat_of_pair_example
  : rat_of_pair (posS 0%nat, 1%nat) = frac (posS 0%nat) (posS 1%nat) tt
  := idpath.

Global Instance issurj_rat_of_pair : IsSurjection rat_of_pair.
Proof.
  apply BuildIsSurjection. srapply Quotient_ind_hprop. intros [n [k | | k] p].
  - destruct p.
  - destruct p.
  - destruct p. exact (tr ((n, k); idpath)).
Qed.

Theorem countable_Q : IsCountable Q.
Proof.
  exact (countable_image rat_of_pair (countable_prod countable_int countable_nat)).
Qed.
