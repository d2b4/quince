(** Euler's totient. [totient n] counts the residues [k < n] coprime to
    [n], by computation. For a positive [n] it is the number of units of
    the integers modulo [n], through the enumeration of the classes by
    [Fin n]; for a prime [p] it is [p - 1].

    Original, with Mathlib [Nat.totient], [ZMod.card_units_eq_totient]
    and [Nat.totient_prime] as the statement list only.

    Contents:
    1. The totient
    2. The number of units
    3. The totient of a prime

    Layer: NumberTheory.
    Dependencies: IntDivides, IntGcd, IntBezout, PrimeDivides,
    IntMod, IntModUnits, IntModFinite; Combinatorics ListSum, Counting;
    Algebra IdealGenerated, RingUnits; Numbers Nat, Int, IntAbs; Hierarchy
    Operations, Notations; HoTT Basics, Types, Spaces.Nat, Spaces.Int,
    Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Int
  Spaces.Finite.Fin Spaces.Finite.FinNat Spaces.Finite.Finite.
From Quince.Combinatorics Require Import NatDivision.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Combinatorics Require Import ListSum Counting.
From Quince.Numbers Require Import Nat Int.
From Quince.Algebra Require Import IdealGenerated RingUnits.
From Quince.Numbers Require Import IntAbs.
From Quince.NumberTheory Require Import IntDivides IntGcd IntBezout PrimeDivides IntMod
  IntModUnits IntModFinite.

(** * 1. The totient *)

Global Instance decidable_int_coprime (x y : Int) : Decidable (int_coprime x y) := _.

Definition totient_pred (n : nat) (k : Fin n) : Type
  := int_coprime (int_of_nat (fin_to_nat k)) (int_of_nat n).

Definition totient (n : nat) : nat := sum_fin n (indicator (totient_pred n)).

Example totient_12 : totient 12 = 4%nat := idpath.
Example totient_7 : totient 7 = 6%nat := idpath.
Example totient_1 : totient 1 = 1%nat := idpath.

(** * 2. The number of units *)

Theorem fcard_zmod_units (n : nat) (hn : (0 < n)%nat)
  : @fcard (zmod_units n) (finite_zmod_units n hn) = totient n.
Proof.
  pose (e := equiv_functor_sigma' (equiv_fin_zmod n hn)
               (fun k => equiv_iff_hprop (snd (zmod_unit_iff_coprime _ _))
                           (fst (zmod_unit_iff_coprime _ _)))
             : {k : Fin n & totient_pred n k} <~> zmod_units n).
  refine ((@fcard_equiv' _ _ e _ (finite_zmod_units n hn))^ @ _).
  exact (fcard_subset_fin n (totient_pred n)).
Qed.

(** * 3. The totient of a prime *)

Lemma indicator_iff {X : Type} (P Q : X -> Type) `{forall x, Decidable (P x)}
  `{forall x, Decidable (Q x)} (h : forall x, P x <-> Q x) (x : X)
  : indicator P x = indicator Q x.
Proof.
  unfold indicator. destruct (dec (P x)) as [p | np], (dec (Q x)) as [q | nq].
  - reflexivity.
  - elim (nq (fst (h x) p)).
  - elim (np (snd (h x) q)).
  - reflexivity.
Qed.

Lemma sum_fin_indicator_pos (n : nat)
  : sum_fin n (indicator (fun k : Fin n => (0 < fin_to_nat k)%nat)) = nat_pred n.
Proof.
  induction n as [| n IH]; [reflexivity |].
  refine (ap (fun w => w + _)%nat IH @ _). unfold indicator.
  destruct n as [| m]; destruct (dec (0 < _)%nat) as [l | nl].
  - elim (not_lt_zero_r _ l).
  - reflexivity.
  - exact (nat_add_comm _ _).
  - elim (nl _).
Qed.

Lemma totient_pred_prime (p : Prime) (k : Fin p)
  : totient_pred p k <-> (0 < fin_to_nat k)%nat.
Proof.
  unfold totient_pred. split.
  - intro c. destruct (fin_to_nat k) as [| m]; [| exact _].
    apply Empty_rec. pose proof (ap int_abs c) as c'. rewrite !int_abs_of_nat in c'.
    exact (lt_irrefl 1 (transport (fun j => (1 < j)%nat) c' gt_one_isprime)).
  - intro l. apply int_coprime_comm, (snd (int_coprime_prime p _)). intro d.
    pose proof (multiples_of_int_abs_le _ _ d) as b.
    rewrite !int_abs_of_nat in b.
    refine (lt_irrefl _ (lt_lt_leq_trans (is_bounded_fin_to_nat k) (b _))).
    intro z. pose proof (ap int_abs z) as z'. rewrite int_abs_of_nat in z'.
    destruct z'^. exact (lt_irrefl 0 l).
Qed.

Theorem totient_prime (p : Prime) : totient p = nat_pred p.
Proof.
  refine (sum_fin_ext _ _ _ (indicator_iff _ _ (totient_pred_prime p)) @ _).
  exact (sum_fin_indicator_pos p).
Qed.
