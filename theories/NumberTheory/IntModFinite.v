(** For a positive natural [n], the integers modulo [n] are finite with
    [n] elements: the residues [0, ..., n - 1] represent the classes, so
    [zmod n] is equivalent to Hierarchy/FinNat's [FinNat n] and to [Fin n]. Being
    a unit (RingUnits.v) is decidable through the representative, so
    the units of [zmod n] form a finite type.

    Original, with Mathlib [ZMod.card] and [ZMod.fintype] as the
    statement list only, over the residues of IntResidue.v and
    Hierarchy/FinSets, FinNat and Combinatorics/FiniteTypes.

    Contents:
    1. Classes and residues
    2. Finiteness
    3. Units

    Layer: NumberTheory.
    Dependencies: IntResidue, IntMod, IntModUnits; Algebra
    QuotientGroup, IdealGenerated, QuotientRing, Divisibility,
    CRingTactic, RingUnits; Numbers Int; Hierarchy Operations,
    Notations, Monoid, Ring, FinNat, FinSets; Combinatorics FiniteTypes;
    HoTT Basics, Types, Truncations, Colimits.Quotient, Spaces.Nat,
    Spaces.Int.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient
  Spaces.Nat.Core Spaces.Int.
From Quince.Hierarchy Require Import FinSets FinNat Operations Notations
  Monoid Ring.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Numbers Require Import Int.
From Quince.Algebra Require Import QuotientGroup IdealGenerated QuotientRing Divisibility
  CRingTactic RingUnits.
From Quince.NumberTheory Require Import IntResidue IntMod IntModUnits.

Local Open Scope hierarchy_scope.

Section Finite.

  Context (n : nat) (hn : (0 < n)%nat).

  Local Notation N := (int_of_nat n).

  (** * 1. Classes and residues *)

  Definition zmod_residue : zmod N -> FinNat n.
  Proof.
    srapply (Quotient_rec (qrel (op := plus) (inv := neg) (multiples_of N)) (FinNat n)
               (fun x => (int_residue n x; int_residue_lt n hn x))).
    intros x y r. change (multiples_of N (- x + y)) in r. apply path_sigma_hprop.
    refine (int_residue_unique n hn y _ (int_residue_lt n hn x) _)^.
    refine (transport (multiples_of N) _ (multiples_of_plus _ _ _ (int_residue_spec n hn x) r)).
    cring_paths.
  Defined. (* data: its value is computed with *)

  Definition zmod_of_finnat (k : FinNat n) : zmod N := zmod_class N (int_of_nat k.1).

  Lemma zmod_of_residue (q : zmod N) : zmod_of_finnat (zmod_residue q) = q.
  Proof.
    revert q. srapply (Quotient_ind_hprop _ _). intro x.
    apply (snd (zmod_path_iff N _ _)).
    change (multiples_of N (int_of_nat (int_residue n x) - x)).
    refine (transport (multiples_of N) _ (multiples_of_neg _ _ (int_residue_spec n hn x))).
    cring_paths.
  Qed.

  Lemma zmod_residue_of_finnat (k : FinNat n) : zmod_residue (zmod_of_finnat k) = k.
  Proof.
    apply path_sigma_hprop. apply (int_residue_unique n hn _ _ k.2).
    exact (transport (multiples_of N) (int_add_neg_r _)^ (multiples_of_zero_r N)).
  Qed.

  Definition equiv_zmod_finnat : zmod N <~> FinNat n
    := equiv_adjointify zmod_residue zmod_of_finnat zmod_residue_of_finnat zmod_of_residue.

  (** The classes of [0, ..., n - 1], enumerated by [Fin n]. *)
  Definition equiv_fin_zmod : Fin n <~> zmod N := equiv_zmod_finnat^-1 oE equiv_fin_finnat n.

  Example equiv_fin_zmod_class (k : Fin n)
    : equiv_fin_zmod k = zmod_class N (int_of_nat (fin_to_nat k)) := idpath.

  (** * 2. Finiteness *)

  Definition finite_zmod : Finite (zmod N) := finite_equiv' (Fin n) equiv_fin_zmod _.

  Definition fcard_zmod : @fcard (zmod N) finite_zmod = n := idpath.

  (** * 3. Units *)

  Definition decidable_zmod_unit (q : zmod N) : Decidable (ring_unit q).
  Proof.
    refine (transport (fun r => Decidable (ring_unit r)) (zmod_of_residue q) _).
    exact (decidable_iff (snd (zmod_unit_iff_coprime N _), fst (zmod_unit_iff_coprime N _)) _).
  Defined. (* data: its value is computed with *)

  Definition zmod_units : Type := ring_units (A := zmod N).

  Definition finite_zmod_units : Finite zmod_units
    := @finite_sigma _ _ finite_zmod
         (fun q => @finite_decidable_hprop _ _ (decidable_zmod_unit q)).

End Finite.
