(** Dedekind cuts are a constructive ordered field, under [Univalence]
    alone: a cut apart from zero has a reciprocal, and with the apartness
    ring of CutsApartRing and the lattice of CutsMinMax the cuts are an
    instance of Hierarchy/ConstructiveOrderedField. No excluded middle
    is used; the classical field of CutsField decides trichotomy
    instead. The apartness is a sum, so the reciprocal is a plain match:
    CutsInv's reciprocal on a positive cut, and the negation of that of
    the negation on a negative one. A cut is invertible exactly when it
    is apart from zero.

    Original. The statements are the HoTT Book's (first edition,
    section 11.2.1: Theorem 11.2.4, Definition 11.2.7 and Theorem
    11.2.8, whose proof the Book omits), cited for their statements
    only; the proofs are written fresh.

    Contents:
    1. The reciprocal
    2. The constructive ordered field
    3. Examples

    Layer: Numbers.
    Dependencies: Rationals, RationalsOrderedField, Linarith, Cuts, CutsAdd,
    CutsMult, CutsOrder, CutsOrderAlg, CutsInv, CutsInvLaw, CutsRing,
    CutsApart, CutsMinMax, CutsApartRing, Hierarchy Operations,
    Notations, Orders, Apartness, Monoid, Ring, Field, ApartRing,
    PseudoOrder, PseudoOrderedRing, LatticeOfOrder,
    ConstructiveOrderedField; HoTT Basics, Types, Truncations.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Apartness Monoid Ring Field
  ApartRing PseudoOrder PseudoOrderedRing LatticeOfOrder ConstructiveOrderedField.
From Quince.Numbers Require Import Rationals RationalsOrderedField Linarith Cuts CutsAdd CutsMult
  CutsOrder CutsOrderAlg CutsInv CutsInvLaw CutsRing CutsApart CutsMinMax CutsApartRing.
Local Open Scope hierarchy_scope.

(** * 1. The reciprocal *)

(** The apartness is a sum, so no decision is needed. *)
Definition cut_recip (x : Cut) (a : x ≶ 0) : Cut
  := match a with
     | inl n => cut_neg (cut_inv_pos (cut_neg x) (cut_neg_pos x n))
     | inr p => cut_inv_pos x p
     end.

#[export] Instance recip_cut : Recip Cut := cut_recip.

Section Univalent.
  Context `{Univalence}.

  Theorem cut_mult_recip (x : Cut) (a : x ≶ 0) : x * cut_recip x a = 1.
  Proof.
    destruct a as [n | p].
    - change (x * - cut_inv_pos (- x) (cut_neg_pos x n) = 1).
      refine (ring_neg_mult_r x _ @ (ring_neg_mult_l x _)^ @ _).
      exact (cut_mult_inv_pos (cut_neg x) _).
    - exact (cut_mult_inv_pos x p).
  Qed.

  (** The HoTT Book's Theorem 11.2.4. *)
  Theorem cut_apart_zero_iff_invertible (x : Cut) : x ≶ 0 <-> {y : Cut & x * y = 1}.
  Proof.
    split.
    - intro a. exact (cut_recip x a; cut_mult_recip x a).
    - intros [y e]. apply (cut_mult_apart_zero x y).
      exact (transport (fun w => w ≶ 0) e^ (inr cut_zero_lt_one)).
  Qed.

  (** * 2. The constructive ordered field *)

  Global Instance isfield_cut : IsField Cut.
  Proof.
    snapply Build_IsField.
    - exact iscommutativering_cut.
    - exact isapartring_cut.
    - exact (inr cut_zero_lt_one).
    - exact cut_mult_recip.
  Qed.

  (** The HoTT Book's Theorem 11.2.8, without the Archimedean property,
      which is CutsOrderAlg's [cut_archimedean]. *)
  Global Instance isconstructiveorderedfield_cut : IsConstructiveOrderedField Cut.
  Proof.
    snapply Build_IsConstructiveOrderedField.
    - exact isfield_cut.
    - exact ispseudoorderedring_cut.
    - exact islatticeorder_cut.
  Qed.

End Univalent.

(** * 3. Examples *)

(** The reciprocal of one has [1/2] in its lower cut and [2] in its
    upper cut. *)
Example cut_recip_one_lower
  : lower (cut_recip cut_one (inr cut_zero_lt_one)) (1 / 2).
Proof.
  apply tr. right. exists (3 / 2). split.
  - change (1 < 3 / 2). linarith.
  - linarith.
Qed.

Example cut_recip_one_upper
  : upper (cut_recip cut_one (inr cut_zero_lt_one)) 2.
Proof.
  apply tr. split.
  - linarith.
  - exists (3 / 4). split; [split|].
    + change (3 / 4 < 1). linarith.
    + linarith.
    + linarith.
Qed.
