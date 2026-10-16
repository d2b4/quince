(** Order on Q = FracField.F(NatPair.Z(nat)).

    Strategy (following natpair_integers.v pattern):
    1. Define Fle/Flt on Frac.Frac Z (before quotienting)
    2. Prove they respect the fraction equivalence
    3. Lift to Q = FracField.F Z via quotient recursion
    4. Prove PartialOrder, StrictOrder, FullPseudoSemiRingOrder

    The order on fractions a/b and c/d is:
      a/b ≤ c/d  iff  a*d*sgn(b*d) ≤ c*b*sgn(b*d)

    Since Z has decidable order, we split into cases:
      if 0 < b*d then a*d ≤ c*b
      if b*d < 0 then c*b ≤ a*d
    (b*d = 0 is impossible since b,d ≠ 0 and Z is an integral domain.)

    License: MIT (this repository's LICENSE). Original; the proof
    structure follows Coq-HoTT's natpair_integers.v (BSD 2-clause,
    notice kept in docs/sources/licenses/Coq-HoTT.md). *)

From HoTT Require Import Basics Types TruncType HIT.quotient.
From HoTT.Classes Require Import interfaces.canonical_names.
From HoTT.Classes Require Import interfaces.abstract_algebra.
From HoTT.Classes Require Import interfaces.orders.
From HoTT.Classes Require Import interfaces.naturals.
From HoTT.Classes Require Import interfaces.integers.
From HoTT.Classes Require Import theory.rings.
From HoTT.Classes Require Import theory.nat_distance.
From HoTT.Classes Require Import orders.rings.
From HoTT.Classes.implementations Require Import peano_naturals.
From HoTT.Classes.implementations Require Import natpair_integers.
From HoTT.Classes.implementations Require Import field_of_fractions.
From Quince.Reals.Construction Require Import Rationals.

Section QOrder.
Context `{Funext} `{Univalence}.

(** Reuse the Z and Q definitions from Rationals.v *)
Let Z := Rationals.Z.
Let Q := Rationals.Q.

(** ** Z instance wiring (same as Rationals.v) *)
Local Instance : Plus Z := NatPair.Z_plus nat.
Local Instance : Mult Z := NatPair.Z_mult nat.
Local Instance : Zero Z := NatPair.Z0 nat.
Local Instance : One Z := NatPair.Z1 nat.
Local Instance : Negate Z := NatPair.Z_negate nat.
Local Instance : Le Z := NatPair.Zle nat.
Local Instance : Lt Z := NatPair.Zlt nat.
Local Instance : IsHSet Z := quotient_set _.
Local Instance : DecidablePaths Z. apply NatPair.R_dec. exact _. Defined.
Local Instance : IsCRing Z := NatPair.Z_ring nat.
Local Instance : NatDistance nat := natdistance_default.
Local Instance : ZeroProduct Z := NatPair.Z_zero_product nat.
Local Instance : Cast nat Z := NatPair.Z_of_N nat.
Local Instance : Apart Z := NatPair.Zapart nat.
Local Instance : SemiRingOrder (@le Z _) := NatPair.Z_order nat.
Local Instance : StrictSemiRingOrder (@lt Z _) := NatPair.Z_strict_srorder nat.
Local Instance : FullPseudoSemiRingOrder (@le Z _) (@lt Z _) :=
  NatPair.Z_full_pseudo_srorder nat.

(** ** Order on Frac Z (pre-quotient)

    For fractions a/b and c/d where b,d ≠ 0:
    Since b*d ≠ 0 in an integral domain, and Z has decidable
    strict order, exactly one of 0 < b*d or b*d < 0 holds. *)

Local Notation num := (@Frac.num Z _).
Local Notation den := (@Frac.den Z _).

Definition Frac_le_type (x y : Frac.Frac Z) : Type :=
  let a := num x in let b := den x in
  let c := num y in let d := den y in
  ((@le Z _ (a * d) (c * b)) * (@lt Z _ 0 (b * d))) +
  ((@le Z _ (c * b) (a * d)) * (@lt Z _ (b * d) 0)).

Definition Frac_lt_type (x y : Frac.Frac Z) : Type :=
  let a := num x in let b := den x in
  let c := num y in let d := den y in
  ((@lt Z _ (a * d) (c * b)) * (@lt Z _ 0 (b * d))) +
  ((@lt Z _ (c * b) (a * d)) * (@lt Z _ (b * d) 0)).

Instance Frac_le_ishprop x y : IsHProp (Frac_le_type x y).
Proof.
  unfold Frac_le_type.
  apply ishprop_sum; try exact _.
  intros [_ Hpos] [_ Hneg].
  exact (irreflexivity lt 0 (transitivity Hpos Hneg)).
Qed.

Instance Frac_lt_ishprop x y : IsHProp (Frac_lt_type x y).
Proof.
  unfold Frac_lt_type.
  apply ishprop_sum; try exact _.
  intros [_ Hpos] [_ Hneg].
  exact (irreflexivity lt 0 (transitivity Hpos Hneg)).
Qed.

Definition Frac_le (x y : Frac.Frac Z) : HProp :=
  Build_HProp (Frac_le_type x y).

Definition Frac_lt (x y : Frac.Frac Z) : HProp :=
  Build_HProp (Frac_lt_type x y).

(** ** Quotient compatibility

    Frac_le respects the fraction equivalence:
    if a/b ~ a'/b' and c/d ~ c'/d', then
    Frac_le (a/b) (c/d) <-> Frac_le (a'/b') (c'/d').

    This follows from the cross-multiplication property:
    a/b ~ a'/b' means a*b' = a'*b, so a*d*b' = a'*b*d = a'*d'*b*(d/d')
    ... The full proof requires careful manipulation in the integral domain.

    TODO: This is the most technical part (~100 lines).
    The proof pattern follows natpair_integers.v Tle_respects. *)

(** Placeholder for the respect proof — to be filled in. *)
Axiom Frac_le_respects : forall x1 x2, Frac.equiv x1 x2 ->
  forall y1 y2, Frac.equiv y1 y2 ->
  Frac_le x1 y1 = Frac_le x2 y2.

Axiom Frac_lt_respects : forall x1 x2, Frac.equiv x1 x2 ->
  forall y1 y2, Frac.equiv y1 y2 ->
  Frac_lt x1 y1 = Frac_lt x2 y2.

(** ** Lift to the quotient Q *)

(** Lift to the quotient Q using F_rec2.
    All Z instances must be passed explicitly due to universe issues. *)

Local Instance Z_intdom : IsIntegralDomain Z.
Proof.
  constructor.
  - exact _.
  - hnf. intro H1.
    pose proof (NatPair.Z_of_N_injective nat) as Hinj.
    assert (H2 : (1 : nat) = (0 : nat)).
    { apply (injective (cast nat Z)). exact H1. }
    exact (Nat.Core.neq_nat_zero_succ 0 H2^).
  - exact _.
Defined.

Local Instance HProp_ishset : IsHSet HProp := istrunc_trunctype (n := -1).

Definition Qle_HProp : Q -> Q -> HProp :=
  @FracField.F_rec2 H0 Z _ _ _ _ _ _ Z_intdom _ HProp HProp_ishset
    Frac_le Frac_le_respects.

Definition Qlt_HProp : Q -> Q -> HProp :=
  @FracField.F_rec2 H0 Z _ _ _ _ _ _ Z_intdom _ HProp HProp_ishset
    Frac_lt Frac_lt_respects.

#[export] Instance Q_le : Le Q := fun x y => Qle_HProp x y.
#[export] Instance Q_lt : Lt Q := fun x y => Qlt_HProp x y.

(** ** Order properties (TODO)

    Once Frac_le_respects and Frac_lt_respects are proved,
    the order properties follow the same pattern as
    natpair_integers.v lines 511-851:

    - PartialOrder (reflexivity, transitivity, antisymmetry)
    - StrictOrder (irreflexivity, transitivity)
    - SemiRingOrder (compatibility with + and mult)
    - FullPseudoSemiRingOrder (totality, decidability)

    Each is proved by:
    1. Apply F_ind / F_ind2 / F_ind3 to reduce to Frac level
    2. Unfold Frac_le/Frac_lt to cross-multiplication
    3. Use Z's order properties + ring_with_nat
*)

End QOrder.
