(** Rationals constructed from Coq-HoTT's existing infrastructure.

    Pipeline: nat -> Z (natpair_integers) -> Q (FracField.F Z)

    Funext and Univalence are required for the quotient construction.

    License: MIT (this repository's LICENSE). Original; builds on Coq-
    HoTT's Classes library, which is imported, not copied. *)

From HoTT Require Import Basics Types HIT.quotient.
From HoTT.Classes Require Import interfaces.canonical_names.
From HoTT.Classes Require Import interfaces.abstract_algebra.
From HoTT.Classes Require Import interfaces.orders.
From HoTT.Classes Require Import interfaces.naturals.
From HoTT.Classes Require Import interfaces.integers.
From HoTT.Classes Require Import theory.rings.
From HoTT.Classes Require Import theory.nat_distance.
From HoTT.Classes.implementations Require Export peano_naturals.
From HoTT.Classes.implementations Require Export natpair_integers.
From HoTT.Classes.implementations Require Export field_of_fractions.

Section Rationals.
Context `{Funext} `{Univalence}.

(** ** The integers *)
Definition Z := NatPair.Z nat.

(** Wire up Z instances explicitly. *)
Local Instance : Plus Z := NatPair.Z_plus nat.
Local Instance : Mult Z := NatPair.Z_mult nat.
Local Instance : Zero Z := NatPair.Z0 nat.
Local Instance : One Z := NatPair.Z1 nat.
Local Instance : Negate Z := NatPair.Z_negate nat.
Local Instance : IsHSet Z := quotient_set _.
Local Instance : DecidablePaths Z. apply NatPair.R_dec. exact _. Defined.
Local Instance : IsCRing Z := NatPair.Z_ring nat.
Local Instance : NatDistance nat := natdistance_default.
Local Instance : ZeroProduct Z := NatPair.Z_zero_product nat.
Local Instance : Cast nat Z := NatPair.Z_of_N nat.

(** 1 <> 0 in Z.
    The embedding nat -> Z is injective (NatPair.Z_of_N_injective),
    and 1 <> 0 in nat. *)
Local Instance : IsInjective (cast nat Z) := NatPair.Z_of_N_injective nat.

Local Lemma Z_nontrivial : PropHolds (~ ((1 : Z) = (0 : Z))).
Proof.
  hnf. intro H1.
  (* 1 and 0 in Z are images of 1 and 0 in nat via cast *)
  assert (H2 : (1 : nat) = (0 : nat)).
  { apply (injective (cast nat Z)). exact H1. }
  exact (Nat.Core.neq_nat_zero_succ 0 H2^).
Defined.

Local Instance Z_intdom : IsIntegralDomain Z.
Proof.
  constructor; [exact _ | exact Z_nontrivial | exact _].
Defined.

(** ** The rationals *)
Definition Q : Type := FracField.F Z.

(** Wire up Q instances. *)
#[export] Instance Q_plus : Plus Q := FracField.Fplus.
#[export] Instance Q_mult : Mult Q := FracField.Fmult.
#[export] Instance Q_zero : Zero Q := FracField.F0.
#[export] Instance Q_one : One Q := FracField.F1.
#[export] Instance Q_negate : Negate Q := FracField.Fneg.
#[export] Instance Q_dec_recip : DecRecip Q := FracField.Fdec_rec.
#[export] Instance Q_ishset : IsHSet Q := quotient_set _.
#[export] Instance Q_field : IsDecField Q := FracField.F_field.
#[export] Instance Q_dec : DecidablePaths Q := FracField.F_dec.
#[export] Instance Q_cast_Z : Cast Z Q := FracField.inject.

End Rationals.
